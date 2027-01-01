"""Rebuild the local GTFS coverage experiment from a pinned release archive."""

import argparse
import csv
import os
import shutil
import subprocess
import tarfile
from collections import Counter
from hashlib import sha256
from io import StringIO
from pathlib import Path
from xml.etree import ElementTree as ET

HERE = Path(__file__).resolve().parent
REVISION = "037da041e995dd27fff6851a74a964bd205cc610"
ARCHIVE = "83cfe03162f72423db2b11f526d3b98c4e10f32a57d0ae54cc3c838ca1948337"
MODULES = {
    "core": 260,
    "main": 936,
    "cli": 25,
    "processor/notices/tests": 1,
    "processor/tests": 62,
    "output-comparator": 60,
    "app/gui": 15,
    "processor": 1,
    "processor/notices": 12,
    "processor/summary": 12,
    "web/service": 29,
}
RED_TESTS = {"mixedRowsReportPartialCoverageAndPreserveActualNotices"}
CLASS_NAMES = ("ValidationRunnerTest",)
COLUMNS = ("module", "class", "method", "tests_only", "candidate")
EVIDENCE = HERE / "evidence" / "junit.csv"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def stages(src, modules):
    result = {}
    for module in modules:
        reports = src / module / "build/test-results/test"
        files = sorted(reports.glob("TEST-*.xml"))
        require(files, "Missing test output for " + module)
        for xml in files:
            suite = ET.parse(xml).getroot()
            cases = suite.findall("testcase")
            require(len(cases) == int(suite.attrib["tests"]), xml)
            for case in cases:
                key = module, case.attrib["classname"], case.attrib["name"]
                require(key not in result, "Duplicate test " + str(key))
                require(
                    case.find("skipped") is None,
                    "Skipped test. Use a desktop or xvfb-run. " + str(key),
                )
                require(case.find("error") is None, "Test error " + str(key))
                failed = case.find("failure")
                if failed is not None:
                    require(
                        failed.attrib.get("type", "").startswith(
                            ("com.google.common.truth.", "java.lang.AssertionError")
                        ),
                        key,
                    )
                result[key] = "PASS" if failed is None else "FAIL"
    return result


def table(tests, after):
    counts = Counter(MODULES)
    require(
        Counter(k[0] for k in after) == counts,
        "Missing module, test or additional case",
    )
    require(
        len(tests) == 11
        and set(tests) == {k for k in after if k[1].split(".")[-1] in CLASS_NAMES},
        "Focused test set",
    )
    require(
        {k[2] for k, v in tests.items() if v == "FAIL"} == RED_TESTS
        and list(tests.values()).count("FAIL") == 1,
        "Expected the partial-coverage test to fail",
    )
    require(all(v == "PASS" for v in after.values()), "Failure in aggregate")
    buf = StringIO(newline="")
    w = csv.writer(buf, lineterminator="\n")
    w.writerow(COLUMNS)
    for k in sorted(after):
        w.writerow([*k, tests.get(k, "-"), after[k]])
    print(
        "Exactly 1/11 failed before the final change. All 1413 passed in the corrected aggregate."
    )
    return buf.getvalue().encode()


def verify(path):
    with path.open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f))

    def index(name):
        return {
            (r["module"], r["class"], r["method"]): r[name]
            for r in rows
            if r[name] != "-"
        }

    require(
        table(index("tests_only"), index("candidate")) == path.read_bytes(),
        "JUnit method table drift",
    )


def build(source, dest, gradle, resolve, references):
    require(
        sha256(source.read_bytes()).hexdigest() == ARCHIVE,
        "Wrong source ZIP or tarball",
    )
    dest.mkdir(parents=True)
    dest = dest.resolve()
    with tarfile.open(source, mode="r:gz") as tar:
        tar.extractall(dest, filter="data")
    tree = dest / ("gtfs-validator-" + REVISION)
    env = os.environ.copy()
    env["JAVA_TOOL_OPTIONS"] = (
        env.get("JAVA_TOOL_OPTIONS", "")
        + " -XX:ActiveProcessorCount=2 -Djava.util.prefs.userRoot="
        + str(dest / "prefs")
    )
    env["SENTRY_DSN"] = ""

    def git(*args):
        subprocess.run(["git", *args], cwd=tree, env=env, check=True)

    # The upstream version plugin requires a repository even in an archive checkout.
    git("init", "-q")
    git(
        "-c",
        "user.name=Local build",
        "-c",
        "user.email=build@localhost",
        "-c",
        "commit.gpgsign=false",
        "commit",
        "-q",
        "--allow-empty",
        "-m",
        "Local source archive at 037da04",
    )
    git("apply", "--whitespace=error", str(HERE / "upstream" / "2294.patch"))

    def patch(*names):
        for n in names:
            git("apply", "--whitespace=error", str(HERE / "patches" / (n + ".patch")))

    def run(label, *tasks, expected=0):
        label_version = "integration" if label == "baseline" else "coverage"
        command = [
            gradle,
            "--console=plain",
            "--max-workers=1",
            "--no-daemon",
            "--no-scan",
            "-Dorg.gradle.jvmargs=-Xmx1056m -XX:MaxMetaspaceSize=512m -Dfile.encoding=UTF-8",
            "-Prelease.forceVersion=9.0.1-" + label_version,
            "--continue",
        ]
        if not resolve:
            command.append("--offline")
        log = dest / (label + ".log")
        print("Running", label, "in", tree, flush=True)
        with log.open("wb") as output:
            code = subprocess.run(
                command + list(tasks),
                cwd=tree,
                env=env,
                stdout=output,
                stderr=subprocess.STDOUT,
            ).returncode
        require(code == expected, f"Unexpected Gradle exit {code} in {log}")
        if expected:
            failures = [
                s
                for s in log.read_text(errors="replace").splitlines()
                if s.startswith("> Task ") and s.endswith(" FAILED")
            ]
            require(
                failures == ["> Task :main:test FAILED"],
                "Unexpected build failure in " + str(log),
            )
        if ":cli:shadowJar" in tasks:
            jar = (
                tree
                / "cli/build/libs"
                / f"gtfs-validator-9.0.1-{label_version}-SNAPSHOT-cli.jar"
            )
            require(jar.is_file(), f"Missing CLI for {label}")
            jar.rename(dest / (label + ".jar"))

    if references:
        run("baseline", ":cli:shadowJar")
    patch(*(HERE / "sequence.txt").read_text().splitlines())
    if references:
        run("initial", ":cli:shadowJar")
        return
    patch("partial-report-tests")
    run("tests_only", ":main:test", "--tests", "*ValidationRunnerTest", expected=1)
    red = stages(tree, ["main"])
    patch("partial-report")
    run(
        "candidate",
        "--no-configuration-cache",
        "--init-script",
        str(HERE / "check-aggregation.gradle"),
        ":checkTestAggregation",
        ":main:spotlessJavaCheck",
        ":processor:spotlessJavaCheck",
        ":core:spotlessJavaCheck",
        ":testAggregateTestReport",
        ":cli:shadowJar",
    )
    passed = stages(tree, MODULES)
    data = table(red, passed)
    summary = tree / "build/reports/tests/test/aggregated-results/index.html"
    require(summary.is_file(), "No aggregate report")
    import re

    require(
        re.findall(r'<div class="counter">(\d+)</div>', summary.read_text())[:3]
        == ["1413", "0", "0"],
        "Wrong aggregate",
    )
    shutil.copyfile(summary, dest / "aggregate.html")
    (dest / "junit.csv").write_bytes(data)
    if EVIDENCE.exists():
        require(data == EVIDENCE.read_bytes(), "Per-method mismatch")
    print("Local replay complete at", dest, flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source", type=Path, help="Pinned GitHub tar.gz")
    p.add_argument("--out", type=Path, help="New work directory")
    p.add_argument("--gradle", default="gradle", help="Gradle 8.14.3")
    p.add_argument(
        "--resolve",
        action="store_true",
        help="Allow Gradle to fetch public build dependencies",
    )
    p.add_argument(
        "--references",
        action="store_true",
        help="Build only baseline and initial reference jars in a separate directory",
    )
    args = p.parse_args()
    if not args.source and not args.out and not args.references:
        verify(EVIDENCE)
    else:
        if not (args.source and args.out):
            p.error("Use --source and --out together")
        gradle = shutil.which(args.gradle)
        require(gradle, "Supply --gradle PATH")
        build(
            args.source,
            args.out,
            str(Path(gradle).resolve()),
            args.resolve,
            args.references,
        )


if __name__ == "__main__":
    main()
