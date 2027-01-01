"""Rebuild the upstream example in a clean, disposable source tree.

Requires Gradle 8.14.3, JDK 17, a display (Xvfb is fine), Python 3.12+ and Git.
Use a new output directory. No workflow, publishing or deployment commands are invoked.
"""

import argparse
import hashlib
import os
import runpy
import shutil
import subprocess
import tarfile
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

HERE = Path(__file__).resolve().parent
V = runpy.run_path(str(HERE / "verify.py"))
require = V["require"]
REV = "037da041e995dd27fff6851a74a964bd205cc610"
SOURCE = "83cfe03162f72423db2b11f526d3b98c4e10f32a57d0ae54cc3c838ca1948337"
JAVA = "processor/tests/src/test/java/org/mobilitydata/gtfsvalidator/processor/tests/CurrencyAmountSchemaTest.java"


def pack(logs, dest, work):
    files = ["selection-before.log"]
    for phase in V["STAGES"]:
        files += [phase + ".log", phase + ".status"]
        if phase != "direct-sentinel":
            files.append(phase + ".html")
    files.extend(
        "direct-xml/" + p.name for p in sorted((logs / "direct-xml").glob("TEST-*.xml"))
    )
    failures = list(
        (logs / "caught-report/classes").glob("*.CurrencyAmountSchemaTest.html")
    )
    require(len(failures) == 1, "Expected a fresh aggregate class page with the marker")
    with ZipFile(dest, "w", compression=ZIP_DEFLATED) as z:
        for name in files + ["caught-class.html"]:
            path = failures[0] if name == "caught-class.html" else logs / name
            # Preserve test names, source lines and all task outcomes while generalizing local paths.
            data = path.read_bytes().replace(str(work.resolve()).encode(), b"$WORK")
            if name.endswith(".log"):
                data = b"".join(
                    b
                    for b in data.splitlines(keepends=True)
                    if not b.startswith(b"Picked up JAVA_TOOL_OPTIONS:")
                )
            info = ZipInfo(name, (2026, 12, 31, 0, 0, 0))
            info.external_attr = 0o100644 << 16
            z.writestr(info, data, compress_type=ZIP_DEFLATED, compresslevel=9)


def replay(tarball, output, gradle, resolve):
    require(
        hashlib.sha256(tarball.read_bytes()).hexdigest() == SOURCE,
        "Wrong upstream archive",
    )
    output.mkdir(parents=True)
    repo = output / ("gtfs-validator-" + REV)
    with tarfile.open(tarball, mode="r:gz") as tar:
        tar.extractall(output, filter="data")
    require(not (repo / "tests").exists(), "Unexpected top-level tests directory")
    for name, stored in V["FILES"].items():
        require(
            (repo / name).read_bytes() == (HERE / "upstream" / stored).read_bytes(),
            name,
        )
    logs = output / "logs"
    logs.mkdir()
    env = os.environ.copy()
    env["SENTRY_DSN"] = ""
    env["JAVA_TOOL_OPTIONS"] = (
        env.get("JAVA_TOOL_OPTIONS", "")
        + " -XX:ActiveProcessorCount=2 -Djava.util.prefs.userRoot="
        + str(output / "prefs")
    )

    def git(*args):
        subprocess.run(["git", *args], cwd=repo, env=env, check=True)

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
        "Source 037da04",
    )
    git("apply", "--whitespace=error", str(HERE / "upstream/2294.patch"))
    test = repo / JAVA
    original = (HERE / "upstream/CurrencyAmountSchemaTest.java").read_bytes()
    require(test.read_bytes() == original, "Unexpected test content")
    point = b"  public void testValidCurrencyUSD() throws ValidatorLoaderException {\n"
    require(original.count(point) == 1, "Unexpected test signature")
    test.write_bytes(
        original.replace(
            point, point + b'    org.junit.Assert.fail("LOCAL_AGGREGATE_SENTINEL");\n'
        )
    )
    good, wrong = [repo / V[k] for k in ("RIGHT", "WRONG")]

    def run(name, *args, code=0, report=None):
        print("Running", name, flush=True)
        cmd = [
            gradle,
            "--console=plain",
            "--max-workers=1",
            "--no-daemon",
            "--no-scan",
            "-Dorg.gradle.jvmargs=-Xmx1152m -XX:MaxMetaspaceSize=512m -Dfile.encoding=UTF-8",
            "-Prelease.forceVersion=9.0.1-integration",
        ]
        if not resolve:
            cmd.append("--offline")
        if report:
            require(not good.exists() and not wrong.exists(), "Stale aggregate report")
        with (logs / (name + ".log")).open("wb") as f:
            result = subprocess.run(
                cmd + list(args), stdout=f, stderr=subprocess.STDOUT, cwd=repo, env=env
            )
        (logs / (name + ".status")).write_text(str(result.returncode) + "\n")
        require(
            result.returncode == code,
            f"Unexpected exit {result.returncode}. Inspect {name}.log",
        )
        if report:
            require(
                (good / "index.html").is_file() and not wrong.exists(),
                "Generated report directory mismatch",
            )
            shutil.copyfile(good / "index.html", logs / (name + ".html"))
            good.rename(logs / report)

    aggregate = ["testAggregateTestReport", "--continue"]
    select = ["--init-script", str(HERE / "selection.gradle"), "showAggregateChoices"]
    run("old-sentinel", *aggregate, report="original-report")
    run("direct-sentinel", V["TEST"], "--continue", code=1)
    (logs / "direct-xml").mkdir()
    for f in (repo / "processor/tests/build/test-results/test").glob("TEST-*.xml"):
        shutil.copyfile(f, logs / "direct-xml" / f.name)
    run("selection-before", *select)
    git(
        "apply",
        "--whitespace=error",
        str(HERE / "patches/restore-processor-tests.patch"),
    )
    run("fixed-sentinel", *select, *aggregate, code=1, report="caught-report")
    test.write_bytes(original)
    git(
        "apply", "--whitespace=error", str(HERE / "patches/retain-failure-report.patch")
    )
    run("fixed-clean", *aggregate, report="final-report")
    pack(logs, output / "runs.zip", output)
    records = V["evaluate"](output / "runs.zip")
    (output / "methods.csv").write_bytes(records.encode())
    require(
        (HERE / "evidence/methods.csv").read_bytes() == records.encode(),
        "Method differences",
    )
    print("Verified the fresh replay and generated reports.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--gradle", default="gradle")
    parser.add_argument(
        "--resolve",
        action="store_true",
        help="Allow Gradle to resolve public dependencies",
    )
    opts = parser.parse_args()
    executable = shutil.which(opts.gradle)
    require(executable, "Set --gradle to Gradle 8.14.3")
    replay(
        opts.source, opts.out.resolve(), str(Path(executable).resolve()), opts.resolve
    )
