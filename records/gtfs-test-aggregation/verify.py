"""Reconstruct the lost test set from Gradle output and independent JUnit records."""

import argparse
import csv
import json
import re
import runpy
import subprocess
import tempfile
from collections import Counter
from io import StringIO
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
E = HERE / "evidence"
MINI = runpy.run_path(str(HERE / "mini.py"))
G = runpy.run_path(str(HERE / "check_guard.py"))
require = MINI["require"]
PROBE = ("CurrencyAmountSchemaTest", "testValidCurrencyUSD")
FLAG = "LOCAL_AGGREGATE_SENTINEL"
STAGES = ("old-sentinel", "direct-sentinel", "fixed-sentinel", "fixed-clean")
TEST = ":processor:tests:test"
RIGHT = "build/reports/tests/test/aggregated-results/"
WRONG = "build/reports/tests/unit-test/aggregated-results/"
WORKFLOWS = [".github/workflows/" + i + ".yml" for i in ["docker", "test_pack_doc"]]
FILES = {
    "settings.gradle": "settings.gradle",
    "build.gradle": "build.gradle",
    "processor/tests/build.gradle": "processor-tests.gradle",
    "processor/notices/tests/build.gradle": "notice-tests.gradle",
    "gradle/wrapper/gradle-wrapper.properties": "gradle-wrapper.properties",
    **{w: w.removeprefix(".github/") for w in WORKFLOWS},
}


def test_results(log):
    # Treat results as a multiset because two packages use the same JUnit class names.
    outcomes = Counter()
    for line in log.splitlines():
        if line.startswith("> Task "):
            continue
        m = re.fullmatch(r"(.+?) > (.+) (PASSED|FAILED|SKIPPED)", line)
        if m:
            outcomes[m.groups()] += 1
    return outcomes


def index_counts(html):
    return [int(n) for n in re.findall(r'<div class="counter">(\d+)</div>', html)[:3]]


def check_choices():
    demo = json.loads((E / "mini.json").read_bytes())
    require(set(demo) == {x[0] for x in MINI["CASES"]}, "Demo selection")
    for tag, _, code, count, failed in MINI["CASES"]:
        row = demo[tag]
        require(
            [row["exit"], row["tests"], row["failed"], row["skipped"]]
            == [code, count, failed, 0],
            tag,
        )
        choices = row["choices"]
        require(
            choices[":processor:tests"]
            == (":tests" if tag == "original" else ":processor:tests"),
            tag,
        )
        require(choices[":processor:notices:tests"] == ":processor:notices:tests", tag)
    print(
        "Resolved four minimal cases. A distinct group and removal of the empty project each restore the failure."
    )


def check_guard():
    cases = json.loads((E / "guard.json").read_bytes())
    require(set(cases) == set(G["CASES"]), "guard case set")
    for name, (code, n, message, _) in G["CASES"].items():
        require(cases[name] == {"exit": code, "requests": n, "message": message}, name)
    for name, expect in (
        ("before", (1, 19, G["WRONG"], [])),
        ("after", (0, 18, G["GOOD"], [])),
    ):
        code = int((E / f"guard-{name}.status").read_text())
        log = (E / f"guard-{name}.log").read_text(encoding="utf-8")
        G["parse"](code, log, expect)
        require(
            ("BUILD FAILED" if code else "BUILD SUCCESSFUL") in log, "guard " + name
        )
    print(
        "Confirmed five standalone guard outcomes and the two recorded upstream checks."
    )


def check_plans():
    for phase, expected in (("before", False), ("direct", True), ("after", True)):
        plan = (E / f"plan-{phase}.txt").read_text(encoding="utf-8")
        require("BUILD SUCCESSFUL" in plan, phase + " dry run")
        jobs = re.findall(r"^(:[^ ]+) SKIPPED$", plan, re.MULTILINE)
        require((TEST in jobs) == expected, phase + " requested test")
        require(
            (":tests:test" in jobs) == (phase == "before"), phase + " empty project"
        )
        require(
            (":processor:notices:tests:test" in jobs) == (phase != "direct"),
            phase + " peer",
        )
        require(
            (":testAggregateTestReport" in jobs) == (phase != "direct"),
            phase + " aggregate",
        )
    print("Confirmed three independent Gradle dry-run task lists.")


def patch_checks():
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        subprocess.run(["git", "init", "-q"], cwd=folder, check=True)
        saved = {}
        with (E / "master.csv").open(newline="", encoding="utf-8") as f:
            rows = list(csv.DictReader(f))
        require({r["file"] for r in rows} == set(FILES), "Master source list")
        for row in rows:
            name = row["file"]
            src = HERE / "upstream" / FILES[name]
            target = folder / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(src.read_bytes())
            blob = subprocess.check_output(
                ["git", "hash-object", "--no-filters", name], cwd=folder, text=True
            ).strip()
            require(
                blob == row["github_blob"] and row["matched_pinned_source"] == "true",
                name,
            )
            saved[name] = target.read_text(encoding="utf-8")
        for name in ("restore-processor-tests", "retain-failure-report"):
            subprocess.run(
                [
                    "git",
                    "apply",
                    "--whitespace=error",
                    str(HERE / "patches" / (name + ".patch")),
                ],
                cwd=folder,
                check=True,
            )
        changes = {}
        for name, old in saved.items():
            new = (folder / name).read_text(encoding="utf-8")
            if new != old:
                changes[name] = (old, new)
        require(
            set(changes) == set(WORKFLOWS + ["settings.gradle"]),
            "Unexpected patch scope",
        )
        old, new = changes["settings.gradle"]
        require(
            old.count("include 'tests'\n") == 1
            and new == old.replace("include 'tests'\n", ""),
            "one-line change",
        )
        require(
            "include 'processor:tests'" in new
            and "include 'processor:notices:tests'" in new,
            "nested test projects",
        )
        for w in WORKFLOWS:
            old, new = changes[w]
            require(old.count(WRONG) == new.count(RIGHT) == 1, w)
            require(
                old.replace(WRONG, RIGHT).replace(
                    "run: ./gradlew testAggregateTestReport\n",
                    "run: ./gradlew testAggregateTestReport --continue\n",
                )
                == new,
                w,
            )
    print(
        "Matched seven upstream blobs. The two candidate patches touch only the one include and two report steps."
    )


def direct_methods(archive):
    cases = {}
    for name in sorted(archive.namelist()):
        if not name.startswith("direct-xml/"):
            continue
        suite = ET.fromstring(archive.read(name))
        for test in suite.findall("testcase"):
            fqcn = test.attrib["classname"]
            require(
                fqcn.startswith("org.mobilitydata.gtfsvalidator.processor.tests."), fqcn
            )
            k = fqcn.split(".")[-1], test.attrib["name"]
            require(
                k not in cases
                and test.find("skipped") is None
                and test.find("error") is None,
                k,
            )
            failure = test.find("failure")
            if failure is not None:
                require(FLAG in failure.attrib["message"] and k == PROBE, k)
            cases[k] = "FAILED" if failure is not None else "PASSED"
    require(
        len(cases) == 62 and len(set(k[0] for k in cases)) == 11,
        "11 test classes expected",
    )
    require(
        [k for k, v in cases.items() if v == "FAILED"] == [PROBE], "One forced failure"
    )
    return cases


def evaluate(path):
    with ZipFile(path) as z:
        require(len(z.namelist()) == len(set(z.namelist())), "Duplicate entries")

        def read(file):
            return z.read(file).decode("utf-8")

        methods = direct_methods(z)
        old, direct, caught, clean = STAGES
        for tag, exit_code, total, fails in [
            (old, 0, 1293, 0),
            (direct, 1, 62, 1),
            (caught, 1, 1355, 1),
            (clean, 0, 1355, 0),
        ]:
            log = read(tag + ".log")
            require(int(read(tag + ".status").strip()) == exit_code, tag)
            require(("BUILD FAILED" if exit_code else "BUILD SUCCESSFUL") in log, tag)
            results = test_results(log)
            require(
                sum(results.values()) == total,
                (tag, "test count", sum(results.values())),
            )
            require(
                sum(n for (_, _, s), n in results.items() if s == "FAILED") == fails,
                tag + " failure count",
            )
            require(all(s != "SKIPPED" for (_, _, s) in results), tag)
            require(
                (
                    bool(
                        re.search(
                            r"^> Task " + re.escape(TEST) + r"(?: FAILED)?$",
                            log,
                            re.MULTILINE,
                        )
                    )
                )
                == (tag != old),
                tag + " task",
            )
            if tag != direct:
                require(
                    index_counts(read(tag + ".html")) == [total, fails, 0],
                    tag + " independent HTML counts",
                )
        previous = MINI["parse_choices"](read("selection-before.log"))
        fixed = MINI["parse_choices"](read(caught + ".log"))
        require(
            previous[":processor:tests"] == ":tests"
            and fixed[":processor:tests"] == ":processor:tests",
            "component",
        )
        require(
            previous[":processor:notices:tests"]
            == fixed[":processor:notices:tests"]
            == ":processor:notices:tests",
            "control",
        )
        require(
            FLAG in read("caught-class.html"), "Failure was missing from generated HTML"
        )
        a, b, c, d = [test_results(read(t + ".log")) for t in STAGES]
        require(
            b == Counter((cls, m, v) for (cls, m), v in methods.items()),
            "Direct XML and log disagree",
        )
        require(c == a + b, "Aggregate delta differs from direct module")
        require(
            d == a + Counter((cls, m, "PASSED") for cls, m in methods),
            "Unexpected clean method",
        )
        require(
            not ({(cls, m) for cls, m, status in a} & methods.keys()),
            "Method name collision",
        )
        rows = StringIO(newline="")
        writer = csv.writer(rows, lineterminator="\n")
        writer.writerow(
            (
                "class",
                "method",
                "old_aggregate",
                "direct",
                "fixed_aggregate",
                "clean_aggregate",
            )
        )
        for (cls, m), v in sorted(methods.items()):
            writer.writerow((cls, m, "ABSENT", v, v, "PASSED"))
        print(
            "The 62 missing methods in 11 classes match the direct module exactly. The repaired aggregate catches the marker and then passes all 1355 tests."
        )
        return rows.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results", type=Path)
    args = parser.parse_args()
    check_choices()
    check_guard()
    check_plans()
    patch_checks()
    for result in (
        [args.results] if args.results else [E / "runs.zip", E / "replay.zip"]
    ):
        print(result.name)
        require(
            evaluate(result) == (E / "methods.csv").read_bytes().decode("utf-8"),
            "Saved table drift",
        )


if __name__ == "__main__":
    main()
