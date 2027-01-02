"""Verify the S5 stair-direction study. The default replay runs entirely offline."""

import argparse
from collections import Counter
import csv
from io import StringIO
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "checks"))
import figure  # noqa: E402
import junit  # noqa: E402
import sources  # noqa: E402
import viewer  # noqa: E402
from sources import check, digest  # noqa: E402
from step_counts import CONTROL, SUITE  # noqa: E402

TRANSIT = "96f5c8ac027219907cc1852fb26955191d094079cc268824808b338883ef60f8"
STAIRS = "cb883c6168de0aa09777a1e37f3335ce10c90893f94f42488c0506445e037297"
LANDING = "8fe9ceb363946019a5dfecb65f2baf9d0850f5c1d09d471e21fff39b0e54ca2b"
EVIDENCE = ROOT / "evidence"


def manifest(root, expected=None):
    raw = (root / "SHA256SUMS").read_bytes()
    if expected:
        check(digest(raw) == expected, "unexpected reference edition")
    found = set()
    for line in raw.decode("utf8").splitlines():
        value, name = line.split("  ", 1)
        target = root / name
        check(
            name not in found
            and target.resolve().is_relative_to(root.resolve())
            and not target.is_symlink(),
            name,
        )
        check(digest(target.read_bytes()) == value, name)
        found.add(name)
    check(found, "empty manifest")
    print(root.name, len(found), "listed files agree.", flush=True)


def table(data):
    return list(csv.DictReader(StringIO(data.decode("utf-8"), newline="")))


def results(data):
    rows = table(data)
    index = {
        (r["module"], r["suite"]): tuple(int(r[k]) for k in junit.FIELDS) for r in rows
    }
    check(len(index) == len(rows), "ambiguous suite")
    return index


def suites(stairs, transit):
    tests = table((EVIDENCE / "step-counts.csv").read_bytes())
    check(len(tests) == len({t["test"] for t in tests}) == 6, "regression set")
    check(
        Counter(t["before_status"] for t in tests) == {"pass": 1, "failure": 5},
        "control outcomes",
    )
    lengths = []
    for t in tests:
        if t["test"] == CONTROL:
            check(
                t["before_status"] == "pass"
                and t["before_steps"] == t["required_steps"] == "2",
                "walkway control",
            )
        else:
            check(
                t["before_status"] == "failure"
                and t["before_steps"] == "1"
                and int(t["required_steps"]) > 1,
                "merged step",
            )
            lengths.append(int(t["single_step_meters"]))
    check(sorted(lengths) == [10, 11, 13, 47, 68], "merged distances")
    failed = (EVIDENCE / "test-only.csv").read_bytes()
    focus = (EVIDENCE / "related.csv").read_bytes()
    original = (stairs / "tests/reactor.csv").read_bytes()
    full = (EVIDENCE / "reactor.csv").read_bytes()
    key = ("street", SUITE)
    check(results(failed) == {key: (6, 5, 0, 0)}, "regressions before the fix")
    companions = (transit / "evidence/complete-stack.csv").read_bytes()
    together = (EVIDENCE / "combined.csv").read_bytes()
    check(
        key not in results(companions)
        and results(together) == {**results(companions), key: (6, 0, 0, 0)},
        "combined suites",
    )
    selected = results(focus)
    new = results(full)
    prev = results(original)
    check(key not in prev and new == {**prev, key: (6, 0, 0, 0)}, "application suites")
    check(
        selected.get(key) == (6, 0, 0, 0) and selected.items() <= new.items(),
        "focused suite coverage",
    )
    for label, csv_bytes, counts in [
        ("Routing only", original, (10343, 20, 0, 0)),
        ("With directions", full, (10349, 20, 0, 0)),
        ("All six changes", together, (10362, 20, 0, 0)),
        ("Focused", focus, (100, 0, 0, 0)),
        ("Regression controls", failed, (1, 0, 5, 0)),
    ]:
        summary = junit.totals(csv_bytes)
        check(
            tuple(summary[col] for col in ("passed", "skipped", "failures", "errors"))
            == counts,
            label,
        )
        print(
            label,
            summary["passed"],
            "passed,",
            summary["skipped"],
            "skipped,",
            summary["failures"],
            "failures",
            flush=True,
        )


def call(script, *args):
    subprocess.run(
        [sys.executable, "-IB", str(ROOT / script), *args], cwd=ROOT, check=True
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--case", help="print a first journey, e.g. enter-000300817015-walk"
    )
    parser.add_argument(
        "--negative",
        action="store_true",
        help="also require rejection of 11,012 in-memory errors",
    )
    parser.add_argument(
        "--landing",
        type=Path,
        help="extracted LandingLevels for the three-feed link study",
    )
    args = parser.parse_args()
    manifest(ROOT)
    archive = ROOT / "inputs/StairMode.zip"
    check(digest(archive.read_bytes()) == STAIRS, "StairMode reference")
    extra = ROOT / "inputs/TransitChecks.zip"
    check(digest(extra.read_bytes()) == TRANSIT, "TransitChecks reference")
    with TemporaryDirectory(prefix="station-signs-") as tmp:
        with ZipFile(archive) as source:
            source.extractall(tmp)
        stairs = Path(tmp) / "StairMode"
        with ZipFile(extra) as source:
            source.extractall(tmp)
        transit = Path(tmp) / "TransitChecks"
        manifest(transit)
        builds = sources.versions(stairs)
        sources.all_changes(transit, builds)
        suites(stairs, transit)
        viewer.verify()
        figure.verify()
        call("comparison/one.py")
        options = ["--case", args.case] if args.case else []
        call("comparison/compare.py", "--stairs", stairs, *options)
        if args.negative:
            call("comparison/negative.py", "--stairs", stairs)
    if args.landing:
        kit = args.landing.resolve()
        manifest(kit, LANDING)
        call("isolated/scope.py", "--landing", kit)
        call("isolated/isolated.py", "--landing", kit)
    else:
        print(
            "For the additional three-feed replay, supply --landing with the extracted LandingLevels kit."
        )
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
