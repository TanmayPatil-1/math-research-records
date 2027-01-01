"""Verify the generated slope help and compare the guide-only or complete build to its sources."""

import argparse
import csv
from io import StringIO
import json
from pathlib import Path
import sys
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import junit  # noqa: E402
from sources import ROOT, PATCH, GUIDE, apply_hunks, check, digest, parse, variants  # noqa: E402


def help_sources():
    meta = json.loads((PATCH / "help.json").read_bytes())
    changes = (PATCH / "slope-help.patch").read_bytes()
    check(digest(changes) == meta["sha256"], "slope help diff")
    with ZipFile(PATCH / "help-base.zip") as z:
        check(
            len(z.namelist()) == 3 and set(z.namelist()) == set(meta["paths"]),
            "guide sources",
        )
        base = {k: z.read(k) for k in meta["paths"]}
    edits = parse("slope-help", changes, base)
    revised = {}
    for name, expected in meta["paths"].items():
        raw = base[name]
        revised[name] = apply_hunks(raw, edits[name])
        check(
            digest(raw) == expected["base"]
            and digest(revised[name]) == expected["result"],
            name,
        )
    doc = revised["doc/user/RouteRequest.md"]
    java = next(v for k, v in revised.items() if k.endswith("/WheelchairConfig.java"))
    tests = next(
        v for k, v in revised.items() if k.endswith("/WheelchairConfigTest.java")
    )
    lines = [
        b"Each percentage point above `maxSlope` adds this factor times",
        b"the original cost. With a factor of 1, two percentage points above",
        b"the limit triple the cost. Use 0 to remove the extra cost. Negative",
        b"values are rejected. A cost penalty still permits steep edges.",
    ]
    check(
        b"\n".join(lines) in doc and b"\n            ".join(lines) in java,
        "generated help and mapper",
    )
    check(b"Set to negative to disable routing" not in doc, "stale guide")
    for case in (
        b"zeroSlopeExceededReluctanceIsAllowed",
        b"negativeSlopeExceededReluctanceIsRejected",
    ):
        check(tests.count(case) == 1, "two configuration tests")
    return revised


def check_tree(path, with_routing):
    versions, all_files = variants()
    expected = dict(all_files if with_routing else versions["base"])
    expected[GUIDE] = all_files[GUIDE]
    expected.update(help_sources())
    check(len(expected) == 17, "separate scopes")
    for name, content in expected.items():
        p = path / name
        check(not p.exists() if content is None else p.read_bytes() == content, name)
    print("All 17 source paths agree with the checkout.")


def reports(complete=True):
    cases = {
        "stale-help": (79, 0, 1, 0),
        "guide-tests": (79, 0, 0, 0),
        "reactor": (10374, 0, 0, 20),
    }
    if complete:
        cases["complete-stack"] = (10376, 0, 0, 20)
    results = {}
    for name, numbers in cases.items():
        source = (ROOT / "evidence" / (name + ".csv")).read_bytes()
        raw = list(csv.DictReader(StringIO(source.decode())))
        total = junit.totals(source)
        check(tuple(total[k] for k in junit.FIELDS) == numbers, name)
        results[name] = {
            r["module"] + "/" + r["suite"]: tuple(int(r[k]) for k in junit.FIELDS)
            for r in raw
        }
        check(len(results[name]) == len(raw), "unique suites")
        docs = [r for r in raw if r["suite"].endswith(".RouteRequestDocTest")]
        check(
            len(docs) == 1 and int(docs[0]["errors"]) == numbers[2],
            name + " generated file test",
        )
        print(
            name,
            total["passed"],
            "passed,",
            total["skipped"],
            "skipped,",
            total["errors"],
            "errors",
        )

    def diff(a, b):
        check(results[a].keys() == results[b].keys(), a + " suite names")
        return {
            k: tuple(v - j for v, j in zip(results[b][k], results[a][k]))
            for k in results[a]
            if results[a][k] != results[b][k]
        }

    changes = diff("stale-help", "guide-tests")
    check(
        len(changes) == 1
        and next(iter(changes)).endswith(".RouteRequestDocTest")
        and list(changes.values()) == [(0, 0, -1, 0)],
        "only generated page error",
    )
    if complete:
        changes = diff("reactor", "complete-stack")
        check(
            len(changes) == 1
            and next(iter(changes)).endswith(".WheelchairConfigTest")
            and list(changes.values()) == [(2, 0, 0, 0)],
            "two new tests",
        )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--checkout", type=Path)
    p.add_argument(
        "--with-routing",
        action="store_true",
        help="expect all three routing patches too",
    )
    a = p.parse_args()
    help_sources()
    if a.checkout:
        check_tree(a.checkout, a.with_routing)
    reports()
