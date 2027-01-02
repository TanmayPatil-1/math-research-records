"""Summarize Surefire XML from clean trees. Do not export machine settings or logs."""

import argparse
from collections import Counter
import csv
import io
from pathlib import Path
from xml.etree import ElementTree as ET

HEADER = ("module", "suite", "tests", "failures", "errors", "skipped")
FIELDS = HEADER[2:]


def check(value, why):
    if not value:
        raise ValueError(why)


def summarize(root):
    result = []
    broken = []
    for path in sorted(root.glob("**/target/surefire-reports/TEST-*.xml")):
        module = path.parents[2].relative_to(root).as_posix()
        r = ET.parse(path).getroot()
        check(r.tag == "testsuite", path.name)
        suite = r.attrib["name"]
        counts = {k: int(r.attrib[k]) for k in FIELDS}
        tests = r.findall("testcase")
        # Nested JUnit tests can be reported under an enclosing test class.
        measured = Counter(
            t.tag
            for test in tests
            for t in test
            if t.tag in ("failure", "error", "skipped")
        )
        check(
            (len(tests), measured["failure"], measured["error"], measured["skipped"])
            == tuple(counts.values()),
            (path.name, counts, len(tests), measured),
        )
        result.append((module, suite, *counts.values()))
        for test in tests:
            if test.find("failure") is not None or test.find("error") is not None:
                broken.append(suite + "." + test.attrib["name"])
    check(result, "no Surefire XML found")
    out = io.StringIO(newline="")
    w = csv.writer(out, lineterminator="\n")
    w.writerow(HEADER)
    w.writerows(sorted(result))
    return out.getvalue().encode(), sorted(broken)


def totals(data):
    reader = csv.DictReader(io.StringIO(data.decode()))
    check(tuple(reader.fieldnames) == HEADER, reader.fieldnames)
    total = Counter()
    for r in reader:
        counts = {k: int(r[k]) for k in FIELDS}
        check(
            min(counts.values()) >= 0
            and counts["tests"] >= sum(counts[k] for k in FIELDS[1:]),
            r,
        )
        total.update(counts)
        total["suites"] += 1
    total["passed"] = total["tests"] - sum(total[k] for k in FIELDS[1:])
    return total


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "tree", type=Path, help="clean local Maven source root after the run"
    )
    parser.add_argument(
        "--compare", type=Path, help="compare all suite names and counts with this CSV"
    )
    parser.add_argument("--export", type=Path, help="save the result as a new CSV")
    args = parser.parse_args()
    result, broken = summarize(args.tree)
    print(dict(totals(result)))
    for name in broken:
        print(name)
    if args.compare:
        check(result == args.compare.read_bytes(), "different suite names or counts")
        print("Suite names and counts agree.")
    if args.export:
        with args.export.open("xb") as f:
            f.write(result)
