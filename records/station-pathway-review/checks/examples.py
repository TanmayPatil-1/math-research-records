"""Offline checks against fictional, hand-specified station review examples."""

import argparse
from collections import Counter
import csv
from hashlib import sha256
from io import TextIOWrapper
import json
from pathlib import Path
import subprocess
import sys
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
FIXTURES = PACKET / "fixtures"
sys.path[:0] = [str(PACKET), str(FIXTURES)]

import build  # noqa: E402
import station_review  # noqa: E402


def require(condition, description):
    if not condition:
        raise ValueError(description)


def unique_keys(pairs):
    data = {}
    for key, value in pairs:
        require(key not in data, "Duplicate JSON field.")
        data[key] = value
    return data


def decode(data):
    return json.loads(data.decode("utf-8-sig"), object_pairs_hook=unique_keys)


def load(path):
    return decode(path.read_bytes())


def canonical(data):
    # Distinguish booleans, floats, integers and strings. Field ordering is immaterial.
    return json.dumps(data, sort_keys=True, allow_nan=False, separators=(",", ":"))


def compare(actual, expected, name):
    require(canonical(actual) == canonical(expected), f"Report differs for {name}.")


def check_demo(report_dir=None):
    """Check stored validator provenance and optional local count and notice records."""
    source = FIXTURES / "demo.zip"
    reference = load(HERE / "demo-validation.json")
    require(sha256(source.read_bytes()).hexdigest() == reference["demo_sha256"], "Unexpected demo ZIP.")
    with ZipFile(source) as archive:
        names = sorted(archive.namelist())

        def table(name):
            with archive.open(name + ".txt") as stream:
                with TextIOWrapper(stream, encoding="utf-8", newline="") as text:
                    return list(csv.DictReader(text, strict=True))

        counts = reference["counts"]
        require(len(table("agency")) == counts["Agencies"] == 1, "Demo agency count.")
        require(len(table("stops")) == counts["Stops"] == 14, "Demo stop count.")
        require(len(table("routes")) == counts["Routes"] == 1, "Demo route count.")
        trips = table("trips")
        calls = table("stop_times")
        require(len(trips) == counts["Trips"] == 26, "Demo trip count.")
        require(len(calls) == 78, "Demo stop-time count.")
        require(Counter(x["trip_id"] for x in calls) == {x["trip_id"]: 3 for x in trips}, "Demo trip sequence.")
        require(len({x["shape_id"] for x in table("shapes")}) == counts["Shapes"] == 2, "Demo shapes.")
        pathways = table("pathways")
        require(len(pathways) == 13 and len(table("levels")) == 7, "Demo graph size.")
        require(all(r["is_bidirectional"] == "1" for r in pathways), "Unexpected one-way demo row.")
        missing = []
        for i, row in enumerate(pathways, 2):
            mode = row["pathway_mode"]
            key = {"1": "length", "2": "stair_count", "5": "traversal_time"}[mode]
            if row[key] == "":
                missing.append({"record": i, "pathway_id": row["pathway_id"], "field": key})
    compare(missing, reference["pathway_records"], "demo recommended fields")
    require(reference["warnings"] == len(missing) == 4, "Unexpected warning count.")
    require(reference["system_errors"] == reference["validation_errors"] == 0, "Stored validation counts.")
    if report_dir is None:
        return
    report = load(report_dir / "report.json")
    system = load(report_dir / "system_errors.json")
    require(not system["notices"], "Local validator reported a system error.")
    head = report["summary"]
    require(head["validatorVersion"] == reference["version"], "Validator version differs.")
    require(head["countryCode"] == reference["country"], "Validator country differs.")
    require(head["dateForValidation"] == reference["date"], "Validator date differs.")
    require(head["feedInfo"]["publisherName"] == reference["publisher"], "Unexpected feed publisher.")
    compare(sorted(head["files"]), names, "validator table inventory")
    compare(head["counts"], counts, "validator counts")
    require(len(report["notices"]) == 1, "Unexpected validator notice codes.")
    notice = report["notices"][0]
    require(notice["code"] == reference["notice_code"] and notice["severity"] == "WARNING",
            "Unexpected notice code or severity.")
    require(notice["totalNotices"] == len(missing), "Unexpected number of local notices.")
    samples = sorted(notice["sampleNotices"], key=lambda n: n["csvRowNumber"])
    compare(samples, [
        {"filename": "pathways.txt", "csvRowNumber": r["record"], "fieldName": r["field"]} for r in missing
    ], "validator warning samples")
    print("Matched the local demo validator report and all four pathway warnings.")


def command(path, expected):
    """Exercise the public CLI without generating an output file."""
    result = subprocess.run(
        [sys.executable, "-IB", str(PACKET / "station_review.py"), str(path)],
        cwd=PACKET, stdin=subprocess.DEVNULL, capture_output=True, timeout=20,
    )
    name = path.name
    if expected is None:
        require(result.returncode == 2, "Unexpected rejection status for " + name)
        require(result.stdout == b"", "Rejected CLI case emitted a report for " + name)
        require(result.stderr.strip() and b"Traceback" not in result.stderr, "Missing or unhandled error for " + name)
        return
    require(result.returncode == 0, "CLI failed on " + name)
    compare(decode(result.stdout), expected, "CLI " + name)
    if "pathways.txt" in expected["unavailable"]:
        require(b"pathways.txt" in result.stderr, "Missing pathways notice omitted for " + name)


def check_cases(index, shell):
    require(index["format"] == "station-review-fixtures/1", "Unsupported example index.")
    totals = Counter()
    for case in index["accepted"]:
        source = FIXTURES / case["archive"]
        expected = load(FIXTURES / case["expected"])
        compare(station_review.review(source), expected, case["name"])
        totals.update(r["rule"] for r in expected["findings"])
        if shell:
            command(source, expected)
    for case in index["rejected"]:
        source = FIXTURES / case["archive"]
        try:
            station_review.review(source)
        except station_review.ReviewError as exc:
            require(str(exc).strip(), "Empty error message for " + case["name"])
        else:
            raise ValueError("Unsupported input returned a report for " + case["name"])
        if shell:
            command(source, None)
    require(totals == {"STAIR_COUNT": 11, "LANDING": 22, "GAP": 9}, "Unexpected fixture totals.")
    mode = "Direct calls and CLI" if shell else "Direct calls"
    print(f"{mode} matched {len(index['accepted'])} reports and {len(index['rejected'])} expected rejections.")


def verify_export(index, selected, path):
    by_name = {k["name"]: k for k in index["accepted"]}
    require(selected in by_name, "Choose a named accepted example from fixtures/cases.json.")
    require(path.is_file() and path.stat().st_size <= 1_048_576, "Choose a small, regular JSON example export.")
    compare(load(path), load(FIXTURES / by_name[selected]["expected"]), selected)
    print(f"Export matched the hand-specified {selected} example.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--shell", action="store_true", help="also test each case through the command line")
    parser.add_argument("--case", help="accepted case name to compare, for example demo")
    parser.add_argument("--export", type=Path, help="local browser or CLI JSON export of that fixture")
    parser.add_argument("--validator-report", type=Path, help="local GTFS Validator 9.0.1 output for demo.zip")
    args = parser.parse_args()
    if bool(args.case) != bool(args.export):
        parser.error("--case and --export must be used together")
    alternatives = build.verify()
    if alternatives:
        print("Decoded contents matched with different DEFLATE encodings in", ", ".join(alternatives))
    check_demo(args.validator_report)
    index = load(FIXTURES / "cases.json")
    check_cases(index, args.shell)
    if args.export:
        verify_export(index, args.case, args.export)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
        sys.exit("Example check failed. " + str(exc))
