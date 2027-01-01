"""Normalize statistics from a local MobilityData GTFS Validator CLI report."""

from collections import Counter
import json

from service import check


def warnings(site):
    expected = {}
    field = {"1": "length", "2": "stair_count", "3": "traversal_time", "4": "traversal_time",
             "5": "traversal_time", "6": "length", "7": "length"}
    for p in site.paths.values():
        name = field[p["pathway_mode"]]
        if p.get(name, "") == "":
            expected[p["record"]] = name
    return expected


def normalize(folder, site, input_sha256):
    raw = json.loads((folder / "report.json").read_bytes())
    system = json.loads((folder / "system_errors.json").read_bytes())
    summary = raw["summary"]
    check(summary["validatorVersion"] == "9.0.1", "wrong validator version")
    check(summary["dateForValidation"] == "2027-01-01", "wrong validation date")
    check(not system["notices"], "validator system errors")
    notices = {}
    for notice in raw["notices"]:
        check(notice["code"] not in notices, "duplicate notice")
        notices[notice["code"]] = {
            "severity": notice["severity"],
            "count": notice["totalNotices"],
        }
    recommended = next(r for r in raw["notices"] if r["code"] == "missing_recommended_field")
    reported = {
        sample["csvRowNumber"]: sample["fieldName"]
        for sample in recommended["sampleNotices"] if sample["filename"] == "pathways.txt"
    }
    check(len(reported) == recommended["totalNotices"], "incomplete warning samples")
    check(reported == warnings(site), "warning list differs from source records")
    parts = Counter(
        f'{p["pathway_mode"]} {reported[p["record"]]}'
        for p in site.paths.values() if p["record"] in reported
    )
    return {
        "input_sha256": input_sha256,
        "validator": summary["validatorVersion"],
        "country": summary["countryCode"],
        "date": summary["dateForValidation"],
        "system_errors": len(system["notices"]),
        "notices": notices,
        "missing_recommended_by_mode_and_field": parts,
        "errors": [
            {k: r.get(k) for k in ("filename", "csvRowNumber", "fieldName")}
            for n in raw["notices"] if n["severity"] == "ERROR" for r in n["sampleNotices"]
        ],
    }
