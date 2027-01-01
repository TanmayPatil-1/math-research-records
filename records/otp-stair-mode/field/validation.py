"""Compare complete missing-recommended notices with the supplied pathway records."""

import json
from collections import Counter
from zipfile import ZipFile

from project import check, file_hash, rows

JAR_SHA = "59616efa88ea0abe83feb00bc961f925e7ac6ea5629bf5e0ca8a1cc6cc4e2ccb"
RECOMMENDED = {"1": "length", "2": "stair_count", "4": "traversal_time", "5": "traversal_time"}


def summary(folder, source, country):
    report = json.loads((folder / "report.json").read_bytes())
    system = json.loads((folder / "system_errors.json").read_bytes())
    head = report["summary"]
    check(not system["notices"] and head["validatorVersion"] == "9.0.1", "validator version or system error")
    check(head["dateForValidation"] == "2027-01-01" and head["countryCode"] == country, "validator options")
    notices = {n["code"]: n for n in report["notices"]}
    recommended = notices["missing_recommended_field"]
    check(len(recommended["sampleNotices"]) == recommended["totalNotices"], "incomplete recommended samples")
    found = Counter(
        (r["csvRowNumber"], r["fieldName"])
        for r in recommended["sampleNotices"] if r["filename"] == "pathways.txt"
    )
    expected = Counter()
    modes = Counter()
    with ZipFile(source) as z:
        for idx, r in enumerate(rows(z, "pathways"), 2):
            field = RECOMMENDED[r["pathway_mode"]]
            if not r.get(field):
                expected[idx, field] += 1
                modes[r["pathway_mode"] + " " + field] += 1
    check(expected == found, "recommended values do not match pathways")
    return {
        "input_sha256": file_hash(source),
        "country": country,
        "validation_date": head["dateForValidation"],
        "cli_version": head["validatorVersion"],
        "cli_jar_sha256": JAR_SHA,
        "system_errors": 0,
        "validation_errors": sum(n["totalNotices"] for n in notices.values() if n["severity"] == "ERROR"),
        "missing_recommended_on_pathways": dict(modes),
        "notices": {k: {"count": n["totalNotices"], "severity": n["severity"]} for k, n in notices.items()},
    }
