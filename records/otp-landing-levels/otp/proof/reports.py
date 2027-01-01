"""Normalize Maven and validator evidence, excluding machine-specific metadata."""

import json
from xml.etree import ElementTree as ET

from prepare import check, digest, dump

TEST = "org.opentripplanner.graph_builder.module.AddTransitEntitiesToGraphTest"
FOCUS = "AddTransitEntitiesToGraphTest"
ADJACENT = ",".join(
    (
        FOCUS,
        "**/gtfs/mapping/*Test",
        "**/transit/model/site/*Test",
        "**/street/path/step/*Test",
        "**/street/model/edge/*Test",
        "**/graph_builder/module/osm/moduletests/elevator/*Test",
        "**/*Elevator*Test",
    )
)
COUNTS = ("tests", "failures", "errors", "skipped")
VALIDATOR = "59616efa88ea0abe83feb00bc961f925e7ac6ea5629bf5e0ca8a1cc6cc4e2ccb"
FEEDS = ("elevator-levels", "elevator-explicit", "sparseLevels", "countedStairs", "shortStairs")


def encoded(data):
    return (json.dumps(data, indent=2, ensure_ascii=False, sort_keys=True) + "\n").encode()


def focus(path):
    root = ET.parse(path)
    suite = root.getroot()
    check(suite.attrib["name"] == TEST, "unexpected test class")
    counts = {k: int(suite.attrib[k]) for k in COUNTS}
    check(counts["errors"] == counts["skipped"] == 0, "focus errors or skips")
    cases = {}
    for case in root.findall("testcase"):
        name = case.attrib["name"]
        check(name not in cases and case.attrib["classname"] == TEST, "testcase")
        failure = case.find("failure")
        cases[name] = "passed" if failure is None else failure.attrib["message"]
    check(len(cases) == counts["tests"] == 5, "focus coverage")
    check(
        sum(c != "passed" for c in cases.values()) == counts["failures"],
        "focus failure count",
    )
    return dict(suite=TEST, counts=counts, cases=cases)


def reactor(source):
    rows = []
    for file in source.rglob("target/surefire-reports/TEST-*.xml"):
        data = ET.parse(file).getroot().attrib
        module = file.parents[2].relative_to(source).as_posix()
        rows.append(
            dict(module=module, suite=data["name"], **{k: int(data[k]) for k in COUNTS})
        )
    check(rows, "no Surefire test results")
    check(not any(r["failures"] + r["errors"] for r in rows), "Surefire failures")
    return dump(sorted(rows, key=lambda r: (r["module"], r["suite"])))


def validator(folder, feed):
    data = json.loads((folder / "report.json").read_bytes())
    summary = data["summary"]
    systems = json.loads((folder / "system_errors.json").read_bytes())["notices"]
    check(not systems, "validator system errors")
    messages = data["notices"]
    for item in messages:
        item["sampleNotices"].sort(key=lambda x: json.dumps(x, sort_keys=True))
    messages.sort(key=lambda x: x["code"])
    return dict(
        feed=digest(feed.read_bytes()),
        validatorJarSha256=VALIDATOR,
        validatorVersion=summary["validatorVersion"],
        countryCode=summary["countryCode"],
        dateForValidation=summary["dateForValidation"],
        counts=summary["counts"],
        notices=messages,
        systemErrors=systems,
    )
