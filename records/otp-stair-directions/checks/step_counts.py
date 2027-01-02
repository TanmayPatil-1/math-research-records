"""Read the six PathwayStepsTest results from a clean local Surefire report."""

from argparse import ArgumentParser
from csv import writer
from io import StringIO
from pathlib import Path
import re
from xml.etree import ElementTree as ET

SUITE = "org.opentripplanner.street.path.step.PathwayStepsTest"
CONTROL = "ordinaryWalkwaysKeepTheirExistingSteps"


def results(before, after):
    xml = f"TEST-{SUITE}.xml"
    failed = ET.parse(before / xml).getroot()
    passed = ET.parse(after / xml).getroot()
    cases = {t.attrib["name"]: t for t in failed.findall("testcase")}
    green = {t.attrib["name"]: t for t in passed.findall("testcase")}
    if len(cases) != 6 or cases.keys() != green.keys() or CONTROL not in cases:
        raise ValueError("Different tests")
    for suite, failures in [(failed, 5), (passed, 0)]:
        if (
            suite.attrib["name"] != SUITE
            or len(suite.findall("testcase")) != 6
            or int(suite.attrib["tests"]) != 6
            or int(suite.attrib["errors"])
            or int(suite.attrib["skipped"])
            or int(suite.attrib["failures"]) != failures
        ):
            raise ValueError("Unexpected suite outcome")
    rows = []
    for name, case in sorted(cases.items()):
        error = case.find("failure")
        if name == CONTROL and error is None:
            rows.append([name, "pass", 2, 2, ""])
        else:
            if name == CONTROL or error is None:
                raise ValueError(name)
            match = re.search(
                r"expected +: (\d+)\nbut was +: (\d+)\n"
                r"iterable was: \[StreetStep\{.*distance: (\d+)\.0\}\]",
                error.attrib["message"].replace("\r\n", "\n"),
            )
            if not match:
                raise ValueError("Unexpected failure in " + name)
            rows.append([name, "failure", *match.groups()])
    out = StringIO(newline="")
    csv = writer(out, lineterminator="\n")
    csv.writerow(
        [
            "test",
            "before_status",
            "required_steps",
            "before_steps",
            "single_step_meters",
        ]
    )
    csv.writerows(rows)
    return out.getvalue().encode("utf8")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "before", type=Path, help="test-only street/target/surefire-reports"
    )
    parser.add_argument(
        "after", type=Path, help="corrected street/target/surefire-reports"
    )
    parser.add_argument("table", type=Path, help="saved step-counts.csv")
    args = parser.parse_args()
    if results(args.before, args.after) != args.table.read_bytes():
        raise ValueError("Different step counts")
    print("Six tests match. Five merged steps on the old mapper, one passing control.")
