"""Build or check the single-file report reader using only verified CLI records."""

from pathlib import Path
import argparse
import csv
import io
import json
import runpy
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
V = runpy.run_path(str(ROOT / "verify.py"))
require = V["require"]
E = ROOT / "evidence"
PAIRS = [
    ("visible_bad", "visible_fixed", "routes.txt", 3, "route_color"),
    ("url_bad", "url_fixed", "routes.txt", 2, "route_url"),
    ("probe_endpoint_stops_error", "probe_endpoint", "stops.txt", 3, "stop_lat"),
    ("parse_error", "baseline", "agency.txt", 2, "agency_url"),
]
BUILDS = ["broken_ring", "typo_wrapped", "mixed_bad_stop", "spdx_bad_stop"]


def delta(left, right, file, row, column):
    with (
        ZipFile(ROOT / "fixtures" / (left + ".zip")) as a,
        ZipFile(ROOT / "fixtures" / (right + ".zip")) as b,
    ):
        require(set(a.namelist()) == set(b.namelist()), "file list")
        require(
            [n for n in a.namelist() if a.read(n) != b.read(n)] == [file], "single file"
        )

        def rows(z):
            return list(csv.reader(io.StringIO(z.read(file).decode("utf-8-sig"))))

        x, y = rows(a), rows(b)
        i, j = row - 1, x[0].index(column)
        change = [x[i][j], y[i][j]]
        x[i][j] = change[1]
        require(x == y and change[0] != change[1], "single field")
        return change


def render():
    with ZipFile(E / "runs.zip") as z:
        require(
            V["cases"](z.read) == (E / "fixtures.csv").read_bytes(),
            "CLI evidence changed",
        )

        def brief(arm, name):
            r = V["load"](z.read(arm + "/" + name + "/report.json"))
            r["summary"] = {"validatorVersion": r["summary"]["validatorVersion"]}
            return dict(name=name + ".zip", report=r, coverage=arm == "candidate")

        demo = []
        for a, b, f, r, c in PAIRS:
            demo.append(
                dict(
                    key=a,
                    field=c,
                    location=f + " · row " + str(r),
                    values=delta(a, b, f, r, c),
                    runs=[brief("candidate", a), brief("candidate", b)],
                )
            )
        for name in BUILDS:
            demo.append(
                dict(
                    key=name,
                    location=name + ".zip",
                    field="Validator build",
                    values=["Original", "Patched"],
                    runs=[brief("baseline", name), brief("candidate", name)],
                )
            )
    payload = json.dumps(
        {"catalogue": V["pairs"](), "examples": demo},
        separators=(",", ":"),
        ensure_ascii=True,
    ).replace("<", "\\u003c")
    template = (ROOT / "reader.template").read_text("utf-8")
    require(template.count("@@DATA@@") == 1, "missing data slot")
    return template.replace("@@DATA@@", payload).encode("utf-8")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    page = render()
    html = ROOT / "Check-coverage.html"
    if args.write:
        html.write_bytes(page)
    require(page == html.read_bytes(), "outdated viewer")
    print(
        "Eight comparisons checked. Four change exactly one field. Four compare builds on the same bytes."
    )
