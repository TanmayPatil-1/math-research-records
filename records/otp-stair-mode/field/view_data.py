"""Construct the offline viewer records from the verified station and HTTP evidence."""

from pathlib import Path
import json

from itineraries import clock
from schedules import s5
from stations import parse
from project import check

HERE = Path(__file__).resolve().parent
MARKER = '<script type="application/json" id="records">'


def records():
    def table(name):
        return list(parse((HERE / "evidence" / (name + ".csv")).read_bytes()))

    _, services = s5(HERE / "inputs/s5.zip")
    points = []
    for r in reversed(table("locations")):
        north, east = int(r["offset"][:2]), int(r["offset"][2:])
        values = []
        for variant in ("original", "mode"):
            if r["status"] != "OK":
                continue
            train = r[variant + "_trip"]
            values.append([
                clock(services[train]["departure"]), int(r[variant + "_walk_seconds"]),
                int(r[variant + "_walk_cost"]), train, r[variant + "_entrances"].removeprefix("1:"),
            ])
        points.append([north, east, r["latitude"], r["longitude"], *values])
    points.sort(key=lambda r: (-r[0], r[1]))
    bands = [
        [int(r["starts"]), r["original_departure"], r["mode_departure"], r["original_end"], r["mode_end"]]
        for r in table("intervals")
    ]
    focal = [r for r in table("cases") if r["case"] == "gate-chair"]
    check(len(focal) == 2, "expected both versions")
    for n, row in enumerate(focal):
        check(row["trip"] == points[40][n + 4][3], "grid center")
        check(int(row["walk_seconds"]) == [30, 161][n], "viewer access times")
        check(int(row["walk_cost"]) == [302, 324][n], "viewer access cost")
        check(row["trace_ids"] == ["139053|138988", "265342|265347|138994"][n], "viewer route")
    return {"points": points, "bands": bands}


def verify():
    html = (HERE / "view.html").read_text(encoding="utf-8")
    check(html.count(MARKER) == 1, "viewer records")
    embedded = json.loads(html.split(MARKER)[1].split("</script>")[0])
    check(embedded == records(), "viewer differs from recorded evidence")
