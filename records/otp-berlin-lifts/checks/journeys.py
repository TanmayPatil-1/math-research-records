"""Check the repeated status timeline against templates, OSM nodes and timetable rows."""

import csv
from datetime import datetime, timedelta
import gzip
import io
import itertools
import json
from pathlib import Path
import sys
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import model  # noqa: E402
from model import IDS, ROOT, EVIDENCE, check  # noqa: E402
import outages  # noqa: E402

FIX = ROOT / "fixture"


def mapdata():
    data = json.loads((FIX / "berlin.json").read_bytes())
    positions = {}
    for _, lat, lon, tags in data["nodes"]:
        lift = tags.get("ref")
        if lift in IDS and tags.get("highway") == "elevator":
            check((lat, lon) not in positions, lift)
            positions[lat, lon] = lift
    check(
        set(positions.values()) == set(IDS) and len(positions) == len(IDS), "lift nodes"
    )
    return positions


def clock(time):
    return datetime.fromisoformat("2026-12-28T" + time.zfill(8) + "+01:00")


def schedule():
    with ZipFile(FIX / "connection.gtfs.zip") as z:

        def table(name):
            with io.TextIOWrapper(
                z.open(name + ".txt"), encoding="utf-8-sig", newline=""
            ) as stream:
                return list(csv.DictReader(stream))

        trips = table("trips")
        calls = table("stop_times")
        services = {
            r["service_id"]
            for r in table("calendar")
            if r["monday"] == "1" and r["start_date"] <= "20261228" <= r["end_date"]
        }
        for row in table("calendar_dates"):
            if row["date"] == "20261228":
                (services.add if row["exception_type"] == "1" else services.discard)(
                    row["service_id"]
                )
        check(
            all(
                t["service_id"] in services and t["wheelchair_accessible"] == "1"
                for t in trips
            ),
            "trip service",
        )
        check(
            [t["trip_id"] for t in trips] == ["315044776", "314923237"]
            and len(calls) == 4,
            "miniature",
        )
        stops = {s["stop_id"]: s for s in table("stops")}
        check(
            all(stops[c["stop_id"]]["wheelchair_boarding"] in ("", "0") for c in calls),
            "stop boarding",
        )
        check(
            [stops[calls[i]["stop_id"]]["platform_code"] for i in (1, 2)]
            == ["6", "16"],
            "platforms",
        )
        for t, i in zip(trips, (0, 2)):
            a, b = calls[i : i + 2]
            check(
                a["trip_id"] == b["trip_id"] == t["trip_id"]
                and a["pickup_type"] == "0"
                and b["drop_off_type"] == "0",
                "boarding or alighting",
            )
        return calls


def traces(arm, templates, mapids):
    paths = {}
    trace = EVIDENCE / arm / "crossing.tsv"
    with trace.open(encoding="utf-8", newline="") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            seq = paths.setdefault((row["profile"], int(row["rank"])), [])
            check(len(seq) == int(row["step"]), "edge number")
            if seq:
                p = seq[-1]
                check(
                    (p["to"], p["endLatE7"], p["endLonE7"])
                    == (row["from"], row["latE7"], row["lonE7"]),
                    "edges disconnected",
                )
            seq.append(row)
    result = {}
    for p in model.PROFILES:
        for i, d in enumerate(templates[p, 6, 16]):
            rows = paths[p, i]
            positions = []
            for r in rows:
                if r["edge"] == "ElevatorHopEdge":
                    xy = tuple(int(r[k]) for k in ("latE7", "lonE7"))
                    check(mapids[xy] == r["id"], "map reference")
                    positions.append(r["id"])
            refs = [k for k, _ in itertools.groupby(positions)]
            check(
                set(refs) == set(model.names(d.used))
                and sum(r["edge"] == "EscalatorEdge" for r in rows) == d.escalators,
                "features",
            )
            check(
                rows[0]["from"] == "1:de:11000:900003200:3:55"
                and rows[-1]["to"] == "1:de:11000:900003201:3:55",
                "crossing endpoints",
            )
            result[p, i] = refs
    check(set(result) == set(paths), "trace completeness")
    return result


def journey(rows, calls, lifts, crossing, open_path):
    check("errors" not in rows, "GraphQL error")
    plan = rows["data"]["planConnection"]
    if open_path is None:
        check(
            not plan["edges"]
            and [e["code"] for e in plan["routingErrors"]] == ["NO_TRANSIT_CONNECTION"],
            "unexpected journey",
        )
        return None
    check(len(plan["edges"]) == 1 and not plan["routingErrors"], "journey count")
    legs = plan["edges"][0]["node"]["legs"]
    check([leg["mode"] for leg in legs] == ["RAIL", "WALK", "RAIL"], "leg modes")
    for i, leg in enumerate(legs):
        a, b = calls[i : i + 2]
        check(
            leg["from"]["stop"]["gtfsId"] == "1:" + a["stop_id"]
            and leg["to"]["stop"]["gtfsId"] == "1:" + b["stop_id"],
            "stops",
        )
        start = datetime.fromisoformat(leg["start"]["scheduledTime"])
        end = datetime.fromisoformat(leg["end"]["scheduledTime"])
        check((end - start).total_seconds() == leg["duration"], "duration")
        if i == 1:
            check(
                leg["trip"] is None and leg["duration"] == open_path.seconds,
                "template duration",
            )
            check(
                start == clock(a["arrival_time"])
                and end + timedelta(seconds=120) <= clock(b["departure_time"]),
                "change time",
            )
        else:
            check(
                leg["trip"]["gtfsId"] == "1:" + a["trip_id"]
                and leg["serviceDate"] == "2026-12-28",
                "trip id",
            )
            check(
                start == clock(a["departure_time"]) and end == clock(b["arrival_time"]),
                "timetable",
            )
    steps = [s for s in legs[1]["steps"] if s["feature"]]
    kinds = [s["feature"]["__typename"] for s in steps]
    check(
        set(kinds) <= {"EscalatorUse", "ElevatorUse"}
        and kinds.count("EscalatorUse") == open_path.escalators,
        "unexpected stairs or other feature",
    )
    observed = [
        lifts[round(s["lat"] * 10**7), round(s["lon"] * 10**7)]
        for s in steps
        if s["feature"]["__typename"] == "ElevatorUse"
    ]
    check(observed == crossing, "lift sequence", observed, crossing)
    return open_path.seconds


def replay():
    calls = schedule()
    lifts = mapdata()
    changes = {}
    for arm in ("before", "after"):
        path = EVIDENCE / arm
        templates = model.templates(arm)
        refs = traces(arm, templates, lifts)
        build = json.loads((path / "connection-build.json").read_bytes())
        check(
            build
            == dict(
                vertices=1052,
                edges=2883,
                stops=4,
                patterns=2,
                matches=2,
                searches=2 if arm == "before" else 7,
                templates=4 if arm == "before" else 7,
            ),
            "build",
        )
        responses = json.loads(gzip.decompress((path / "outages.json.gz").read_bytes()))
        check(len(responses) == 2 * len(outages.STATES), "number of replies")
        for n, row in enumerate(responses):
            index = n // 2
            chair = n % 2 == 0
            p = "wheelchair" if chair else "walk"
            closed = ["F.PA" + i for i in outages.STATES[index]]
            check(
                row["index"] == index
                and row["unavailable"] == closed
                and row["variables"] == outages.variables(chair),
                "timeline",
                n,
            )
            mask = sum(1 << IDS.index(id_) for id_ in closed)
            options = templates[p, 6, 16]
            r = model.opened(options, mask)
            crossing = refs[p, options.index(r)] if r else []
            val = journey(row["response"], calls, lifts, crossing, r)
            key = arm, p, "".join(v[-1] for v in closed)
            check(changes.setdefault(key, val) == val, "restored result differs")
    for p, expected in [
        ("wheelchair", (235, 455, 498, None)),
        ("walk", (218, 293, 326, 360)),
    ]:
        a, b, c, d = expected
        for arm, v in [("before", (a, b, None, None)), ("after", (a, b, c, d))]:
            check(
                tuple(changes[arm, p, k] for k in ("", "4", "45", "456")) == v, (arm, p)
            )
    print(
        "44 replies matched the ordered transfers, GTFS, lift coordinates and closure sequence."
    )


if __name__ == "__main__":
    replay()
