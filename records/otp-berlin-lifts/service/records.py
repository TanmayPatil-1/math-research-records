"""Normalize every returned itinerary and check it against the projected GTFS calls."""

import csv
import json
from datetime import datetime
from itertools import product
from typing import NamedTuple

from engine import AFTER, BEFORE, POLICIES
from lifts import lifts
from project import require, seconds
from query import STATES, requests
from schedule import Schedule

COLUMNS = tuple(f"{p}_{v}" for p, v in product(POLICIES, (BEFORE, AFTER)))
TABLES = ("scope.json", "matrix.csv", "responses.csv", "legs.csv")


class Leg(NamedTuple):
    mode: str
    depart: str
    arrive: str
    duration: str
    origin: str
    destination: str
    route: str
    trip: str
    wheelchair_accessible: str
    features: str


class Response(NamedTuple):
    window: str
    error: str
    journeys: tuple


def clock(obj):
    v = datetime.fromisoformat(obj["scheduledTime"])
    require(v.strftime("%Y%m%d %z") == "20261228 +0100", "unexpected date or offset")
    return v.strftime("%H:%M:%S")


def leg(raw, gtfs, refs):
    start = clock(raw["start"])
    end = clock(raw["end"])
    duration = seconds(end) - seconds(start)
    require(duration == raw["duration"], "leg duration")
    a, b = (raw[k]["stop"]["gtfsId"].removeprefix("1:") for k in ("from", "to"))
    trip = route = access = ""
    if raw["trip"]:
        trip = raw["trip"]["gtfsId"].removeprefix("1:")
        require(raw["serviceDate"] == "2026-12-28", "service date")
        gtfs.check_leg(trip, a, b, seconds(start), seconds(end))
        route = gtfs.route(trip)["route_short_name"]
        access = gtfs.trips[trip]["wheelchair_accessible"]
    else:
        require(raw["mode"] == "WALK", "unexpected non-transit leg")
    features = []
    for step in raw["steps"]:
        if not step["feature"]:
            continue
        kind = step["feature"]["__typename"]
        if kind == "ElevatorUse":
            kind = refs[step["lat"], step["lon"]]
        features.append(kind)
    return Leg(
        raw["mode"],
        start,
        end,
        str(duration),
        a,
        b,
        route,
        trip,
        access,
        "|".join(features),
    )


def write(path, header, values):
    with path.open("x", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(header)
        writer.writerows(values)


def normalize(work, fixture, out):
    gtfs = Schedule(work / "service.gtfs.zip")
    refs = lifts(fixture / "berlin.osm.pbf")
    out.mkdir()
    summary = gtfs.describe()
    (out / "scope.json").write_text(
        json.dumps(summary, sort_keys=True, indent=2) + "\n", encoding="utf-8"
    )
    journeys = {}
    responses = {}
    matrix = []
    for state, _ in STATES:
        for key, _, _ in requests():
            row = [state, key]
            for col in COLUMNS:
                tag = col.replace("_", "-")
                path = work / (tag + "-http") / (state + "." + key + ".json")
                data = json.loads(path.read_bytes())["data"]["planConnection"]
                ids = []
                for edge in data["edges"]:
                    legs = tuple(leg(r, gtfs, refs) for r in edge["node"]["legs"])
                    ids.append(journeys.setdefault(legs, f"J{len(journeys) + 1:03}"))
                window = data["pageInfo"]["searchWindowUsed"] or ""
                error = "|".join(e["code"] for e in data["routingErrors"])
                response = Response(window, error, tuple(ids))
                row.append(responses.setdefault(response, f"R{len(responses) + 1:03}"))
            matrix.append(row)
    write(out / "matrix.csv", ("state", "request", *COLUMNS), matrix)
    write(
        out / "responses.csv",
        ("response", "window_used", "error", "journeys"),
        ((i, r.window, r.error, " ".join(r.journeys)) for r, i in responses.items()),
    )
    write(
        out / "legs.csv",
        ("journey", "leg", *Leg._fields),
        (
            (identifier, i, *item)
            for journey, identifier in journeys.items()
            for i, item in enumerate(journey, 1)
        ),
    )
    return out
