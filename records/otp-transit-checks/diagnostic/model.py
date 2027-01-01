"""Small, independent checks of this station's paths and two street projections."""

import csv
from dataclasses import dataclass
from functools import cache
import io
import json
import math
from zipfile import ZipFile

from live import check

PLATFORM = "de:12064:900320007:1:50"
DESTINATION = "de:12064:900320006:1:50"
GATE = "000300817002"


def decode(geometry):
    """Decode the API's five-place integer polyline, ordered from origin to platform."""
    chars = iter(geometry["points"])
    last = [0, 0]
    output = []
    for _ in range(geometry["length"]):
        for axis in (0, 1):
            value = shift = 0
            while True:
                group = ord(next(chars)) - 63
                value |= (group & 31) << shift
                shift += 5
                if group < 32:
                    break
            last[axis] += ~(value >> 1) if value & 1 else value >> 1
        output.append(tuple(last))
    check(next(chars, None) is None, "Extra geometry coordinates.")
    return tuple(output)


def first(reply):
    """Check the first itinerary's two legs, or the specific origin-side access error."""
    if reply["routingErrors"]:
        check(
            reply["routingErrors"] == [{"code": "NO_STOPS_IN_RANGE", "inputField": "FROM"}]
            and not reply["edges"],
            "Expected only an empty access search on the origin side.",
        )
        return None
    legs = reply["edges"][0]["node"]["legs"]
    check([leg["mode"] for leg in legs] == ["WALK", "RAIL"], "Unexpected route shape.")
    check(
        legs[1]["from"]["stop"]["gtfsId"] == "1:" + PLATFORM
        and legs[1]["to"]["stop"]["gtfsId"] == "1:" + DESTINATION,
        "Unrecognized station pair.",
    )
    return legs[0]


def trip(reply):
    if not reply["edges"]:
        return ""
    return reply["edges"][0]["node"]["legs"][1]["trip"]["gtfsId"]


def entrance(leg):
    """Return the actual station entrance instruction and preceding stair feature count."""
    features = [s["feature"] or {} for s in leg["steps"]]
    (position,) = [i for i, f in enumerate(features) if f.get("__typename") == "Entrance"]
    gate = features[position]["entranceId"].removeprefix("1:")
    stairs = sum(f.get("__typename") == "StairsUse" for f in features[:position])
    return gate, position, stairs


@dataclass(frozen=True)
class Path:
    ids: tuple
    vertices: tuple
    metres: int
    seconds: int
    before_final: int
    cost: int


class Station:
    """Only for the supplied 64 directed S5 pathways, with every traversal time supplied."""

    def __init__(self, folder):
        def table(name):
            with archive.open(name + ".txt") as raw:
                with io.TextIOWrapper(raw, "utf-8-sig", newline="") as stream:
                    return list(csv.DictReader(stream, strict=True))

        with ZipFile(folder / "s5.zip") as archive:
            stops = table("stops")
            links = table("pathways")
        self.positions = {
            row["stop_id"]: tuple(
                math.floor(float(row[key]) * 100_000) for key in ("stop_lat", "stop_lon")
            )
            for row in stops if row["stop_lat"] and row["stop_lon"]
        }
        self.outgoing = {}
        check(len(links) == 64, "Expected the S5 station projection.")
        for row in links:
            mode = row["pathway_mode"]
            seconds = int(row["traversal_time"])
            metres = float(row["length"])
            check(
                row["is_bidirectional"] == "0" and not row["stair_count"]
                and not row["max_slope"] and mode in ("1", "2")
                and seconds > 0 and metres > 0 and metres.is_integer(),
                "The fixed station model does not apply to these pathways.",
            )
            # In the unmodified code a blank stair count leaves only the
            # inaccessibility multiplier on a GTFS stair. Both modes use reluctance 2.
            cost = 2 * seconds * (25 if mode == "2" else 1)
            self.outgoing.setdefault(row["from_stop_id"], []).append(
                (row["to_stop_id"], row["pathway_id"], int(metres), seconds, cost)
            )

    @cache
    def paths(self, gate):
        """Enumerate every simple directed path. All link times and costs are positive."""
        def visit(vertices, ids, length, elapsed, cost):
            for dest, pid, metres, seconds, weight in self.outgoing.get(vertices[-1], ()):
                if dest in vertices:
                    continue
                v = (*vertices, dest)
                p = (*ids, pid)
                if dest == PLATFORM:
                    yield Path(p, v, length + metres, elapsed + seconds, elapsed, cost + weight)
                else:
                    yield from visit(v, p, length + metres, elapsed + seconds, cost + weight)

        return tuple(sorted(visit((gate,), (), 0, 0, 0), key=lambda p: p.cost))

    def identify(self, leg):
        """Use both the GTFS length and a unique geometry suffix. Never guess from length alone."""
        gate, index, _ = entrance(leg)
        length = sum(step["distance"] for step in leg["steps"][index:])
        coords = decode(leg["legGeometry"])
        matches = [
            p for p in self.paths(gate)
            if p.metres == length
            and tuple(self.positions[stop] for stop in p.vertices) == coords[-len(p.vertices):]
        ]
        check(len(matches) == 1, f"Ambiguous direction or length at {gate}.")
        return matches[0]

    def predict(self, wide_leg, limit, observed):
        """Hold the widened search's street approach fixed. Check the station suffix."""
        route = self.identify(wide_leg)
        gate = route.vertices[0]
        prefix = int(wide_leg["duration"]) - route.seconds
        paths = self.paths(gate)
        check(paths[0] == route and prefix >= 0, "Unexpected six-hour reference path.")
        minimum = prefix + min(p.before_final for p in paths)
        feasible = [p for p in paths if prefix + p.before_final <= limit]
        check(bool(feasible) == bool(observed), "Access outcome differs from the fixed entrance model.")
        if observed:
            winner = feasible[0]
            check(
                len(feasible) == 1 or winner.cost < feasible[1].cost,
                "Unexpected tie in the station comparison.",
            )
            check(
                self.identify(observed) == winner
                and observed["duration"] == prefix + winner.seconds
                and observed["generalizedCost"] - wide_leg["generalizedCost"] == winner.cost - route.cost,
                "Station route, time or cost does not match the access budget.",
            )
            # Check that the compact polyline to the entrance really did match.
            a = decode(wide_leg["legGeometry"])
            b = decode(observed["legGeometry"])
            check(a[:-len(route.ids)] == b[:-len(winner.ids)], "Street geometry changed.")
        return minimum, prefix


def project(point, a, b):
    """Closest point on a short line in the local equirectangular projection."""
    scale = math.cos(math.radians(point[0]))
    dy = b[0] - a[0]
    dx = (b[1] - a[1]) * scale
    fraction = ((point[0] - a[0]) * dy + (point[1] - a[1]) * scale * dx) / (dy*dy + dx*dx)
    check(0 < fraction < 1, "Expected a split inside the OSM stair.")
    return a[0] + fraction * dy, a[1] + fraction * (b[1] - a[1])


def distance(a, b):
    p, x = map(math.radians, a)
    q, y = map(math.radians, b)
    east = math.cos(q) * math.sin(y - x)
    north = math.cos(p) * math.sin(q) - math.sin(p) * math.cos(q) * math.cos(y - x)
    radial = math.sin(p) * math.sin(q) + math.cos(p) * math.cos(q) * math.cos(y - x)
    return 6_371_010 * math.atan2(math.hypot(east, north), radial)


def street_controls(folder, variables, runs):
    """Independent numeric check for direct splits on the one straight westward stair."""
    roads = json.loads((folder / "roads.json").read_bytes())
    nodes = {node[0]: tuple(map(float, node[1:3])) for node in roads["nodes"]}
    (_, ids, tags), = [way for way in roads["ways"] if way[0] == 26333724]
    check(tags["highway"] == "steps", "Expected the west street stair.")
    start, end = [nodes[i] for i in ids]

    def snap(key):
        coord = variables[key]["origin"]["location"]["coordinate"]
        return project((coord["latitude"], coord["longitude"]), start, end)

    for key, required_mm, scenario, factor in (
        ("+0-1", 2011, "default", 5),
        ("+0-1", 2011, "factor", 1),
        ("+0-2", 4023, "wide", 5),
    ):
        mm = int(distance(snap("+0+0"), snap(key)) * 1000)
        check(mm == required_mm, "Unexpected projected length.")
        # Preserve the order of floating-point operations used by StreetEdge.
        speed = 1.0 / factor
        time = ((mm / 1000.0) / speed) * (1000.0 / factor)
        street_ms = math.ceil(1000.0 * time)
        access_s = (street_ms + 999) // 1000 + 30
        access_cost = round(302 + (mm / 1000.0 * 1.2 / speed) * 2 * 25 * 100)
        leg = first(runs[scenario][key])
        check(
            entrance(leg) == (GATE, 1, 1)
            and leg["duration"] == access_s and leg["generalizedCost"] == access_cost
            and leg["steps"][0]["distance"] == round(mm / 1000.0, 2),
            "Street stair time, cost or length differs from the two-point projection.",
        )
        yield dict(
            case="grid-" + key, scenario=scenario, projected_mm=mm, factor=factor,
            street_ms=street_ms, total_s=access_s, cost=access_cost,
        )
