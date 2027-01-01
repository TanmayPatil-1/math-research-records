"""Cross-check companion Java searches and instructions against the original pathways."""

import csv
from decimal import Decimal
from zipfile import ZipFile

from model import PHASES, Search, Site
from service import check, read

FILES = [f"{phase}_{kind}.csv" for phase in PHASES for kind in ("hops", "routes", "costs", "api")]


def station_only(data):
    """Keep the header and station rows byte-for-byte, including the original CSV quoting."""
    header, *lines = data.splitlines(keepends=True)
    return header + b"".join(line for line in lines if line.startswith(b"stationEdmonton,"))


def check_hops(site, phase, rows, case):
    labels = "before" if phase == "before" else "after"
    pending = {(r["pathway_id"], r["origin"], r["destination"]): r for r in site.inventory()}
    for actual in rows:
        key = (actual["pathway_id"], actual["origin"], actual["destination"])
        check(key in pending, f"unexpected or repeated lift {key}")
        hop = pending.pop(key)
        expected = {
            "case_id": case,
            "input_from": str(hop["origin_index"]),
            "input_to": str(hop["destination_index"]),
            "levels": str(hop[phase + "_levels"]),
            "explicit_seconds": hop["traversal_time"] or "0",
            "observed_ms": str(hop[phase + "_ms"]),
            "vertical_direction": hop[labels + "_direction"],
            "from_name": hop[labels + "_from"],
            "to_name": hop[labels + "_to"],
            "board": str(hop["origin_index"]) if hop[labels + "_from"] else "",
            "alight": str(hop["destination_index"]) if hop[labels + "_to"] else "",
        }
        for column, value in expected.items():
            check(actual[column] == value, f"{phase} lift {key} differs on {column}")
    check(not pending, "missing Java lift")


def check_routes(site, phase, rows, case, pairs=None, *, speed=1.33):
    if pairs is None:
        pairs = {(u, v) for _, u, v, _, _ in site.pairs()}
    if case == "stationLocal":
        pairs.update((r["origin"], r["destination"]) for r in site.inventory())
    masks = ("stepFree", "none")
    pending = {(mask, u, v) for mask in masks for u, v in pairs}
    graphs = {mask: Search(site, phase, mask, speed=speed) for mask in masks}
    for actual in rows:
        key = (actual["filter"], actual["origin"], actual["destination"])
        check(key in pending and actual["case_id"] == case, f"unexpected or repeated query {key}")
        pending.remove(key)
        mask, start, end = key
        graph = graphs[mask]
        best = graph.best(start, end)
        check(actual["routes"] == str(int(best is not None)), f"reachability differs {key}")
        if best is None:
            check(not any(actual[k] for k in ("elapsed_ms", "links", "vertices", "weight", "elevators")), f"unexpected path {key}")
            continue
        links = tuple(x.replace("parent:", "@") for x in actual["links"].split("|"))
        check(links == best.links, f"ordered links differ {key}")
        vertices = actual["vertices"].split("|")
        check(vertices[0] == start and vertices[-1] == end, f"endpoints differ {key}")
        ms = weight = 0
        elevators = []
        for segment in zip(links, vertices[:-1], vertices[1:], strict=True):
            check(segment in graph.edges, f"invalid segment {segment}")
            elapsed, cost = graph.edges[segment]
            ms += elapsed
            weight += cost
            if segment in site.directed and site.directed[segment]["pathway_mode"] == "5":
                labels = "before" if phase == "before" else "after"
                elevators.append(site.lift(*segment)[labels + "_direction"])
        check(ms == int(actual["elapsed_ms"]) == best.elapsed, f"time sum {key}")
        check(weight == best.weight, f"nonminimum cost {key}")
        check(Decimal(actual["weight"]) * 1000 == weight, f"Java weight {key}")
        check("|".join(elevators) == actual["elevators"], f"Java elevator sequence {key}")
    check(not pending, "missing Java query")


def join_costs(routes, costs):
    names = ("case_id", "origin", "destination", "filter")
    for path, cost in zip(routes, costs, strict=True):
        check(all(path[n] == cost[n] for n in names), "weight and route keys differ")
        yield dict(path, weight=cost["weight"], elevators=cost["elevators"])


def check_api(site, phase, archive):
    """Verify GraphQL feature values on each one-hop test and every routed lift."""
    labels = "before" if phase == "before" else "after"
    expected = {}

    def expect(query, segment):
        hop = site.lift(*segment)
        expected[query] = (
            "ElevatorUse", hop[labels + "_direction"],
            str(hop["origin_index"]) if hop[labels + "_from"] else "", hop[labels + "_from"],
            str(hop["destination_index"]) if hop[labels + "_to"] else "", hop[labels + "_to"],
        )

    for (pid, u, v), row in site.directed.items():
        if row["pathway_mode"] == "5":
            expect(("hop", u, v, pid, "", "0"), (pid, u, v))
    for row in read(archive, phase + "_routes.csv"):
        if row["routes"] == "0":
            continue
        vertices = row["vertices"].split("|")
        position = 0
        for key in zip(row["links"].split("|"), vertices[:-1], vertices[1:], strict=True):
            if site.directed[key]["pathway_mode"] == "5":
                query = ("route", row["origin"], row["destination"], "", row["filter"], str(position))
                expect(query, key)
                position += 1
    check(len(expected) == 676, "GraphQL coverage")
    for row in read(archive, phase + "_api.csv"):
        key = tuple(row[k] for k in ("source", "origin", "destination", "pathway_id", "filter", "position"))
        values = tuple(row[k] for k in ("feature", "vertical_direction", "from_level", "from_name", "to_level", "to_name"))
        check(row["case_id"] == "stationEdmonton", "GraphQL case")
        check(expected.pop(key, None) == values, f"GraphQL feature mismatch {key}")
    check(not expected, "missing GraphQL feature")


def verify(site, archive, *, speed=1.33):
    check(sorted(archive.namelist()) == sorted(FILES), "trace file list")
    for phase in PHASES:
        check_hops(site, phase, read(archive, phase + "_hops.csv"), "stationEdmonton")
        rows = join_costs(read(archive, phase + "_routes.csv"), read(archive, phase + "_costs.csv"))
        check_routes(site, phase, rows, "stationEdmonton", speed=speed)
        check_api(site, phase, archive)


def verify_controls(packet, relative, speed):
    """Check the shared synthetic controls in a local copy of the companion packet."""
    pairs = {("G0", "G8"), ("G8", "G0"), ("EN", "P"), ("P", "EX")}

    def selected(phase, kind, case):
        path = packet / "evidence" / relative / f"{phase}_{kind}.csv"
        with path.open(encoding="utf-8", newline="") as f:
            for row in csv.DictReader(f, strict=True):
                if row["case_id"] == case:
                    yield row

    for case in ("sparseLevels", "countedStairs", "shortStairs"):
        with ZipFile(packet / (case + ".zip")) as z:
            site = Site(z)
        for phase in PHASES:
            check_hops(site, phase, selected(phase, "hops", case), case)
            rows = join_costs(selected(phase, "routes", case), selected(phase, "costs", case))
            check_routes(site, phase, rows, case, pairs, speed=speed)
