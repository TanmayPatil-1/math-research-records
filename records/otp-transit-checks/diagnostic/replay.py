#!/usr/bin/env python3
"""Verify the Neuenhagen street access experiment offline or repeat it using stock OTP."""

import argparse
import copy
import csv
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from live import ANCHORS, LIMITS, Runner, check, compact, queries  # noqa: E402
from model import Station, entrance, first, street_controls, trip  # noqa: E402

EVIDENCE = HERE / "evidence"
GRIDS = {"default", "window", "walk", "wide", "ninety", "factor"}


def load(path):
    with gzip.open(path, "rb") as stream:
        return json.load(stream)


def pin(root, hashes):
    for name, reference in hashes.items():
        check(hashlib.sha256((root / name).read_bytes()).hexdigest() == reference, f"Mismatch in {name}.")


def table(records):
    items = list(records)
    stream = io.StringIO(newline="")
    writer = csv.DictWriter(stream, fieldnames=list(items[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(items)
    return stream.getvalue().encode("utf-8")


def original_fields(reply):
    """Remove only the two requested diagnostics to compare with the archived stock query."""
    original = copy.deepcopy(reply)
    for error in original["routingErrors"]:
        error.pop("inputField")
    for edge in original["edges"]:
        for leg in edge["node"]["legs"]:
            leg.pop("legGeometry")
    return original


def seconds(leg):
    return int(leg["duration"]) if leg else ""


def cost(leg):
    return leg["generalizedCost"] if leg else ""


def paths(station, leg):
    return "|".join(station.identify(leg).ids) if leg else ""


def grid_rows(stairs, station, variables, runs):
    reference = load(stairs / "field/evidence/original.json.gz")
    release = load(stairs / "release/evidence/release.json.gz")
    for key, request in variables.items():
        name = "grid-" + key
        xy = request["origin"]["location"]["coordinate"]
        base = runs["default"][key]
        check(original_fields(base) == reference[name], "Stock response changed for " + name)
        check(base["edges"][:1] == runs["window"][key]["edges"][:1], "Search window control.")
        stock = first(base)
        old = first(release[name])
        wide = first(runs["wide"][key])
        ninety = first(runs["ninety"][key])
        factor = first(runs["factor"][key])
        walk = first(runs["walk"][key])
        check(old and wide and walk, "Expected a route in all three reference grids.")
        check(bool(factor) == bool(stock), "Stair setting changed origin reachability.")
        if factor:
            check(
                station.identify(factor) == station.identify(stock)
                and trip(runs["factor"][key]) == trip(base),
                "Stair setting changed the station links or first train.",
            )
        minimum, prefix = station.predict(wide, 2700, stock)
        station.predict(wide, 5400, ninety)
        gate, _, stair_count = entrance(wide)
        if not stock:
            check(
                stair_count and entrance(old)[2] and entrance(walk)[2],
                "Expected a street stair before entry on all recovered approaches.",
            )
        yield dict(
            case=name, latitude=xy["latitude"], longitude=xy["longitude"],
            release_s=seconds(old), release_trip=trip(release[name]), release_stairs=entrance(old)[2],
            origin_error="" if stock else base["routingErrors"][0]["code"],
            default_s=seconds(stock), default_cost=cost(stock), default_trip=trip(base),
            default_links=paths(station, stock),
            window90_s=seconds(first(runs["window"][key])), walk_s=seconds(walk),
            factor1_s=seconds(factor), factor1_cost=cost(factor),
            budget90_s=seconds(ninety), budget6h_s=seconds(wide), budget6h_cost=cost(wide),
            budget6h_trip=trip(runs["wide"][key]), budget6h_links=paths(station, wide),
            budget6h_stairs=stair_count, entrance=gate, approach_s=prefix,
            earliest_final_link_s=minimum,
        )


def boundaries(station, runs):
    for limit in LIMITS:
        for key in ANCHORS:
            reply = runs[f"s{limit}"][key]
            leg = first(reply)
            wide = first(runs["wide"][key])
            minimum, prefix = station.predict(wide, limit, leg)
            route = station.identify(leg) if leg else None
            yield dict(
                case="grid-" + key, limit_s=limit, origin_error="" if leg else "NO_STOPS_IN_RANGE",
                access_s=seconds(leg), access_cost=cost(leg), trip=trip(reply),
                street_stairs=entrance(leg)[2] if leg else "",
                entrance=entrance(wide)[0], approach_s=prefix,
                earliest_final_link_s=minimum, selected_final_link_s=prefix + route.before_final if route else "",
                station_s=route.seconds if route else "", station_cost=route.cost if route else "",
                station_m=route.metres if route else "", station_links=paths(station, leg),
            )


def analyze(stairs, runs):
    variables = queries(stairs)
    folder = stairs / "field/inputs"
    station = Station(folder)
    check(set(runs) == GRIDS | {f"s{k}" for k in LIMITS}, "Missing experiment.")
    found = 0
    for name, records in runs.items():
        check(set(records) == (set(variables) if name in GRIDS else set(ANCHORS)), "Query set.")
        for reply in records.values():
            leg = first(reply)
            if leg:
                station.identify(leg)
                found += 1
            used = reply["pageInfo"]["searchWindowUsed"]
            expected = "PT1H30M" if name == "window" else "PT40M"
            check(used == (expected if leg else None), "Unexpected transit window.")
    check(found == 380 and sum(map(len, runs.values())) == 510, "Unexpected response counts.")

    points = list(grid_rows(stairs, station, variables, runs))
    absent = [r for r in points if r["origin_error"]]
    check(len(absent) == 34, "Origin-side error count.")
    check(sum(bool(r["budget90_s"]) for r in absent) == 12, "90-minute access budget.")
    durations = [r["budget6h_s"] for r in absent]
    check((min(durations), max(durations)) == (3108, 7960), "Recovery range.")
    check(
        [r["case"] for r in points if r["default_s"] != r["factor1_s"]] == ["grid-+0-1"]
        and sum(r["default_cost"] != r["factor1_cost"] for r in points) == 8,
        "Factor-only test.",
    )
    check(
        [r["case"] for r in points if r["default_s"] and r["default_links"] != r["budget6h_links"]]
        == ["grid--2-1"],
        "Unexpected switch on a previously reachable origin.",
    )
    cuts = list(boundaries(station, runs))
    outcome = {(r["case"], r["limit_s"]): r["access_s"] for r in cuts}
    check(
        [outcome["grid-+0-2", s] for s in (4027, 4028)] == ["", 4053]
        and [outcome["grid--2-1", s] for s in (2684, 2685, 2752, 2753)] == ["", 2710, 2710, 2824],
        "One-second controls.",
    )
    return {
        "points.csv": table(points),
        "cutoffs.csv": table(cuts),
        "projections.csv": table(street_controls(folder, variables, runs)),
    }


def verify(stairs):
    hashes = {}
    for line in (HERE / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        check(name not in hashes, "Duplicate manifest entry.")
        hashes[name] = digest
    pin(HERE, hashes)
    pins = json.loads((EVIDENCE / "pins.json").read_bytes())
    pin(stairs, pins["station_kit_sha256"])
    data = load(EVIDENCE / "replies.json.gz")
    for name, raw in analyze(stairs, data).items():
        check(raw == (EVIDENCE / name).read_bytes(), "Derived evidence mismatch in " + name)
    print("Verified 510 replies, 380 first-walk geometry matches and 186 budget checks.", flush=True)
    return pins, data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stairs", required=True, type=Path, help="extracted StairMode directory")
    parser.add_argument("--jdk", type=Path, help="JDK 25 home for a fresh run")
    parser.add_argument("--classpath-file", type=Path, help="stock production classpath from StairMode")
    parser.add_argument("--scratch", type=Path, help="existing directory for temporary files")
    args = parser.parse_args()
    if bool(args.jdk) != bool(args.classpath_file):
        parser.error("use --jdk and --classpath-file together")
    stairs = args.stairs.resolve()
    pins, expected = verify(stairs)
    if args.jdk:
        entries = args.classpath_file.read_text(encoding="utf-8").strip().split(os.pathsep)
        roots = [Path(p).parents[2] for p in entries if p.endswith("/application/target/classes")]
        check(len(roots) == 1, "Expected one Maven application root.")
        pin(roots[0], pins["sources_sha256"])
        with TemporaryDirectory(dir=args.scratch, prefix="station-limit-") as tmp:
            runner = Runner(Path(tmp), stairs, args.jdk, args.classpath_file)
            actual = runner.run()
            analyze(stairs, actual)
            for scenario in sorted(expected):
                for key, reply in expected[scenario].items():
                    check(
                        compact(actual[scenario][key]) == compact(reply),
                        f"Live response differs for {scenario} grid-{key}.",
                    )
        print("All 510 fresh responses matched the recorded GraphQL results.")


if __name__ == "__main__":
    main()
