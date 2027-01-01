"""Optional fine grid around the S5 entrance. Separate from the primary station replay."""

import argparse
from collections import Counter
import json
from pathlib import Path
import sys
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import control
import engine
import itineraries
import project
import replay
import schedules
import stations
from project import check

SUPPLEMENT = HERE / "sensitivity"
SCENARIOS = ("original", "mode")
CENTER = "grid-+00+00"
LATITUDE, LONGITUDE = 52.520860, 13.699894


def requests(extended=False):
    """Use the same origins on four graphs, with no change to any other variable."""
    for north in range(-10, 11):
        for east in range(-10, 11):
            source = engine.xy(LATITUDE + north * 0.000001, LONGITUDE + east * 0.0000015)
            yield f"grid-{north:+03d}{east:+03d}", engine.vars_for(source)


def distance(lat, lon):
    return stations.haversine(
        {"stop_lat": LATITUDE, "stop_lon": LONGITUDE},
        {"stop_lat": lat, "stop_lon": lon},
    )


def summarize(data):
    _, rides = schedules.s5(replay.S5)
    points = dict(requests())
    check(points[CENTER] == dict(engine.tests(False))["gate-chair"], "misaligned center")
    expected = {k + suffix for k in SCENARIOS for suffix in ("", "-trace")}
    check(data.keys() == expected, "missing fine-grid runs")
    for key, replies in data.items():
        check(points.keys() == replies.keys(), f"query list differs for {key}")
        anchor = itineraries.unpack(replay.EVIDENCE / (key + ".json.gz"))["gate-chair"]
        check(replies[CENTER] == anchor, f"center differs for {key}")
    counts = Counter()
    entries = []
    for key, query in points.items():
        coord = query["origin"]["location"]["coordinate"]
        lat, lon = coord["latitude"], coord["longitude"]
        probe = {"north": int(key[5:8]), "east": int(key[8:]), "latitude": f"{lat:.7f}",
                 "longitude": f"{lon:.7f}", "distance_m": f"{distance(lat, lon):.4f}"}
        found = {}
        for name in SCENARIOS:
            ordinary, diagnostic = data[name][key], data[name + "-trace"][key]
            check(itineraries.signature(ordinary) == itineraries.signature(diagnostic), "trace changed leg " + key)
            first = itineraries.validate_case(key, ordinary, query, rides)
            marked = itineraries.validate_case(key, diagnostic, query, rides, trace=True)
            check(first and marked, "expected a route " + key)
            check(first["from"] == project.PLATFORM and first["to"] == project.DEST, "unexpected platforms")
            found[name] = first
            for field in ("trip", "train_departure", "walk_seconds", "walk_cost", "entrances", "StairsUse_features"):
                probe[name + "_" + field] = first[field]
            probe[name + "_ids"] = marked["trace_ids"]
        a, b = found["original"], found["mode"]
        check(a["entrances"] == b["entrances"], "gate changed")
        counts["both_routed"] += 1
        counts["gate_" + a["entrances"].removeprefix("1:")] += 1
        dt = b["walk_seconds"] - a["walk_seconds"]
        diff = project.seconds(b["train_departure"]) - project.seconds(a["train_departure"])
        check(diff in (0, 1200), "unusual first-train shift")
        check(dt in (0, 131), "unusual access change")
        if dt:
            counts["access_duration_changed"] += 1
            check(b["walk_cost"] - a["walk_cost"] == 22, "unexpected cost difference")
            check(a["entrances"] == "1:" + project.GATE, "stair approach at a different gate")
            check(probe["original_ids"] == "139053|138988" and probe["mode_ids"] == "265342|265347|138994",
                  "unexpected changed pathways")
        else:
            check(a == b, "other first-itinerary fields differ")
        if diff:
            check(dt == 131, "train changed without longer access")
            counts["different_first_train"] += 1
            counts["starting_trip_" + a["trip"]] += 1
        probe.update(access_delta_s=dt, first_train_delta_s=diff)
        entries.append(probe)
    first_window = [x for x in entries if x["original_trip"] == "314853916" and x["first_train_delta_s"]]
    second_window = [x for x in entries if x["original_trip"] == "314853876" and x["first_train_delta_s"]]
    unchanged = [x for x in entries if not x["first_train_delta_s"]]
    check(len(first_window) == 12 and len(second_window) == 2 and len(unchanged) == 427, "window counts")
    check(all(x["original_StairsUse_features"] == x["mode_StairsUse_features"] == 0 for x in first_window),
          "unexpected OSM stairs at close points")
    check(all(x["original_StairsUse_features"] == x["mode_StairsUse_features"] == 1 for x in second_window),
          "unexpected OSM stairs at southwest points")
    return {
        "tests_per_graph": len(points),
        "total_http_requests": len(points) * len(expected),
        "counts": dict(counts),
        "farthest_early_change_m": max(float(x["distance_m"]) for x in first_window),
        "nearest_no_change_m": min(float(x["distance_m"]) for x in unchanged),
    }, entries


def rerun(args, reference):
    replay.check_sources(args, replay.load(replay.INPUTS / "sources.json"))
    cp = replay.read_classpath(args)
    jdk = args.jdk.resolve()
    root = args.work.resolve()
    root.mkdir()
    versions = ("mode",) if args.candidate else SCENARIOS
    for version in versions:
        label = "candidate" if args.candidate else version
        classpath = control.compile_sources(
            args.source, version, root / (label + "-classes"), jdk, cp, candidate=args.candidate,
        )
        # Only replace the request iterator. The API query, timing and deterministic builds stay intact.
        with patch.object(engine, "tests", requests):
            for trace in (False, True):
                name = version + ("-trace" if trace else "")
                actual = engine.buildserve(root, label, jdk, classpath, trace=trace)
                check(actual == reference[name], "local API differs " + name)
                file = label + ("-trace" if trace else "") + ".json.gz"
                (root / file).write_bytes(engine.compact(actual))
    print(f"Matched {len(versions) * 882:,} fresh fine-grid responses.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", action="store_true", help="also build the test graphs and repeat HTTP requests")
    parser.add_argument("--source", type=Path, help="trusted checkout at the pinned OTP commit")
    parser.add_argument("--jdk", type=Path, help="JDK 25 home")
    parser.add_argument("--work", type=Path, help="new local directory to be created")
    parser.add_argument("--classpath-file", type=Path, help="optional developer test classpath")
    parser.add_argument("--candidate", type=Path, help="trusted two-file implementation compared to mode only")
    args = parser.parse_args()
    if args.native:
        if not (args.source and args.jdk and args.work) or args.work.exists():
            parser.error("--native needs --source, --jdk and a new --work directory")
    elif any(vars(args).values()):
        parser.error("use --native with local build options")
    replay.inventory()
    data = itineraries.unpack(SUPPLEMENT / "replies.json.gz")
    stats, rows = summarize(data)
    check(stats == replay.load(SUPPLEMENT / "summary.json"), "fine-grid totals")
    check(project.encode(rows) == (SUPPLEMENT / "points.csv").read_bytes(), "fine-grid table")
    print("Verified 1,764 additional HTTP results. 14 of 441 points change the first train.", flush=True)
    if args.native:
        rerun(args, data)


if __name__ == "__main__":
    main()
