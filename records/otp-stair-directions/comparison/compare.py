"""Verify GTFS stair directions against two builds and two sign variants of one S5 fixture."""

import argparse
from collections import Counter
import csv
import gzip
import io
import json
from pathlib import Path
import sys
import tempfile
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from live import collect, digest, inputs, require  # noqa: E402

STAIR = {"__typename": "StairsUse", "verticalDirection": "UNKNOWN"}
SIGN = "trace-"
ARMS = ("before", "after")
FEEDS = ("normal", "trace")


def load(file):
    return json.loads(gzip.decompress(file.read_bytes()))


def polyline(geom):
    """Read the API's encoded deltas as pairs of integer coordinates."""
    values = []
    bits = shift = 0
    for c in geom["points"]:
        n = ord(c) - 63
        bits |= (n & 31) << shift
        if n >= 32:
            shift += 5
            continue
        delta = (bits >> 1) ^ -(bits & 1)
        values.append(delta + (values[-2] if len(values) >= 2 else 0))
        bits = shift = 0
    require(shift == 0 and len(values) == geom["length"] * 2, "incomplete geometry")
    return list(zip(values[::2], values[1::2], strict=True))


def drop(obj, field):
    """Compare every requested API field other than the one named here."""
    if isinstance(obj, list):
        return [drop(item, field) for item in obj]
    if not isinstance(obj, dict):
        return obj
    return {k: drop(v, field) for k, v in obj.items() if k != field}


def baseline(root, normal, trace):
    data = root / "field"
    fine = load(data / "sensitivity/replies.json.gz")
    for name, group in (("mode", normal), ("mode-trace", trace)):
        reference = load(data / ("evidence/" + name + ".json.gz"))
        reference.update({"fine-" + k: v for k, v in fine[name].items()})
        require(len(reference) == (1830 if name == "mode" else 453), name)
        require(
            all(drop(group[k], "legGeometry") == v for k, v in reference.items()),
            name + " changed",
        )


def split(leg, enter):
    """The entrance may carry station metres in the older instruction stream."""
    steps = leg["steps"]
    (idx,) = [
        i
        for i, s in enumerate(steps)
        if (s["feature"] or {}).get("__typename") == "Entrance"
    ]
    require(
        steps[idx]["relativeDirection"]
        == ("ENTER_STATION" if enter else "EXIT_STATION"),
        "station boundary",
    )
    outside, inside = steps[:idx], steps[idx + 1 :]
    if not enter:
        inside, outside = outside, inside
    return outside, steps[idx], inside


def table(feed, name):
    with (
        feed.open(name + ".txt") as raw,
        io.TextIOWrapper(raw, encoding="utf-8-sig", newline="") as f,
    ):
        return list(csv.DictReader(f, strict=True))


class Model:
    def __init__(self, root):
        with ZipFile(root / "field/inputs/s5.zip") as feed:
            self.positions = {
                r["stop_id"]: (float(r["stop_lat"]), float(r["stop_lon"]))
                for r in table(feed, "stops")
            }
            self.links = {r["pathway_id"]: r for r in table(feed, "pathways")}
        self.stairs = {k for k, r in self.links.items() if r["pathway_mode"] == "2"}
        require(len(self.links) == 64 and len(self.stairs) == 6, "station pathways")
        for row in self.links.values():
            require(
                row["pathway_mode"] in ("1", "2")
                and row["is_bidirectional"] == "0"
                and not row["stair_count"]
                and not row["signposted_as"],
                "unexpected feed row",
            )

    def route(self, leg, enter, gate, signed):
        ids = []
        for step in signed:
            code = step["streetName"].removeprefix(SIGN)
            require(
                step["streetName"] == SIGN + code
                and step["relativeDirection"] == "FOLLOW_SIGNS",
                "sign lost",
            )
            row = self.links[code]
            require(step["distance"] == float(row["length"]), "trace length " + code)
            require(
                (step["lat"], step["lon"]) == self.positions[row["from_stop_id"]],
                "trace coordinates " + code,
            )
            ids.append(code)
        endpoint = leg["to" if enter else "from"]["stop"]["gtfsId"].removeprefix("1:")
        chain = [gate if enter else endpoint]
        for code in ids:
            link = self.links[code]
            require(link["from_stop_id"] == chain[-1], "trace discontinuity")
            chain.append(link["to_stop_id"])
        require(
            chain[-1] == (endpoint if enter else gate), "wrong platform or entrance"
        )
        projected = [
            tuple(int(x * 100_000) for x in self.positions[stop]) for stop in chain
        ]
        points = polyline(leg["legGeometry"])
        match = points[-len(chain) :] if enter else points[: len(chain)]
        require(projected == match, (ids, projected, match))
        return ids

    def walk(self, legs, enter):
        parts = {key: split(leg, enter) for key, leg in legs.items()}
        ref = legs["before", "normal"]
        outside, gate, _ = parts["before", "normal"]
        gate_id = gate["feature"]["entranceId"].removeprefix("1:")
        signed = parts["before", "trace"][2]
        ids = self.route(ref, enter, gate_id, signed)
        stair_ids = [i for i in ids if i in self.stairs]
        length = 0
        expected = []
        for i in ids:
            link = self.links[i]
            metres = float(link["length"])
            if i in self.stairs:
                expected.append((length, self.positions[link["from_stop_id"]], metres))
            length += metres
        for (arm, feed), (street, entry, steps) in parts.items():
            require(street == outside, "street steps changed")
            require(
                drop(entry, "distance") == drop(gate, "distance"),
                "entrance instruction changed",
            )
            require(
                entry["distance"] + sum(s["distance"] for s in steps) == length,
                "station length",
            )
            seen = []
            offset = entry["distance"] if enter else 0
            for s in steps:
                if s["feature"] is not None:
                    require(s["feature"] == STAIR, "unexpected feature or direction")
                    seen.append((offset, (s["lat"], s["lon"]), s["distance"]))
                offset += s["distance"]
            require(
                seen == (expected if arm == "after" else []),
                (arm, feed, seen, expected),
            )
            if feed == "trace":
                require(
                    drop(steps, "feature") == drop(signed, "feature"), "sign changed"
                )
                require(
                    [i for i, s in zip(ids, steps, strict=True) if s["feature"]]
                    == (stair_ids if arm == "after" else []),
                    "wrong sign marked",
                )
            if not stair_ids:
                require(
                    legs[arm, feed] == legs["before", feed], "walkway-only case changed"
                )
        return (
            gate_id,
            ids,
            stair_ids,
            sum((s["feature"] or {}).get("__typename") == "StairsUse" for s in outside),
        )


def study(root, params, query, observations):
    model = Model(root)
    before = observations["before"]
    baseline(root, before["normal"], before["trace"])
    import itineraries
    import schedules

    _, rides = schedules.s5(root / "field/inputs/s5.zip")
    for arm in ARMS:
        for feed in FEEDS:
            require(
                observations[arm][feed].keys() == params.keys(),
                arm + " " + feed + " request keys",
            )
    totals = Counter()
    markers = Counter()
    controls = Counter()
    csv_data = io.StringIO(newline="")
    writer = csv.writer(csv_data, lineterminator="\n")
    writer.writerow(
        (
            "case",
            "wheelchair",
            "direction",
            "entrance",
            "first_trip",
            "walk_seconds",
            "walk_cost",
            "station_links",
            "station_stairs",
            "street_flags",
            "itineraries",
        )
    )
    for key, variables in sorted(params.items()):
        try:
            responses = {(a, f): observations[a][f][key] for a in ARMS for f in FEEDS}
            ref = responses["before", "normal"]
            fields = drop(ref, "steps")
            require(
                all(drop(v, "steps") == fields for v in responses.values()),
                "non-step fields differ",
            )
            totals["requests"] += 1
            if not ref["edges"]:
                require(all(v == ref for v in responses.values()), "error changed")
                totals["no_journey"] += 1
                controls[ref["routingErrors"][0]["code"]] += 1
                continue
            require(not ref["routingErrors"], "journey with errors")
            totals["returned_journey"] += 1
            flags = []
            for i, edge in enumerate(ref["edges"]):
                totals["itineraries"] += 1
                legs = edge["node"]["legs"]
                itinerary = itineraries.itinerary(
                    edge, rides, itineraries.stamp(variables["departure"])
                )
                records = None
                for j, leg in enumerate(legs):
                    copies = {
                        k: v["edges"][i]["node"]["legs"][j]
                        for k, v in responses.items()
                    }
                    if leg["mode"] != "WALK":
                        require(all(v == leg for v in copies.values()), "train changed")
                        continue
                    require(records is None, "multiple walk legs")
                    totals["walk_legs"] += 1
                    records = model.walk(copies, j == 0)
                    gate, ids, stair_ids, outside = records
                    if not stair_ids:
                        totals["walkway_only_legs"] += 1
                        continue
                    totals["station_stair_legs"] += 1
                    markers.update(stair_ids)
                    totals["new_station_features"] += len(stair_ids)
                    if i == 0:
                        writer.writerow(
                            (
                                key,
                                int(variables["chair"]),
                                "enter" if j == 0 else "exit",
                                gate,
                                itinerary["trip"],
                                itinerary["walk_seconds"],
                                itinerary["walk_cost"],
                                "|".join(ids),
                                "|".join(stair_ids),
                                outside,
                                len(ref["edges"]),
                            )
                        )
                        totals["first_journey_with_station_stairs"] += 1
                        totals["first_journey_station_markers"] += len(stair_ids)
                        if outside:
                            totals["first_journey_both_street_and_station_stairs"] += 1
                        if variables["chair"]:
                            totals["first_journey_wheelchair_with_station_stairs"] += 1
                flags.append(bool(records and records[2]))
            for feed in FEEDS:
                changed = responses["before", feed] != responses["after", feed]
                require(
                    changed == any(flags),
                    feed + " response change differs from staircase use",
                )
                totals[feed + "_changed_requests"] += int(changed)
        except Exception as exc:
            raise ValueError(f"{key} {exc}") from exc
    require(set(markers) == model.stairs, "not all staircase rows exercised")
    require(
        totals["requests"] == 2109
        and totals["returned_journey"] == 2039
        and totals["no_journey"] == 70
        and totals["itineraries"] == 4078
        and totals["walk_legs"] == 4074
        and totals["station_stair_legs"] == 372
        and totals["walkway_only_legs"] == 3702
        and totals["normal_changed_requests"] == totals["trace_changed_requests"] == 186
        and totals["first_journey_with_station_stairs"] == 186
        and totals["new_station_features"] == 396,
        "unexpected totals",
    )
    report = {
        "per_build_per_sign_variant": dict(totals),
        "errors": dict(controls),
        "new_features_by_pathway": dict(markers),
        "query_sha256": digest(query),
        "variables_sha256": digest(params),
        "response_sha256": {
            a: {f: digest(observations[a][f]) for f in FEEDS} for a in ARMS
        },
    }
    return {
        "summary.json": (json.dumps(report, indent=2, sort_keys=True) + "\n").encode(),
        "changes.csv": csv_data.getvalue().encode(),
    }


def compare(root):
    return {
        arm: {feed: load(root / (arm + "-" + feed + ".json.gz")) for feed in FEEDS}
        for arm in ARMS
    }


def show(saved, key):
    """Print first-journey instructions plus the sign control for one case."""
    print("Case", key)
    for arm in ARMS:
        result = saved[arm]["normal"][key]
        if not result["edges"]:
            print(arm, result["routingErrors"])
            continue
        print(arm, "first journey")
        for leg in result["edges"][0]["node"]["legs"]:
            if leg["mode"] == "RAIL":
                print("  train", leg["trip"]["gtfsId"], leg["start"]["scheduledTime"])
                continue
            print("  walk", leg["duration"], "s, cost", leg["generalizedCost"])
            for step in leg["steps"]:
                feature = step["feature"] or {}
                print(
                    "   ",
                    step["relativeDirection"],
                    step["streetName"],
                    step["distance"],
                    "m",
                    feature.get("__typename", ""),
                    feature.get("verticalDirection", ""),
                )
        signed = saved[arm]["trace"][key]["edges"][0]["node"]["legs"]
        print(
            "  sign control",
            " -> ".join(
                s["streetName"].removeprefix(SIGN)
                for leg in signed
                for s in leg["steps"]
                if s["streetName"].startswith(SIGN)
            )
            or "none",
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--stairs", type=Path, required=True, help="extracted StairMode kit"
    )
    parser.add_argument("--jdk", type=Path, help="JDK 25 home for a fresh comparison")
    parser.add_argument(
        "--before-cp-file", type=Path, help="mode.patch production classpath"
    )
    parser.add_argument(
        "--after-cp-file", type=Path, help="mode.patch plus the stair directions change"
    )
    parser.add_argument(
        "--out", type=Path, help="keep new graphs, replies and logs outside both kits"
    )
    parser.add_argument(
        "--case", help="show one first journey, for example gate-walk or grid--2-1"
    )
    args = parser.parse_args()
    live = (args.jdk, args.before_cp_file, args.after_cp_file)
    if any(live) and not all(live):
        parser.error("supply all three Java options or none")
    root = args.stairs.resolve()
    if args.out and (
        not args.jdk
        or args.out.exists()
        or any(args.out.resolve().is_relative_to(d) for d in (root, HERE))
    ):
        parser.error("--out needs Java and a new directory outside the kits")
    engine, params, query = inputs(root)
    if args.case is not None and args.case not in params:
        parser.error("unknown case")
    evidence = HERE / "evidence"
    saved = compare(evidence)
    tables = study(root, params, query, saved)
    for name, data in tables.items():
        require(data == (evidence / name).read_bytes(), name + " differs")
    print("2,109 requests per graph. All non-step fields agree across four graphs.")
    print(
        "Each sign variant gained 396 station stair features across 372 walks. Six GTFS IDs covered."
    )
    if args.case:
        show(saved, args.case)
    if args.jdk:
        with tempfile.TemporaryDirectory() as temp:
            stage = args.out.resolve() if args.out else Path(temp)
            if args.out:
                stage.mkdir()
            for arm, cp in zip(ARMS, live[1:], strict=True):
                fresh = collect(engine, params, query, args.jdk, cp, stage / arm)
                for feed in FEEDS:
                    require(
                        digest(fresh[feed]) == digest(saved[arm][feed]),
                        arm + " " + feed + " fresh responses differ",
                    )
            print("All 8,436 new API replies match their recorded counterparts.")


if __name__ == "__main__":
    main()
