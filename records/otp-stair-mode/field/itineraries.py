"""Reconcile complete local GraphQL replies with the S5 schedule and direct edge probes."""

from collections import Counter
from datetime import datetime
import gzip
import json

from engine import DATE, INPUTS, SCENARIOS, TIME, tests
from project import GATE, PLATFORM, check, seconds
from schedules import s5
from stations import parse


def unpack(file):
    return json.loads(gzip.decompress(file.read_bytes()))


def stamp(t):
    dt = datetime.fromisoformat(t)
    check(dt.date().isoformat() == DATE and dt.utcoffset().total_seconds() == 3600, "service clock")
    return 3600 * dt.hour + 60 * dt.minute + dt.second


def clock(t):
    h, remainder = divmod(int(t), 3600)
    m, s = divmod(remainder, 60)
    return f"{h:02d}:{m:02d}:{s:02d}"


def legs(option):
    return option["node"]["legs"]


def signature(path):
    """The sign trace can change individual instructions. Require every other leg field."""
    return {
        "routingErrors": path["routingErrors"],
        "pageInfo": path["pageInfo"],
        "options": [
            (opt["node"]["generalizedCost"],
             [{k: v for k, v in leg.items() if k != "steps"} for leg in legs(opt)])
            for opt in path["edges"]
        ],
    }


def itinerary(option, rides, earliest):
    stages = legs(option)
    modes = tuple(l["mode"] for l in stages)
    check(modes in (("RAIL",), ("WALK", "RAIL"), ("RAIL", "WALK")), "unexpected itinerary")
    times = [(stamp(l["start"]["scheduledTime"]), stamp(l["end"]["scheduledTime"])) for l in stages]
    check(times[0][0] >= earliest, "left before query")
    for i, (start, end) in enumerate(times):
        check(end - start == stages[i]["duration"], "leg duration")
        if i > 0:
            check(start == times[i - 1][1], "unexpected connection gap")
    train = stages[modes.index("RAIL")]
    trip = train["trip"]["gtfsId"].removeprefix("1:")
    check(train["trip"] == {"gtfsId": "1:" + trip, "wheelchairAccessible": "POSSIBLE"}, "train accessibility")
    service = rides[trip]
    check(train["serviceDate"] == DATE, "service day mismatch")
    for place, key in (("from", "origin"), ("to", "destination")):
        stop = train[place]["stop"]
        check(stop["gtfsId"] == "1:" + service[key], "wrong platform")
        check(stop["wheelchairBoarding"] == "POSSIBLE", "platform accessibility")
    check(times[modes.index("RAIL")] == (service["departure"], service["arrival"]), "time absent in feed")
    walk = stages[modes.index("WALK")] if "WALK" in modes else None
    steps = walk["steps"] if walk else []
    entrances = [s["feature"] for s in steps if (s["feature"] or {}).get("__typename") == "Entrance"]
    stair_features = sum((s["feature"] or {}).get("__typename") == "StairsUse" for s in steps)
    return {
        "trip": trip, "from": service["origin"], "to": service["destination"],
        "pickup_row": service["from_record"], "dropoff_row": service["to_record"],
        "train_departure": clock(service["departure"]), "train_arrival": clock(service["arrival"]),
        "start": clock(times[0][0]), "end": clock(times[-1][1]),
        "walk_seconds": int(walk["duration"]) if walk else 0,
        "walk_cost": walk["generalizedCost"] if walk else 0,
        "walk_meters": walk["distance"] if walk else 0,
        "entrances": "|".join(x["entranceId"] for x in entrances),
        "entrance_access": "|".join(str(x.get("wheelchairAccessible")) for x in entrances),
        "StairsUse_features": stair_features,
        "trace_ids": "|".join(s["streetName"][6:] for s in steps if (s["streetName"] or "").startswith("trace-")),
    }


def validate_case(key, response, variables, rides, trace=False):
    errors = response["routingErrors"]
    opts = response["edges"]
    if key.startswith("gate-id-"):
        check(not opts and errors == [{"code": "LOCATION_NOT_FOUND"}], "unexpected gate ID result")
        return None
    if not opts:
        check(key.startswith("grid-") and errors == [{"code": "NO_STOPS_IN_RANGE"}], "missing route")
        return None
    check(not errors and response["pageInfo"]["searchWindowUsed"] == "PT40M", "request options")
    earliest = stamp(variables["departure"])
    values = [itinerary(opt, rides, earliest) for opt in opts]
    first = values[0]
    if not trace:
        check(not any(v["trace_ids"] for v in values), "trace in ordinary feed")
    gate_cases = key.startswith(("gate-", "reverse-", "time-", "day-"))
    if gate_cases:
        east = first["from"] == PLATFORM
        candidates = [
            (r["departure"], trip) for trip, r in rides.items()
            if r["origin"] == first["from"] and r["departure"] >= earliest + (first["walk_seconds"] if east else 0)
        ]
        check(min(candidates)[1] == first["trip"], "first train differs from independent boarding calculation")
        check(first["entrances"] == "1:" + GATE and first["entrance_access"] == "POSSIBLE", "entrance")
        check(first["StairsUse_features"] == 0, "unexpected stair feature at exact gate")
    return first


def analyze(replies, station_csv):
    schedule, rides = s5(INPUTS / "s5.zip")
    all_calls = dict(tests(True))
    primary = dict(tests(False))
    check(set(replies) == {*SCENARIOS, "original-trace", "mode-trace"}, "HTTP run inventory")
    for k, data in replies.items():
        check(data.keys() == (primary if k.endswith("-trace") else all_calls).keys(), f"case inventory for {k}")
    check(replies["original"] == replies["positive"], "pre-8027 predicate affects the zero-count case")
    full = {k: {} for k in ("original", "mode")}
    sample, day, grid, time = [], [], [], []
    moves = {}
    for k in full:
        probe = {(r["origin"], r["destination"], r["policy"]): r for r in parse(station_csv[k])}
        for key, variables in all_calls.items():
            response = replies[k][key]
            first = validate_case(key, response, variables, rides)
            full[k][key] = first
            if key in primary:
                traced = replies[k + "-trace"][key]
                check(signature(response) == signature(traced), "trace altered a leg")
                marks = validate_case(key, traced, variables, rides, trace=True)
                if first is None:
                    continue
                sample.append({"scenario": k, "case": key, **first, "trace_ids": marks["trace_ids"]})
                if key.startswith(("gate-", "reverse-")):
                    pair = (GATE, PLATFORM) if key.startswith("gate-") else (PLATFORM, GATE)
                    policy = "native" if variables["chair"] else "walk"
                    station = probe[*pair, policy]
                    check(station["ids"] == marks["trace_ids"], "trace route disagrees with station search")
                    check(int(station["ms"]) == 1000 * first["walk_seconds"], "station time")
                    check(first["walk_cost"] == float(station["weight"]) + 2, "connector cost")
                    moves[k, first["from"], variables["chair"]] = first
            if key.startswith(("day-", "time-")):
                expected = moves[k, first["from"], True]
                for name in ("walk_seconds", "walk_cost", "walk_meters", "entrances", "StairsUse_features"):
                    check(first[name] == expected[name], f"{key} unexpected {name}")

    grid_changes = Counter()
    bands = []
    for key, inputs in all_calls.items():
        a, b = full["original"][key], full["mode"][key]
        if key in primary:
            if key not in ("gate-chair", "reverse-chair"):
                check(replies["original"][key] == replies["mode"][key], f"control changed {key}")
            continue
        check(bool(a) == bool(b), "eligibility differs")
        if key.startswith("grid-"):
            loc = inputs["origin"]["location"]["coordinate"]
            row = {
                "offset": key[5:], **loc, "status": "OK" if a else "NO_STOPS_IN_RANGE",
                "different_first_train": int(bool(a and a["trip"] != b["trip"])),
            }
            for stage, data in (("original", a), ("mode", b)):
                for field in ("trip", "walk_seconds", "walk_cost", "StairsUse_features", "entrances"):
                    row[stage + "_" + field] = data[field] if data else ""
            grid.append(row)
            grid_changes["with_response"] += bool(a)
            grid_changes["first_train"] += row["different_first_train"]
            grid_changes["first_approach_time"] += bool(a and a["walk_seconds"] != b["walk_seconds"])
            grid_changes["first_approach_cost"] += bool(a and a["walk_cost"] != b["walk_cost"])
            continue
        now = inputs["departure"][11:19]
        diff = seconds(b["end"]) - seconds(a["end"])
        row = {
            "clock": now, "original_train": a["trip"], "mode_train": b["trip"],
            "original_departure": a["train_departure"], "mode_departure": b["train_departure"],
            "original_end": a["end"], "mode_end": b["end"], "delta_seconds": diff,
        }
        if key.startswith("day-"):
            check(key == "day-" + a["trip"], "target service check")
            outward = a["from"] == PLATFORM
            check((outward and diff == 1200) or (not outward and diff == 131), "daytime result")
            day.append({"direction": "access" if outward else "egress", **row})
        elif key.startswith("time-"):
            check(diff in (0, 1200), "unexpected trip difference")
            time.append(row)
            if not bands or any(bands[-1][k] != v for k, v in row.items() if k != "clock"):
                bands.append({"first": now, "last": now, "starts": 0, **{k:v for k,v in row.items() if k != "clock"}})
            bands[-1]["last"] = now
            bands[-1]["starts"] += 1

    changed = [r["clock"] for r in time if r["delta_seconds"]]
    check(len(time) == 1200 and len(changed) == 131 and
          changed[0] == "10:00:14" and changed[-1] == "10:02:24", "second-by-second change interval")
    check(len(grid) == 81 and grid_changes["first_train"] == 1, "point sensitivity")
    check(len(day) == 96, "daytime calls")
    summary = {
        "probes_per_unlabelled_run": len(all_calls),
        "probes_per_labelled_run": len(primary),
        "total_http_requests": 3 * len(all_calls) + 2 * len(primary),
        "sweep": {"seconds": len(time), "different_train": len(changed), "first": changed[0], "last": changed[-1]},
        "grid": {"points": len(grid), **grid_changes},
        "one_minute_before_daytime_departures": dict(Counter(r["direction"] for r in day)),
        "schedule": schedule,
    }
    return summary, {
        "cases.csv": sample, "intervals.csv": bands, "locations.csv": grid,
        "daytime.csv": sorted(day, key=lambda x: x["clock"]),
    }
