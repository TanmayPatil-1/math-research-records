"""Offline replay of the saved request/response, provenance and display checks."""

import copy
import csv
import hashlib
import io
import json
import zipfile
from datetime import datetime
from pathlib import Path

from server import cases, request_body

ROOT = Path(__file__).resolve().parents[1]

FIX = ROOT / "fixture"
EVIDENCE = ROOT / "evidence"
FLOOR = {
    "en": ("Elevator", "Elevator to floor "),
    "fi": ("Hissi", "Hissi kerrokseen "),
    "sv": ("Hiss", "Hiss till våning "),
}
BUILDS = ("release", "patched", "signed", "both")


def check(ok, why):
    if not ok:
        raise ValueError(why)


def data(path):
    return json.loads(path.read_bytes())


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def verify_inputs():
    client = data(ROOT / "client-source.json")
    check(client["commit"] == "8544467cff0fdbd55569f872a3db4b7ac1c09541", "client commit")
    check(len(client["files"]) == 17, "client inventory")
    for name, blob in client["files"].items():
        check(git_blob((ROOT / "digitransit-ui" / name).read_bytes()) == blob, name)
    server = data(ROOT / "otp" / "source.json")
    check(server["commit"] == "521cd5d8acaae628878f43bf5946f4942c118548", "server commit")
    check(len(server["files"]) == 2, "server inventory")
    for path, meta in server["files"].items():
        raw = (ROOT / "otp" / Path(path).name).read_bytes()
        check(git_blob(raw) == meta["git_blob"], path)
        check(hashlib.sha256(raw).hexdigest() == meta["sha256"], path)
    prior = data(ROOT / "otp" / "prior" / "source.json")
    check(prior["commit"] == "127720170ecc3486057053b4146a1c3be82bbdc0", "prior source")
    for path, meta in prior["files"].items():
        raw = (ROOT / "otp" / "prior" / Path(path).name).read_bytes()
        check(git_blob(raw) == meta["git_blob"], path)
        check(hashlib.sha256(raw).hexdigest() == meta["sha256"], path)
        check(b"return stairCount != 0;" in raw, "upstream predicate")
    control = (ROOT / "otp" / "stair-control.patch").read_text(encoding="utf-8")
    check(
        [
            line
            for line in control.splitlines()
            if line[:1] in ("+", "-") and line[:3] not in ("+++", "---")
        ]
        == ["-    return steps > 0;", "+    return steps != 0;"],
        "stair control",
    )
    for suffix, feed in [("", "levels"), ("_explicit", "explicit")]:
        report = data(EVIDENCE / ("validator" + suffix + ".json"))
        check(
            report["input_sha256"]
            == hashlib.sha256((FIX / ("elevator-" + feed + ".zip")).read_bytes()).hexdigest(),
            feed,
        )
        check(report["system_errors"] == [] and report["version"] == "9.0.1", feed)
        check(
            [n["code"] for n in report["notices"]]
            == ([] if suffix else ["missing_recommended_field"]),
            feed,
        )


def tables():
    with zipfile.ZipFile(FIX / "orange.zip") as z:

        def read(name):
            text = z.read(name + ".txt").decode("utf-8")
            return list(csv.DictReader(io.StringIO(text, newline="")))

        check({r["route_id"] for r in read("routes")} == {"Orange"}, "route")
        check(len(read("stops")) == 815, "station elements")
        paths = read("pathways")
        check(len(paths) == len({r["pathway_id"] for r in paths}) == 3013, "pathways")
        check(len({(r["from_stop_id"], r["to_stop_id"]) for r in paths}) == 3013, "pairs")
        check(all(r["is_bidirectional"] == "0" for r in paths), "directed Boston rows")
        check(
            {
                (r["service_id"], r["date"], r["exception_type"])
                for r in read("calendar_dates")
            }
            == {("NewYearsEve", "20261231", "1")},
            "service dates",
        )
        trips = read("trips")
        check(
            len(trips) == 459
            and all(
                r["route_id"] == "Orange"
                and r["service_id"] == "NewYearsEve"
                and r["wheelchair_accessible"] == "1"
                for r in trips
            ),
            "active trips",
        )
        stop_times = read("stop_times")
        check(
            len(stop_times) == 9180 and all(r["timepoint"] == "0" for r in stop_times),
            "approximate times",
        )
        by_trip = {t["trip_id"]: {} for t in trips}
        for row in stop_times:
            d = by_trip[row["trip_id"]]
            check(row["stop_id"] not in d, "unexpected loop")
            d[row["stop_id"]] = row
        check(all(len(t) == 20 for t in by_trip.values()), "trip completeness")
        return {
            "times": by_trip,
            "pathways": {r["pathway_id"]: r for r in read("pathways")},
            "levels": {r["level_id"]: r for r in read("levels")},
            "stops": {r["stop_id"]: r for r in read("stops")},
        }


def subway_plans(raw):
    check(
        set(raw) == {"data"} and raw["data"]["planConnection"]["routingErrors"] == [],
        "HTTP plan errors",
    )
    edges = raw["data"]["planConnection"]["edges"]
    result = []
    for edge in edges:
        legs = edge["node"]["legs"]
        modes = [leg["mode"] for leg in legs]
        check(modes in (["WALK"], ["WALK", "SUBWAY", "WALK"]), "unexpected modes")
        if len(legs) == 3:
            result.append(legs)
    check(1 <= len(result) <= 3, "transit search window")
    return result


def time_of(leg, key):
    return leg[key]["scheduledTime"][11:19]


def stop_id(ride, key):
    return ride[key]["stop"]["gtfsId"].split(":")[-1]


def trip_id(ride):
    return ride["trip"]["gtfsId"].split(":")[-1]


def check_trip(legs, departure, t):
    for leg in legs:
        start, end = [
            datetime.fromisoformat(leg[k]["scheduledTime"]) for k in ("start", "end")
        ]
        check((end - start).total_seconds() == leg["duration"], "timing mismatch")
    check(
        datetime.fromisoformat(legs[0]["start"]["scheduledTime"])
        >= datetime.fromisoformat(departure),
        "plan precedes query",
    )
    check(
        legs[0]["end"] == legs[1]["start"] and legs[1]["end"] == legs[2]["start"],
        "unexpected boarding or alighting margin",
    )
    ride = legs[1]
    check(ride["serviceDate"] == "2026-12-31", "service day")
    if t is not None:
        trip = t["times"][trip_id(ride)]
        a, b = (trip[stop_id(ride, k)] for k in ("from", "to"))
        check(
            time_of(ride, "start") == a["departure_time"]
            and time_of(ride, "end") == b["arrival_time"],
            "schedule mismatch",
        )
        check(int(b["stop_sequence"]) > int(a["stop_sequence"]), "stop order")


def features(leg, kind):
    return [
        s["feature"]
        for s in leg["steps"]
        if (s.get("feature") or {}).get("__typename") == kind
    ]


def without_levels(raw):
    value = copy.deepcopy(raw)
    for legs in subway_plans(value):
        for leg in legs[::2]:
            for lift in features(leg, "ElevatorUse"):
                lift.update({"from": None, "to": None, "verticalDirection": "UNKNOWN"})
    return value


def verify_text(leg, index, rec, build):
    rides = features(leg, "ElevatorUse")
    check(len(rides) <= 1, "unexpected multiple elevator step")
    check(
        not features(leg, "EscalatorUse") and not features(leg, "StairsUse"),
        "unhandled feature",
    )
    if rides:
        check(len(features(leg, "Entrance")) == 1, "entrance count")
        lift = rides[0]
        named = build in ("patched", "both")
        if named:
            start, end = lift["from"], lift["to"]
            check(start["name"] and end["name"], "level name")
            check(start["level"] != end["level"], "flat movement")
            expected = "UP" if end["level"] > start["level"] else "DOWN"
            check(lift["verticalDirection"] == expected, "vertical direction")
        else:
            check(
                lift["from"] is None
                and lift["to"] is None
                and lift["verticalDirection"] == "UNKNOWN",
                "unaltered null result",
            )
    for lang, (generic, prefix) in FLOOR.items():
        row = rec[lang]
        wanted = []
        if rides:
            wanted = [prefix + lift["to"]["name"] if named else generic]
        check(row["defaultText"] == row["list"] == wanted, "wrong floor wording")
        check(row["count"] == len(rides) and row["collapsed"] is False, "display state")
        check(row["stepTypes"] == ["ElevatorUse"] * len(rides), "wrong type")
        if rides:
            situation = "AFTER" if index == 0 else "BEFORE"
            check(row["kind"] == f"STEPS_{situation}_ENTRANCE_INSIDE", "entrance ordering")


def check_capture(raw, variables, rendered, build, field):
    plans = subway_plans(raw)
    check(len(plans) == (3 if field else 1), "route count")
    check(len(rendered) == 2 * len(plans), "walk row count")
    starts = [legs[1]["start"]["scheduledTime"] for legs in plans]
    check(starts == sorted(set(starts)), "departure order")
    for i, legs in enumerate(plans):
        check_trip(legs, variables["departure"], field)
        for k in (0, 2):
            r = rendered[2 * i + k // 2]
            check(
                r["trip"] == legs[1]["trip"]["gtfsId"] and r["index"] == k,
                "render lookup",
            )
            verify_text(legs[k], k, r, build)
    return len(plans)


def first(raw):
    return subway_plans(raw)[0]


def synthetic(records):
    for suffix, index, explicit, choice, fixed in [
        ("access", 0, 193, 140, 165),
        ("egress", 2, 206, 153, 178),
    ]:
        for profile in ("chair", "regular"):
            direction = suffix + "-" + profile
            for name, before, after in [
                ("explicit", explicit, explicit),
                ("choice", choice, fixed),
            ]:
                original, modified = [
                    records[name][key][direction] for key in ("release", "patched")
                ]
                old, new = [first(x)[index] for x in (original, modified)]
                check(
                    (old["duration"], new["duration"]) == (before, after),
                    "synthetic times",
                )
                check(len(features(old, "ElevatorUse")) == 1, "missing original lift")
                lift = features(new, "ElevatorUse")[0]
                names = [lift[a]["name"] for a in ("from", "to")]
                check(
                    names == (["Ground", "Fourth"] if index == 0 else ["Fourth", "Ground"]),
                    "synthetic levels",
                )
                check(
                    sum(
                        1
                        for e in original["data"]["planConnection"]["edges"]
                        if len(e["node"]["legs"]) == 1
                    )
                    == 1,
                    "walk alternative",
                )


def field_check(records):
    b = records["boston"]
    for arm in BUILDS:
        signed = arm in ("signed", "both")
        for key, result in b[arm].items():
            regular = key.endswith("-regular")
            north = key.startswith("egress")
            for legs in subway_plans(result):
                ride = legs[1]
                check(
                    (stop_id(ride, "from"), stop_id(ride, "to"))
                    == (("70007", "70025") if north else ("70024", "70006")),
                    "platforms",
                )
                expected = (
                    ((55, 47) if north else (53 if signed else 42, 58))
                    if regular
                    else ((178, 180) if north else (196 if signed else 42, 180))
                )
                check(
                    (legs[0]["duration"], legs[2]["duration"]) == expected,
                    "approach/exit time",
                )
                expected_lifts = (0, 0) if regular else (int(north or signed), 1)
                check(
                    tuple(len(features(legs[i], "ElevatorUse")) for i in (0, 2))
                    == expected_lifts,
                    "field lift count",
                )
                if arm in ("patched", "both") and not regular:
                    names = [
                        f["to"]["name"]
                        for leg in legs[::2]
                        for f in features(leg, "ElevatorUse")
                    ]
                    check(
                        names
                        == (
                            ["Platform", "Street"]
                            if north
                            else (
                                ["Orange Line platforms", "Street"] if signed else ["Street"]
                            )
                        ),
                        "station labels",
                    )
        reference = first(b[arm]["access-chair-090200"])
        expected = (
            ("79950014", "09:11:00", "09:28:00")
            if signed
            else ("79950013", "09:04:00", "09:21:00")
        )
        check(
            (
                trip_id(reference[1]),
                time_of(reference[1], "start"),
                time_of(reference[2], "end"),
            )
            == expected,
            "09:02 itinerary",
        )
    sweep = sorted(k for k in b["release"] if k.startswith("access-chair-"))
    changed = []
    for key in sweep:
        a, z = [first(b[arm][key])[1] for arm in ("release", "signed")]
        if trip_id(a) != trip_id(z):
            check((trip_id(a), trip_id(z)) == ("79950013", "79950014"), "changed trip")
            changed.append(key.split("-")[-1])
    check(
        len(sweep) == 11 and changed == ["090100", "090130", "090200", "090230", "090300"],
        "unexpected departure sensitivity",
    )


def trace_walk(legs, idx, t):
    """Recover the directed path in a control with ID labels on non-lift links."""
    walk = legs[idx]
    ride = legs[1]
    entrances = features(walk, "Entrance")
    check(len(entrances) == 1, "expected entrance")
    door = entrances[0]["entranceId"].split(":")[-1]
    platform = stop_id(ride, "from" if idx == 0 else "to")
    origin, target = (door, platform) if idx == 0 else (platform, door)
    position = origin
    rows = t["pathways"]
    named = []
    for s in walk["steps"]:
        if s["streetName"] in rows:
            named.append(s["streetName"])
        elif s["relativeDirection"] == "ELEVATOR":
            named.append(None)
    path = []
    for i, eid in enumerate(named):
        if eid is None:
            end = target if i + 1 == len(named) else rows[named[i + 1]]["from_stop_id"]
            matches = [
                r
                for r in rows.values()
                if r["pathway_mode"] == "5"
                and r["from_stop_id"] == position
                and r["to_stop_id"] == end
            ]
            check(len(matches) == 1, "ambiguous elevator row")
            row = matches[0]
            movement = features(walk, "ElevatorUse")[0]
            for site, k in [(position, "from"), (end, "to")]:
                if movement[k] is not None:
                    level = t["levels"][t["stops"][site]["level_id"]]
                    check(
                        movement[k]
                        == {
                            "level": float(level["level_index"]),
                            "name": level["level_name"],
                        },
                        "GTFS level disagrees with GraphQL response",
                    )
        else:
            row = rows[eid]
            check(row["pathway_mode"] != "5", "unexpected elevator ID")
        check(
            row["from_stop_id"] == position and row["is_bidirectional"] == "0",
            "path continuity",
        )
        position = row["to_stop_id"]
        path.append(row["pathway_id"])
    check(position == target, "path endpoint")
    return path


def trace_check(records, t):
    observations = []
    for arm in BUILDS:
        for key, trace in records["trace"][arm].items():
            plans = subway_plans(trace)
            original = subway_plans(records["boston"][arm][key])
            for i, (a, b) in enumerate(zip(plans, original, strict=True)):
                for left, right in zip(a, b, strict=True):
                    check(
                        {k: v for k, v in left.items() if k != "steps"}
                        == {k: v for k, v in right.items() if k != "steps"},
                        "trace changed a leg",
                    )
                    for kind in ("Entrance", "ElevatorUse"):
                        check(
                            features(left, kind) == features(right, kind),
                            "trace changed a feature",
                        )
                for idx in (0, 2):
                    path = trace_walk(a, idx, t)
                    down = [
                        int(t["pathways"][p]["stair_count"])
                        for p in path
                        if t["pathways"][p]["pathway_mode"] == "2"
                        and int(t["pathways"][p]["stair_count"] or 0) < 0
                    ]
                    lifts = [p for p in path if t["pathways"][p]["pathway_mode"] == "5"]
                    if key == "access-chair-090200" and i == idx == 0:
                        if arm in ("signed", "both"):
                            check(
                                path
                                == ["haecl-" + k for k in ("000", "002", "005", "016", "083")]
                                and lifts == ["haecl-016"]
                                and not down,
                                "corrected path",
                            )
                        else:
                            check(
                                path
                                in (
                                    ["haecl-" + k for k in ks]
                                    for ks in (
                                        (
                                            "000",
                                            "002",
                                            "008",
                                            "020",
                                            "057",
                                            "030",
                                            "085",
                                        ),
                                        (
                                            "000",
                                            "002",
                                            "008",
                                            "020",
                                            "056",
                                            "028",
                                            "084",
                                        ),
                                    )
                                )
                                and not lifts
                                and down == [-19, -19],
                                "descending path",
                            )
                    observations.append(
                        [
                            arm,
                            key,
                            i + 1,
                            trip_id(a[1]),
                            idx,
                            int(a[idx]["duration"]),
                            " ".join(path),
                            len(down),
                            -sum(down),
                            " ".join(lifts),
                        ]
                    )
    return observations


def tables_csv(records, traces):
    def csv_text(rows):
        stream = io.StringIO(newline="")
        csv.writer(stream, lineterminator="\n").writerows(rows)
        return stream.getvalue()

    summary = [
        [
            "case",
            "build",
            "request",
            "trip_id",
            "access_seconds",
            "train_departure",
            "train_arrival",
            "egress_seconds",
            "api_access_floor",
            "api_egress_floor",
        ]
    ]
    for scenario, by_arm in sorted(records.items()):
        for arm, by_id in sorted(by_arm.items()):
            for key, record in sorted(by_id.items()):
                legs = first(record)
                ends = []
                for leg in legs[::2]:
                    rides = features(leg, "ElevatorUse")
                    ends.append(
                        (rides[0]["to"] or {}).get("name", "UNKNOWN") if rides else ""
                    )
                summary.append(
                    [
                        scenario,
                        arm,
                        key,
                        trip_id(legs[1]),
                        int(legs[0]["duration"]),
                        time_of(legs[1], "start"),
                        time_of(legs[1], "end"),
                        int(legs[2]["duration"]),
                        *ends,
                    ]
                )
    columns = [
        "build",
        "request",
        "rank",
        "trip_id",
        "leg_index",
        "seconds",
        "pathway_ids",
        "descending_links",
        "descending_steps",
        "elevator_ids",
    ]
    return {"first.csv": csv_text(summary), "trace.csv": csv_text([columns, *traces])}


def request_map():
    requests = {}
    for scenario, fixture in data(FIX / "cases.json").items():
        arms = BUILDS if scenario in ("boston", "trace") else BUILDS[:2]
        for arm in arms:
            for key, variables in cases(fixture):
                requests[f"{scenario}-{arm}-{key}.json"] = request_body(variables)
    check(len(requests) == 96, "request inventory")
    return requests


def receipt_csv(bodies):
    requests = request_map()
    check(set(bodies) == set(requests), "HTTP inventory")
    stream = io.StringIO(newline="")
    writer = csv.writer(stream, lineterminator="\n")
    writer.writerow(["case", "request_sha256", "response_bytes", "response_sha256"])
    for name, body in sorted(bodies.items()):
        writer.writerow(
            [
                name,
                hashlib.sha256(requests[name]).hexdigest(),
                len(body),
                hashlib.sha256(body).hexdigest(),
            ]
        )
    return stream.getvalue().encode()


def verify(bodies, rendered):
    verify_inputs()
    check(receipt_csv(bodies) == (EVIDENCE / "receipts.csv").read_bytes(), "wire digests")
    t = tables()
    captures = json.loads(rendered)
    display = captures["captures"]
    controls = captures["controls"]
    check(
        len(controls) == 5
        and controls["two_rides"]["collapsed"]
        and controls["no_direction"]["defaultText"] == ["Elevator to floor Fourth"]
        and controls["no_entrance"]["defaultText"] == []
        and controls["empty_name"]["defaultText"]
        == controls["no_destination"]["defaultText"]
        == ["Elevator"],
        "controls",
    )
    count = 0
    out = {}
    names = set()
    for scenario, fixture in data(FIX / "cases.json").items():
        field = t if scenario in ("boston", "trace") else None
        by_arm = {}
        for arm in BUILDS if field else BUILDS[:2]:
            by_arm[arm] = {}
            for key, variables in cases(fixture):
                filename = f"{scenario}-{arm}-{key}.json"
                names.add(filename)
                raw = json.loads(bodies[filename])
                count += check_capture(raw, variables, display[filename], arm, field)
                by_arm[arm][key] = raw
        for baseline, candidate in [("release", "patched"), ("signed", "both")]:
            if scenario == "choice" or candidate not in by_arm:
                continue
            for k, result in by_arm[candidate].items():
                check(
                    without_levels(result) == by_arm[baseline][k],
                    f"unintended difference in {scenario} {candidate} {k}",
                )
        out[scenario] = by_arm
    check(
        names == set(display) == set(bodies) and len(names) == 96,
        "inventory",
    )
    check(count == 256, "plan count")
    changes = {}
    for baseline, candidate in [("release", "patched"), ("signed", "both")]:
        for key, old in out["boston"][baseline].items():
            new = out["boston"][candidate][key]
            different = old != new
            check(different == ("-chair" in key), "unexpected Boston pair")
            changed_text = (
                display[f"boston-{baseline}-{key}.json"]
                != display[f"boston-{candidate}-{key}.json"]
            )
            check(changed_text == different, "client change disagrees with server")
            changes[candidate, key] = different
    check(len(changes) == 30 and sum(changes.values()) == 26, "changed pairs")
    synthetic(out)
    field_check(out)
    traces = trace_check(out, t)
    check(len(traces) == 120, "trace count")
    for name, text in tables_csv(out, traces).items():
        check((EVIDENCE / name).read_bytes() == text.encode(), name + " differs")
    print(
        "PASS 96 original HTTP bodies, 256 transit plans, 1,536 saved renders, 120 traced walks"
    )
    print(
        "PASS 30 Boston pairs · 26 gained elevator wording, 4 unchanged, no other API changes"
    )
    return out, display, t
