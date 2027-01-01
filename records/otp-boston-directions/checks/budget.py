"""Check the observed one-second replay against an independent GTFS timetable lookup."""

import csv
import hashlib
import json
from io import StringIO
from itertools import groupby
from zipfile import ZipFile

from server import sweep
from verify import BUILDS, EVIDENCE, FIX, first, time_of, trip_id


def check(value, context):
    if not value:
        raise ValueError(context)


def seconds(clock):
    h, m, s = map(int, clock.split(":"))
    return (h * 60 + m) * 60 + s


def read(z, name):
    return csv.DictReader(StringIO(z.read(name + ".txt").decode("utf-8-sig")))


def departures():
    with ZipFile(FIX / "orange.zip") as z:
        days = {
            r["service_id"]
            for r in read(z, "calendar_dates")
            if r["date"] == "20261231" and r["exception_type"] == "1"
        }
        check(days == {"NewYearsEve"}, days)
        rides = {
            r["trip_id"]
            for r in read(z, "trips")
            if r["service_id"] in days
            and r["route_id"] == "Orange"
            and r["wheelchair_accessible"] == "1"
        }
        check(len(rides) == 459, "eligible Orange Line trips")
        stops = {}
        for r in read(z, "stop_times"):
            if r["trip_id"] in rides and r["stop_id"] in {"70024", "70006"}:
                check(r["timepoint"] == "0", "unexpected exact time")
                stops.setdefault(r["trip_id"], {})[r["stop_id"]] = r
    return sorted(
        (seconds(s["70024"]["departure_time"]), trip)
        for trip, s in stops.items()
        if set(s) == {"70024", "70006"}
        and s["70024"]["pickup_type"] == s["70006"]["drop_off_type"] == "0"
        and int(s["70024"]["stop_sequence"]) < int(s["70006"]["stop_sequence"])
    )


def clock(sec):
    return f"{sec // 3600:02}:{sec // 60 % 60:02}:{sec % 60:02}"


def read_live(run):
    observed = {}
    for arm in BUILDS:
        with (run / f"boston-{arm}-window.csv").open(encoding="utf-8") as f:
            rows = list(csv.reader(f))
        check(len(rows) == len(dict(rows)) == 301, "live response inventory")
        observed[arm] = {f"{k[:2]}:{k[2:4]}:{k[4:]}": value for k, value in rows}
    return observed


def read_saved():
    """Expand one row per run of identical raw HTTP bodies."""
    observed = {arm: {} for arm in BUILDS}
    with (EVIDENCE / "window.csv").open(encoding="utf-8") as f:
        for row in csv.DictReader(f):
            arm = row["build"]
            for start in range(seconds(row["first_start"]), seconds(row["last_start"]) + 1):
                t = clock(start)
                check(t not in observed[arm], "overlapping intervals")
                observed[arm][t] = row["response_sha256"]
    return observed


def timetable(observed, bodies):
    """Recompute every first departure without OTP, given the measured access times."""
    fixture = json.loads((FIX / "cases.json").read_bytes())["boston"]
    starts = [v["departure"][11:19] for _, v in sweep(fixture)]
    sampled = fixture["southbound"]
    check(starts == [clock(seconds("08:59:30") + i) for i in range(301)], "start sequence")
    check(sampled == starts[::30], "sampled times")
    trips = departures()
    summary = StringIO(newline="")
    writer = csv.writer(summary, lineterminator="\n")
    writer.writerow(
        [
            "build",
            "first_start",
            "last_start",
            "starts",
            "approach_s",
            "first_train",
            "trip_id",
            "response_sha256",
        ]
    )
    selected = {}
    for arm in BUILDS:
        by_time = observed[arm]
        check(set(by_time) == set(starts), "sweep coverage")
        prefix = f"boston-{arm}-access-chair-"
        saved = {
            hashlib.sha256(raw).hexdigest(): first(json.loads(raw))
            for k, raw in bodies.items()
            if k.startswith(prefix)
        }
        check(len(saved) == 2 and set(by_time.values()) == set(saved), "known reply bodies")
        for t in sampled:
            name = prefix + t.replace(":", "") + ".json"
            check(by_time[t] == hashlib.sha256(bodies[name]).hexdigest(), "sample mismatch")
        for digest, group in groupby(starts, by_time.__getitem__):
            interval = list(group)
            access, ride, _ = saved[digest]
            duration = int(access["duration"])
            actual = seconds(time_of(ride, "start")), trip_id(ride)
            writer.writerow(
                [
                    arm,
                    interval[0],
                    interval[-1],
                    len(interval),
                    duration,
                    time_of(ride, "start"),
                    actual[1],
                    digest,
                ]
            )
            for t in interval:
                # Direct subway trip. Boarding slack is zero and no transfer is involved.
                target = seconds(t) + duration
                predicted = next(pair for pair in trips if pair[0] >= target)
                check(actual == predicted, (arm, t, predicted, actual))
                check(
                    seconds(time_of(access, "start")) >= seconds(t), "walk starts too early"
                )
                selected[arm, t] = actual
    changed = []
    for t in starts:
        check(
            selected["release", t] == selected["patched", t]
            and selected["signed", t] == selected["both", t],
            "level patch changed train",
        )
        if selected["release", t] != selected["signed", t]:
            check(
                selected["release", t] == (seconds("09:04:00"), "79950013")
                and selected["signed", t] == (seconds("09:11:00"), "79950014"),
                "departures",
            )
            changed.append(t)
    check(changed == [clock(seconds("09:00:45") + i) for i in range(154)], "window")
    check([t for t in sampled if t in changed] == sampled[3:8], "original sample")
    return summary.getvalue().encode()


def verify_window(bodies, live=None):
    observed = read_live(live) if live else read_saved()
    check(timetable(observed, bodies) == (EVIDENCE / "window.csv").read_bytes(), "window CSV")
    print("PASS 1,204 departures match GTFS given access times · 5/11 sampled starts change")
    print(
        "PASS only the stair predicate moves the first train · 154/301 starts, 09:00:45–09:03:18"
    )
