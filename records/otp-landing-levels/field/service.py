"""Project two days of rail service and distinguish usable directions of terminal calls."""

from collections import Counter, defaultdict
import csv
import io

DAYS = ("20270101", "20270104")
FIELDS = {
    "calendar_dates": ("service_id", "date", "exception_type"),
    "routes": ("route_id", "route_type"),
    "trips": ("trip_id", "route_id", "service_id", "wheelchair_accessible"),
    "stop_times": (
        "trip_id", "stop_id", "stop_sequence", "arrival_time",
        "departure_time", "pickup_type", "drop_off_type",
    ),
}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def encode(columns, rows):
    buf = io.StringIO(newline="")
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(columns)
    writer.writerows(rows)
    return buf.getvalue().encode("utf-8")


def read(archive, name):
    with archive.open(name) as raw, io.TextIOWrapper(raw, encoding="utf-8-sig", newline="") as src:
        yield from csv.DictReader(src, strict=True)


def project(archive, targets, rail_type):
    """Only for the pinned GTFS archives. Neither has calendar.txt nor frequencies.txt."""
    check(not {"calendar.txt", "frequencies.txt"}.intersection(archive.namelist()), "unexpected service table")
    projected = {}

    def subset(table, keep):
        fields = FIELDS[table]
        rows = (
            (n, *(r[k] for k in fields))
            for n, r in enumerate(read(archive, table + ".txt"), 2) if keep(r)
        )
        return encode(("record", *fields), rows)

    def include(name, keep):
        projected[name + ".csv"] = subset(name, keep)
        return tuple(csv.DictReader(io.StringIO(projected[name + ".csv"].decode("utf-8"))))

    calendar = include("calendar_dates", lambda r: r["date"] in DAYS)
    check(all(r["exception_type"] == "1" for r in calendar), "unsupported service removal")
    active = {r["service_id"] for r in calendar}
    routes = include("routes", lambda r: r["route_type"] == rail_type)
    line_ids = {r["route_id"] for r in routes}

    outsiders = set()

    def active_rail(r):
        if r["service_id"] not in active:
            return False
        if r["route_id"] in line_ids:
            return True
        outsiders.add(r["trip_id"])
        return False

    trips = include("trips", active_rail)
    rail_ids = {r["trip_id"] for r in trips}
    check(not outsiders.intersection(rail_ids), "conflicting trip IDs")

    # Avoid allocating millions of dictionaries solely to discard non-rail events.
    def events():
        with archive.open("stop_times.txt") as raw, io.TextIOWrapper(
            raw, encoding="utf-8-sig", newline=""
        ) as src:
            rows = csv.reader(src, strict=True)
            header = next(rows)
            ids = [header.index(k) for k in FIELDS["stop_times"]]
            for n, row in enumerate(rows, 2):
                trip = row[ids[0]]
                if trip in rail_ids:
                    yield (n, *(row[i] for i in ids))
                elif trip in outsiders and row[ids[1]] in targets:
                    raise ValueError(f"event outside selected rail modes, record {n}")

    projected["stop_times.csv"] = encode(("record", *FIELDS["stop_times"]), events())
    return projected


def audit(projection, targets):
    def records(table):
        source = io.StringIO(projection[table + ".csv"].decode("utf-8"), newline="")
        rows = csv.DictReader(source, strict=True)
        check(rows.fieldnames == ["record", *FIELDS[table]], "unexpected service columns")
        previous = 1
        for row in rows:
            check(int(row["record"]) > previous, "non-increasing source record")
            previous = int(row["record"])
            yield row

    dates = defaultdict(set)
    for r in records("calendar_dates"):
        d = r["date"]
        check(d in DAYS and d not in dates[r["service_id"]] and r["exception_type"] == "1", "invalid date")
        dates[r["service_id"]].add(d)
    routes = {r["route_id"] for r in records("routes")}
    trips = {}
    for r in records("trips"):
        trip = r["trip_id"]
        check(trip not in trips and r["route_id"] in routes and r["service_id"] in dates, "trip references")
        trips[trip] = r

    # Include all stops on each selected trip. A terminal call alone is insufficient
    # evidence of onward service in the other direction.
    sequences = defaultdict(list)
    for row in records("stop_times"):
        sequences[row["trip_id"]].append(row)
    check(sequences.keys() == trips.keys(), "trip and call sets disagree")
    counts = defaultdict(Counter)
    lines = defaultdict(set)
    witnesses = {}
    for trip, rows in sequences.items():
        rows.sort(key=lambda r: int(r["stop_sequence"]))
        check(len(rows) >= 2 and len({int(r["stop_sequence"]) for r in rows}) == len(rows), "invalid stop sequence")
        t = trips[trip]
        for i, r in enumerate(rows):
            stop = r["stop_id"]
            if stop not in targets:
                continue
            for day in dates[t["service_id"]]:
                k = (day, stop)
                counts[k]["calls"] += 1
                lines[k].add(t["route_id"])
                for role, usable in (
                    ("pickup", i < len(rows) - 1 and r["pickup_type"] in ("", "0") and r["departure_time"]),
                    ("dropoff", i > 0 and r["drop_off_type"] in ("", "0") and r["arrival_time"]),
                ):
                    if usable:
                        counts[k][role] += 1
                        if t["wheelchair_accessible"] == "1":
                            counts[k][role + "_trip_accessible"] += 1
                        witnesses.setdefault((day, stop, role), r["record"])
    return [
        {
            "service_day": day,
            "platform": stop,
            "routes": "|".join(sorted(lines[day, stop])),
            **{k: counts[day, stop][k] for k in (
                "calls", "pickup", "dropoff", "pickup_trip_accessible", "dropoff_trip_accessible",
            )},
            "pickup_record": witnesses.get((day, stop, "pickup"), ""),
            "dropoff_record": witnesses.get((day, stop, "dropoff"), ""),
        }
        for day in DAYS for stop in sorted(targets)
    ]
