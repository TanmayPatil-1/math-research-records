"""Project the supplied VBB schedule locally. The archived ZIP never needs extraction."""

import csv
import hashlib
import io
import zipfile

VBB_SHA = "5bf0855623e20722ce5a87fa1c152a92591dff4c3488c8afcb6fb31d55a789cd"
MAP_SHA = "567e6c49f99fe748c2123c1f3ffa44ebef9113deca2392334526b63f1d747382"
DATE = "20261228"
STATIONS = {
    "de:11000:900100020": "Potsdamer Platz",
    "de:11000:900003102": "Bellevue",
    "de:11000:900003200": "Hauptbahnhof",
    "de:11000:900003201": "Hauptbahnhof",
}
WINDOW = (8 * 3600, 11 * 3600)


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def rows(z, table):
    with io.TextIOWrapper(
        z.open(table + ".txt"), encoding="utf-8-sig", newline=""
    ) as src:
        yield from csv.DictReader(src, strict=True)


def station(stop):
    key = ":".join(stop["stop_id"].split(":")[:3])
    return STATIONS.get(key) or STATIONS.get(stop["parent_station"])


def seconds(clock):
    h, m, s = map(int, clock.split(":"))
    return (h * 60 + m) * 60 + s


def active(calendar, exceptions, day, weekday):
    result = {
        r["service_id"]
        for r in calendar
        if r[weekday] == "1" and r["start_date"] <= day <= r["end_date"]
    }
    for r in exceptions:
        if r["date"] == day:
            require(r["exception_type"] in {"1", "2"}, "exception type")
            (result.add if r["exception_type"] == "1" else result.discard)(
                r["service_id"]
            )
    return result


def times(z):
    with io.TextIOWrapper(
        z.open("stop_times.txt"), encoding="utf-8-sig", newline=""
    ) as f:
        stream = csv.reader(f, strict=True)
        fields = next(stream)
        require(
            fields
            == [
                "trip_id",
                "stop_id",
                "stop_sequence",
                "pickup_type",
                "drop_off_type",
                "stop_headsign",
                "arrival_time",
                "departure_time",
            ],
            "unexpected stop_times columns",
        )
        yield fields
        yield from stream


def select(source):
    require(digest(source) == VBB_SHA, "VBB archive hash")
    with zipfile.ZipFile(source) as z:
        calendar = list(rows(z, "calendar"))
        exceptions = list(rows(z, "calendar_dates"))
        service = active(calendar, exceptions, DATE, "monday")
        previous = active(calendar, exceptions, "20261227", "sunday")
        stops = {r["stop_id"]: r for r in rows(z, "stops")}
        served = {
            s
            for s, r in stops.items()
            if station(r) and r["location_type"] in {"0", ""}
        }
        trip_service = {r["trip_id"]: r["service_id"] for r in rows(z, "trips")}
        require(
            not list(rows(z, "frequencies")), "frequency-based trips require expansion"
        )
        # Select trips on the service date by any scheduled call at a station member.
        # The second pass below keeps every stop on each selected trip.
        trips = set()
        start, end = WINDOW
        stream = times(z)
        fields = next(stream)
        previous_day = set()
        for row in stream:
            trip, stop = row[:2]
            if stop not in served:
                continue
            arrival, departure = map(seconds, row[-2:])
            if trip_service[trip] in service:
                trips.add(trip)
            if (
                trip_service[trip] in previous
                and start + 86400 <= departure
                and arrival < end + 86400
            ):
                previous_day.add(trip)
        require(not previous_day, "additional previous-day trips in the window")
        require({"315044776", "314923237"} <= trips, "missing example")
        calls = []
        stream = times(z)
        require(next(stream) == fields, "stop_times schema")
        for row in stream:
            if row[0] in trips:
                calls.append(dict(zip(fields, row, strict=True)))
        require({r["trip_id"] for r in calls} == trips, "incomplete trips")
        chosen = {r["trip_id"]: r for r in rows(z, "trips") if r["trip_id"] in trips}
        route_ids = {r["route_id"] for r in chosen.values()}
        routes = {
            r["route_id"]: r for r in rows(z, "routes") if r["route_id"] in route_ids
        }
        agencies = {r["agency_id"] for r in routes.values()}
        services = {r["service_id"] for r in chosen.values()}
        shapes = {r["shape_id"] for r in chosen.values()} - {""}
        stop_ids = {r["stop_id"] for r in calls}
        stop_ids |= {stops[k]["parent_station"] for k in stop_ids} - {""}
        levels = {stops[k]["level_id"] for k in stop_ids} - {""}

        def usable(r):
            for d in ("from", "to"):
                for t, allowed in (
                    ("trip", trips),
                    ("route", route_ids),
                    ("stop", stop_ids),
                ):
                    key = r[d + "_" + t + "_id"]
                    if key and key not in allowed:
                        return False
            return True

        result = {
            "agency": [r for r in rows(z, "agency") if r["agency_id"] in agencies],
            "calendar": [r for r in calendar if r["service_id"] in services],
            "calendar_dates": [r for r in exceptions if r["service_id"] in services],
            "routes": list(routes.values()),
            "trips": list(chosen.values()),
            "stop_times": calls,
            "stops": [r for k, r in stops.items() if k in stop_ids],
            "levels": [r for r in rows(z, "levels") if r["level_id"] in levels],
            "transfers": [r for r in rows(z, "transfers") if usable(r)],
            "shapes": [r for r in rows(z, "shapes") if r["shape_id"] in shapes],
        }
        require({r["shape_id"] for r in result["shapes"]} == shapes, "shape references")
        return {name: data for name, data in result.items() if data}


def pack(path, tables):
    with zipfile.ZipFile(path, "x") as z:
        for name, data in sorted(tables.items()):
            info = zipfile.ZipInfo(name + ".txt", (2026, 12, 28, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            out = io.StringIO(newline="")
            writer = csv.DictWriter(out, fieldnames=list(data[0]), lineterminator="\n")
            writer.writeheader()
            writer.writerows(data)
            z.writestr(
                info,
                out.getvalue().encode(),
                compress_type=zipfile.ZIP_DEFLATED,
                compresslevel=9,
            )
