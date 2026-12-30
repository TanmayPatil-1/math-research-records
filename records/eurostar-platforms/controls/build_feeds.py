"""Regenerate six small, synthetic GTFS feeds with one station. No network."""

from pathlib import Path
import csv
import io
import zipfile

ROOT = Path(__file__).resolve().parent


def build(case):
    spare = case.startswith("spare-")
    # X remains rail in every file. Only the type of L differs in the mode pair.
    local_type = 2 if case == "rail" else 3
    parent = "" if case == "detached" else "S"
    bay_code = "A" if case == "spare-coded" else ""
    groups = []
    stops = [
        (
            "stop_id",
            "stop_name",
            "stop_lat",
            "stop_lon",
            "location_type",
            "parent_station",
            "platform_code",
        ),
        ("S", "Maple Square", "42.4010", "-71.0510", 1, "", ""),
        ("G", "Maple Square", "42.4006", "-71.0510", 0, parent, bay_code),
        ("D", "South Street", "42.3920", "-71.0510", 0, "", ""),
        ("W", "West Junction", "42.4013", "-71.0820", 0, "", ""),
    ]
    for n in range(1, 6 if spare else 3):
        k = f"T{n}"
        stops.append(
            (
                k,
                f"Maple Square Rail Track {n}",
                f"42.{4010+n*2:04d}",
                "-71.0510",
                0,
                "S",
                n,
            )
        )
        groups.append(("A", k))
    if not spare:
        stops.append(("E", "East Junction", "42.4013", "-71.0200", 0, "", ""))
        groups.append(("A", "E"))
    trips = [
        (
            "route_id",
            "service_id",
            "trip_id",
            "trip_headsign",
            "direction_id",
            "shape_id",
        ),
        ("L", "daily", "local", "South Street", 0, "local-line"),
    ]
    times = [
        ("trip_id", "arrival_time", "departure_time", "stop_id", "stop_sequence"),
        ("local", "08:00:00", "08:00:00", "G", 1),
        ("local", "08:04:00", "08:04:00", "D", 2),
    ]
    shapes = [
        ("shape_id", "shape_pt_lat", "shape_pt_lon", "shape_pt_sequence"),
        ("local-line", "42.4006", "-71.0510", 1),
        ("local-line", "42.3920", "-71.0510", 2),
    ]
    for n in range(1, 6 if spare else 2):
        trip = f"x{n}"
        start = f"T{n}" if spare else "E"
        origin = next(r for r in stops if r[0] == start)
        trips.append(("X", "daily", trip, "West Junction", 0, trip))
        shapes.extend(
            [(trip, origin[2], origin[3], 1), (trip, "42.4013", "-71.0820", 2)]
        )
        a, b = f"{n+5:02d}:00:00", f"{n+5:02d}:08:00"
        # In both failing feeds we plant the same single-character, valid-ID typo.
        # The route, timetable and shape stay exactly as in the intended schedule.
        call = "T4" if n == 5 and case != "spare-correct" else start
        times.extend([(trip, a, a, call, 1), (trip, b, b, "W", 2)])
    return {
        "agency": [
            (
                "agency_id",
                "agency_name",
                "agency_url",
                "agency_timezone",
                "agency_lang",
            ),
            ("EX", "Example Transit", "https://example.org/", "America/New_York", "en"),
        ],
        "feed_info": [
            (
                "feed_publisher_name",
                "feed_publisher_url",
                "feed_lang",
                "feed_version",
                "feed_contact_email",
                "feed_start_date",
                "feed_end_date",
            ),
            (
                "Example Transit",
                "https://example.org/",
                "en",
                "2262",
                "info@example.org",
                20261201,
                20271231,
            ),
        ],
        "calendar": [
            (
                "service_id",
                "monday",
                "tuesday",
                "wednesday",
                "thursday",
                "friday",
                "saturday",
                "sunday",
                "start_date",
                "end_date",
            ),
            ("daily", 1, 1, 1, 1, 1, 1, 1, 20261201, 20271231),
        ],
        "stops": stops,
        "routes": [
            (
                "route_id",
                "agency_id",
                "route_short_name",
                "route_long_name",
                "route_type",
                "network_id",
            ),
            ("L", "EX", "8", "Maple Square to South Street", local_type, "Local"),
            ("X", "EX", "R", "Junction Line", 2, "Rail"),
        ],
        "trips": trips,
        "stop_times": times,
        "shapes": shapes,
        "areas": [("area_id", "area_name"), ("A", "Rail fare area")],
        "stop_areas": [("area_id", "stop_id"), ("A", "W"), *groups],
        "fare_products": [
            ("fare_product_id", "amount", "currency"),
            ("Base", "3.50", "USD"),
        ],
        "fare_leg_rules": [
            ("network_id", "from_area_id", "to_area_id", "fare_product_id"),
            ("Rail", "A", "A", "Base"),
        ],
    }


def write(case, path):
    with zipfile.ZipFile(path, "w") as z:
        for table, rows in sorted(build(case).items()):
            s = io.StringIO(newline="")
            csv.writer(s, lineterminator="\r\n").writerows(rows)
            info = zipfile.ZipInfo(table + ".txt", (2026, 12, 28, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, s.getvalue().encode())


CASES = ("rail", "bus", "detached", "spare-coded", "spare-uncoded", "spare-correct")
if __name__ == "__main__":
    (ROOT / "feeds").mkdir(exist_ok=True)
    for case in CASES:
        write(case, ROOT / "feeds" / (case + ".zip"))
