"""Fictional Paper Harbor Transit data. Construct the same small GTFS archive on every run."""

import csv
from io import BytesIO, StringIO
from zipfile import ZIP_STORED, ZipFile, ZipInfo


def csv_table(columns, rows):
    buffer = StringIO(newline="")
    header = columns.split()
    writer = csv.writer(buffer, lineterminator="\r\n")
    writer.writerow(header)
    for row in rows:
        if len(row) != len(header):
            raise ValueError("Demo table has an inconsistent record width.")
        writer.writerow(row)
    return buffer.getvalue().encode("utf-8")


def archive(members, compression=ZIP_STORED):
    stream = BytesIO()
    with ZipFile(stream, "w") as z:
        for name, contents in members:
            info = ZipInfo(name, date_time=(2027, 1, 1, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            data = contents.encode("utf-8") if isinstance(contents, str) else contents
            z.writestr(info, data, compress_type=compression)
    return stream.getvalue()


def demo_tables():
    stops = [
        ("A", "Canal Exchange", "42.124000", "-72.457000", 1, "", ""),
        ("001", "North Arcade", "42.124180", "-72.457100", 2, "A", "A0"),
        ("002", "Ticket Gallery", "42.124110", "-72.457080", 3, "A", "AM"),
        ("003", "Quay Hall", "42.124020", "-72.457060", 3, "A", "AQ"),
        ("004", "Canal Exchange, Track 1", "42.123950", "-72.456890", 0, "A", "AQ"),
        ("005", "Garden Entrance", "42.124030", "-72.457100", 2, "A", "A0"),
        ("B", "Copper Lantern", "42.127500", "-72.435000", 1, "", ""),
        ("101", "Copper Lantern, Track 1", "42.127540", "-72.434930", 0, "B", "B1"),
        ("102", "West Balcony", "42.127520", "-72.435090", 3, "B", "B1"),
        ("103", "Market Arch", "42.127480", "-72.435160", 2, "B", "B0"),
        ("104", "Copper Lantern, Track 2", "42.127460", "-72.435030", 0, "B", "B0"),
        ("C", "Lightwell Park", "42.129970", "-72.414000", 1, "", ""),
        ("201", "Lightwell Park, Track 1", "42.130000", "-72.414000", 0, "C", "C0"),
        ("202", "Park Footbridge", "42.129930", "-72.414050", 2, "C", "C1"),
    ]
    pathways = [
        ("arcade-stairs", "001", "002", 2, 1, 9, 8, "", "Ticket Gallery"),
        ("arcade-lift", "001", "002", 5, 1, "", 12, "", "Ticket Gallery lift"),
        ("gallery-stairs", "002", "003", 2, 1, 21, 18, -31, "Quay Hall"),
        ("gallery-lift", "002", "003", 5, 1, "", "", "", "Quay Hall lift"),
        ("garden-lift", "005", "003", 5, 1, "", 32, "", "Garden lift"),
        ("quay-walk", "003", "004", 1, 1, 27, 21, "", "Track 1"),
        ("market-stairs", "103", "102", 2, 1, 10, 10, 18, "West Balcony"),
        ("market-lift", "103", "102", 5, 1, "", "", "", "West Balcony lift"),
        ("lantern-walk", "102", "101", 1, 1, 20, 15, "", "Track 1"),
        ("bridge-walk", "103", "104", 1, 1, 12, 10, "", "Track 2"),
        ("platform-lift", "101", "104", 5, 1, "", 24, "", "Track 2 lift"),
        ("park-stairs", "202", "201", 2, 1, 14, "", "", "Track 1"),
        ("park-lift", "202", "201", 5, 1, "", 18, "", "Park lift"),
    ]
    levels = [
        ("A0", "0", "Street"),
        ("AM", "-0.5", "Gallery"),
        ("AQ", "-4", "Quay"),
        ("B0", "0", "Market"),
        ("B1", "1", "Balcony"),
        ("C0", "0", "Platform"),
        ("C1", "1", "Footbridge"),
    ]
    positions = {s[0]: s[2:4] for s in stops}
    trips, calls, shapes = [], [], []
    for direction, stops_in_order, destination in (
        (0, ("004", "101", "201"), "Lightwell Park"),
        (1, ("201", "104", "004"), "Canal Exchange"),
    ):
        shape = f"shape-{direction}"
        for sequence, stop in enumerate(stops_in_order, 1):
            shapes.append((shape, *positions[stop], sequence))
        for hour in range(7, 20):
            trip = f"PH-{direction}-{hour:02d}"
            trips.append(("L", "daily", trip, destination, direction, shape))
            for sequence, stop in enumerate(stops_in_order, 1):
                minute = direction * 30 + 4 * (sequence - 1)
                time = f"{hour:02d}:{minute:02d}:00"
                calls.append((trip, time, time, stop, sequence, 1))

    return {
        "agency.txt": csv_table("agency_id agency_name agency_url agency_timezone agency_lang", [
            ("PH", "Paper Harbor Transit (fictional)", "https://example.org/", "America/New_York", "en"),
        ]),
        "calendar.txt": csv_table(
            "service_id monday tuesday wednesday thursday friday saturday sunday start_date end_date",
            [("daily", 1, 1, 1, 1, 1, 1, 1, "20270101", "20271231")],
        ),
        "feed_info.txt": csv_table(
            "feed_publisher_name feed_publisher_url feed_lang feed_start_date feed_end_date feed_version feed_contact_url",
            [("Paper Harbor Transit (fictional)", "https://example.org/", "en", "20270101", "20271231", "demo-1",
              "https://example.org/")],
        ),
        "levels.txt": csv_table("level_id level_index level_name", levels),
        "pathways.txt": csv_table(
            "pathway_id from_stop_id to_stop_id pathway_mode is_bidirectional length traversal_time stair_count signposted_as",
            pathways,
        ),
        "routes.txt": csv_table(
            "route_id agency_id route_short_name route_long_name route_type route_color route_text_color",
            [("L", "PH", "L", "Lantern Line", 0, "00564C", "FFFFFF")],
        ),
        "shapes.txt": csv_table("shape_id shape_pt_lat shape_pt_lon shape_pt_sequence", shapes),
        "stop_times.txt": csv_table("trip_id arrival_time departure_time stop_id stop_sequence timepoint", calls),
        "stops.txt": csv_table("stop_id stop_name stop_lat stop_lon location_type parent_station level_id", stops),
        "trips.txt": csv_table("route_id service_id trip_id trip_headsign direction_id shape_id", trips),
    }


def demo():
    return archive(sorted(demo_tables().items()))


if __name__ == "__main__":
    import argparse
    from pathlib import Path

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="Write to a new .zip file without replacing any existing file.")
    options = parser.parse_args()
    with options.output.open("xb") as out:
        out.write(demo())
