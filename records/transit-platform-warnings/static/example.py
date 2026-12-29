"""Build a small, entirely fictional GTFS exercise with four unused platforms."""
import csv
from io import StringIO
from pathlib import Path
from zipfile import ZIP_STORED, ZipFile, ZipInfo


def build(output):
    entries = {}
    def table(name, cols, data):
        out = StringIO(newline="")
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(cols.split())
        writer.writerows(data)
        entries[name + ".txt"] = out.getvalue().encode("utf-8")

    table("agency", "agency_id agency_name agency_url agency_timezone",
          [["A", "Fictional Transit", "https://example.org/", "America/New_York"]])
    table("feed_info", "feed_publisher_name feed_publisher_url feed_lang feed_start_date feed_end_date feed_version",
          [["Example", "https://example.org/", "en", "20261201", "20270430", "Synthetic A"]])
    table("calendar", "service_id monday tuesday wednesday thursday friday saturday sunday start_date end_date",
          [["D", 1, 1, 1, 1, 1, 1, 1, "20261201", "20270430"]])
    table("routes", "route_id agency_id route_short_name route_long_name route_type",
          [["B", "A", "5", "City Bus", 3], ["R", "A", "8", "Local Railway", 2]])
    table("trips", "route_id service_id trip_id trip_headsign trip_route_type",
          [["B", "D", "TB", "East", ""], ["R", "D", "TR", "South", ""]])
    stops = []
    # The first three stations have a scheduled sibling. The last is a control.
    for number, (station, name, sibling, mode, code) in enumerate([
            ("M", "Market", "bus", "3", ""),
            ("G", "Garden", "general", "2", ""),
            ("P", "Park", "track", "2", "2"),
            ("U", "University", "", "", "")]):
        lat = 42.35 - number * .01
        stops.append([station, name, f"{lat:.5f}", "-71.1", 1, "", "", ""])
        stops.append([station+"-1", name+" Track 1", f"{lat:.5f}", "-71.1001", 0, station, "1", "2"])
        if sibling:
            stops.append([station+"-used", name+" "+sibling, f"{lat:.5f}", "-71.0999", 0, station, code, mode])
    stops.extend([["E", "East", "42.35", "-71.08", 0, "", "", "3"],
                  ["S", "South", "42.315", "-71.1", 0, "", "", "2"]])
    table("stops", "stop_id stop_name stop_lat stop_lon location_type parent_station platform_code vehicle_type", stops)
    table("stop_times", "trip_id arrival_time departure_time stop_id stop_sequence",
          [["TB", "08:00:00", "08:00:00", "M-used", 1], ["TB", "08:07:00", "08:07:00", "E", 2],
           ["TR", "09:00:00", "09:00:00", "G-used", 1], ["TR", "09:04:00", "09:04:00", "P-used", 2],
           ["TR", "09:08:00", "09:08:00", "S", 3]])
    with ZipFile(output, "x", ZIP_STORED) as z:
        for name, data in sorted(entries.items()):
            z.writestr(ZipInfo(name, (2026, 12, 28, 0, 0, 0)), data)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="New synthetic ZIP to create")
    build(parser.parse_args().output)
