"""The requested six-file synthetic example. No extension encodes a platform mode.

Rail is the case designer's intent. Both coded children are unscheduled. Only
the bus sibling's route_type can be derived from these six standard tables.
"""
from pathlib import Path
import csv
import io
import zipfile



def tables():
    return {
        "agency": [
            ("agency_id", "agency_name", "agency_url", "agency_timezone"),
            ("A1", "Test Transit", "https://example.org", "America/New_York"),
        ],
        "stops": [
            ("stop_id", "stop_name", "stop_lat", "stop_lon", "location_type",
             "parent_station", "platform_code"),
            ("STN_1", "Test Junction", "42.40000", "-71.05100", 1, "", ""),
            ("BUS_UNCODED", "Test Junction Busway", "42.40060", "-71.05100", 0, "STN_1", ""),
            ("RAIL_TRK_1", "Test Junction Track 1", "42.40000", "-71.05060", 0, "STN_1", 1),
            ("RAIL_TRK_2", "Test Junction Track 2", "42.40000", "-71.05140", 0, "STN_1", 2),
            ("BUS_TERM", "South Street", "42.39200", "-71.05100", 0, "", ""),
        ],
        "routes": [
            ("route_id", "agency_id", "route_short_name", "route_long_name", "route_type"),
            ("R_BUS", "A1", "B", "Test Junction to South Street", 3),
        ],
        "calendar": [
            ("service_id", "monday", "tuesday", "wednesday", "thursday", "friday",
             "saturday", "sunday", "start_date", "end_date"),
            ("SVC_1", 1, 1, 1, 1, 1, 1, 1, "20261201", "20270331"),
        ],
        "trips": [
            ("route_id", "service_id", "trip_id", "trip_headsign", "direction_id"),
            ("R_BUS", "SVC_1", "T_BUS_1", "South Street", 0),
        ],
        "stop_times": [
            ("trip_id", "arrival_time", "departure_time", "stop_id", "stop_sequence"),
            ("T_BUS_1", "08:00:00", "08:00:00", "BUS_UNCODED", 1),
            ("T_BUS_1", "08:05:00", "08:05:00", "BUS_TERM", 2),
        ],
    }


def pack(data, dest):
    with zipfile.ZipFile(dest, "w") as z:
        for name, rows in sorted(data.items()):
            buf = io.StringIO(newline="")
            csv.writer(buf, lineterminator="\r\n").writerows(rows)
            info = zipfile.ZipInfo(name + ".txt", (2026, 12, 1, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, buf.getvalue().encode(), compress_type=zipfile.ZIP_STORED)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    if args.destination.exists():
        parser.error("please give an unused output path")
    pack(tables(), args.destination)
