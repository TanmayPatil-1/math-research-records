"""Screen all VBB pathways and check active trips at the strongest matched platforms."""
from collections import Counter
import csv
import io
from zipfile import ZipFile

from project import DAY, check, rows, services


def screen(zipped, candidates):
    selected = [r for r in candidates if r["flags"] == "1|1|1"]
    counter = Counter(row["platform"] for row in selected)
    with ZipFile(zipped) as z:
        running = services(z, DAY, "monday")
        trips = {r["trip_id"]: r["wheelchair_accessible"] for r in rows(z, "trips") if r["service_id"] in running}
        stations = {r["stop_id"]: r for r in rows(z, "stops") if r["stop_id"] in counter}
        check(stations.keys() == counter.keys(), "unknown regional platform")
        calls = {platform: Counter() for platform in counter}
        with z.open("stop_times.txt") as f, io.TextIOWrapper(f, encoding="utf-8-sig", newline="") as stream:
            reader = csv.reader(stream, strict=True)
            header = next(reader)
            i, j = header.index("stop_id"), header.index("trip_id")
            for record in reader:
                if record[i] in counter and record[j] in trips:
                    calls[record[i]][trips[record[j]] or "0"] += 1
    return [
        dict(service_day=DAY, station=stations[platform]["stop_name"], platform=platform,
             directions=counter[platform], calls=sum(counts.values()),
             affirmative_trip=counts["1"], unknown_trip=counts["0"], inaccessible_trip=counts["2"])
        for platform, counts in sorted(calls.items())
    ]
