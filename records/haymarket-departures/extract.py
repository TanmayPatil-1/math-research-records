"""Select service, call and transfer records from the exact 21 December archive."""

import argparse
import csv
from hashlib import sha256
from io import StringIO, TextIOWrapper
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
PIN = "a21264e080294e9515cc8ef5a1953a3534eec7c5cae65d8843ea6f27c379efde"
DAY = "20261228"
STOPS = {"70024", "70203", "70204"}
PAIRS = {("70024", "70203"), ("70024", "70204"), ("70203", "70024"), ("70204", "70024")}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def tables(z, name):
    file = name + ".txt"
    require(z.namelist().count(file) == 1, file)
    with TextIOWrapper(z.open(file), encoding="utf-8-sig", newline="") as stream:
        rows = csv.reader(stream, strict=True)
        header = next(rows)
        require(len(set(header)) == len(header), file)
        for i, row in enumerate(rows, 2):
            require(len(row) == len(header), (file, i))
            yield i, dict(zip(header, row))


def csv_bytes(fields, rows):
    text = StringIO(newline="")
    w = csv.writer(text, lineterminator="\n")
    w.writerow(fields.split())
    w.writerows(rows)
    return text.getvalue().encode("utf-8")


def select(path):
    require(sha256(path.read_bytes()).hexdigest() == PIN, "schedule SHA-256")
    with ZipFile(path) as z:
        require("frequencies.txt" not in z.namelist(), "frequency service")
        require(
            {r["agency_timezone"] for _, r in tables(z, "agency")}
            == {"America/New_York"},
            "time zone",
        )
        services = set()
        for _, r in tables(z, "calendar"):
            if r["start_date"] <= DAY <= r["end_date"] and r["monday"] == "1":
                services.add(r["service_id"])
        changed = set()
        for _, r in tables(z, "calendar_dates"):
            if r["date"] == DAY:
                key = r["service_id"]
                require(
                    r["exception_type"] in {"1", "2"} and key not in changed,
                    "calendar exception",
                )
                changed.add(key)
                if r["exception_type"] == "1":
                    services.add(key)
                else:
                    services.discard(key)
        trips = {}
        for n, r in tables(z, "trips"):
            if r["service_id"] in services and r["wheelchair_accessible"] == "1":
                require(r["trip_id"] not in trips, "duplicate trip")
                trips[r["trip_id"]] = [n, r["route_id"], r["service_id"]]
        transfers = []
        for i, r in tables(z, "transfers"):
            u, v = r["from_stop_id"], r["to_stop_id"]
            if (u, v) in PAIRS:
                require(
                    r["transfer_type"] == "2"
                    and r["wheelchair_transfer"] == "1"
                    and not any(
                        r.get(k)
                        for k in (
                            "from_trip_id",
                            "to_trip_id",
                            "from_route_id",
                            "to_route_id",
                        )
                    ),
                    "special transfer rule",
                )
                transfers.append(
                    [
                        i,
                        u,
                        v,
                        r["min_transfer_time"],
                        r["min_walk_time"],
                        r["min_wheelchair_time"],
                        r["suggested_buffer_time"],
                    ]
                )
        require(len(transfers) == 4, "unexpected transfer count")
        calls = []
        for i, r in tables(z, "stop_times"):
            t, s = r["trip_id"], r["stop_id"]
            if s in STOPS and t in trips:
                calls.append(
                    [
                        i,
                        t,
                        *trips[t],
                        s,
                        r["stop_sequence"],
                        r["arrival_time"],
                        r["departure_time"],
                        r["drop_off_type"],
                        r["pickup_type"],
                        r["timepoint"],
                    ]
                )
        return {
            "calls.csv": csv_bytes(
                "record trip_id trip_record route_id service_id stop_id stop_sequence arrival_time departure_time drop_off_type pickup_type timepoint",
                calls,
            ),
            "transfers.csv": csv_bytes(
                "record from_stop_id to_stop_id min_transfer_time min_walk_time min_wheelchair_time suggested_buffer_time",
                transfers,
            ),
        }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("schedule", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for name, data in select(args.schedule).items():
        path = ROOT / "evidence" / name
        if args.write:
            path.write_bytes(data)
        require(data == path.read_bytes(), "extract differs " + name)
        print(name, len(data.splitlines()) - 1, "records match the pinned schedule.")
