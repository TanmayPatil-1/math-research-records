"""Recreate or verify the Haymarket projection from the named public schedule."""

import argparse
import csv
from collections import defaultdict
from datetime import date
from hashlib import sha256
from io import TextIOWrapper
import json
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
FILE = ROOT / "source" / "haymarket.json"
PIN = "a21264e080294e9515cc8ef5a1953a3534eec7c5cae65d8843ea6f27c379efde"
URL = "https://cdn.mbtace.com/archive/20261221.zip"
DAY = "20261228"
TRIPS = {"80072030": "70203", "79951565": "70024"}
ENDS = [("70024", "70203"), ("70024", "70204"), ("70203", "70024"), ("70204", "70024")]


def check(condition, message):
    if not condition:
        raise ValueError(message)


def records(z, table):
    name = table + ".txt"
    check(z.namelist().count(name) == 1, name)
    with TextIOWrapper(z.open(name), encoding="utf-8-sig", newline="") as f:
        reader = csv.reader(f, strict=True)
        header = next(reader)
        check(len(header) == len(set(header)), name)
        for i, row in enumerate(reader, 2):
            check(len(row) == len(header), (name, i))
            yield dict(record=i, **dict(zip(header, row)))


def keep(r, names):
    return {k: r[k] for k in ["record", *names.split()]}


def project(filename):
    check(
        sha256(filename.read_bytes()).hexdigest() == PIN,
        "The schedule must match the 21 December 2026 archive.",
    )
    with ZipFile(filename) as z:
        incident = defaultdict(set)
        links = []
        for r in records(z, "pathways"):
            check(r["is_bidirectional"] == "0", "Undeclared reverse link")
            if r["pathway_mode"] not in ["1", "5", "6", "7"]:
                continue
            a, b = r["from_stop_id"], r["to_stop_id"]
            incident[a].add(b)
            incident[b].add(a)
            links.append(
                keep(
                    r,
                    "pathway_id from_stop_id to_stop_id pathway_mode facility_id is_bidirectional traversal_time wheelchair_traversal_time",
                )
            )
        component = {"70024"}
        pending = list(component)
        while pending:
            add = incident[pending.pop()] - component
            pending.extend(add)
            component.update(add)
        check(
            all(
                (r["from_stop_id"] in component) == (r["to_stop_id"] in component)
                for r in links
            ),
            "component boundary",
        )
        links = sorted(
            (r for r in links if r["from_stop_id"] in component),
            key=lambda r: r["pathway_id"],
        )
        stops = sorted(
            [
                keep(
                    r,
                    "stop_id stop_name platform_name parent_station location_type wheelchair_boarding",
                )
                for r in records(z, "stops")
                if r["stop_id"] in component
            ],
            key=lambda r: r["stop_id"],
        )
        check([s["stop_id"] for s in stops] == sorted(component), "node coverage")
        transfers = [
            keep(
                r,
                "from_stop_id to_stop_id transfer_type wheelchair_transfer min_wheelchair_time suggested_buffer_time from_trip_id to_trip_id",
            )
            for r in records(z, "transfers")
            if (r["from_stop_id"], r["to_stop_id"]) in ENDS
        ]
        check(
            len(transfers)
            == len(ENDS)
            == len({(r["from_stop_id"], r["to_stop_id"]) for r in transfers}),
            "not one transfer per pair",
        )
        trips = [
            keep(r, "trip_id service_id route_id wheelchair_accessible")
            for r in records(z, "trips")
            if r["trip_id"] in TRIPS
        ]
        services = {r["service_id"] for r in trips}
        weekday = date.fromisoformat(DAY).strftime("%w")
        check(weekday == "1", "service weekday")
        calendars = [
            keep(r, "service_id monday start_date end_date")
            for r in records(z, "calendar")
            if r["service_id"] in services
        ]
        exceptions = [
            keep(r, "service_id date exception_type")
            for r in records(z, "calendar_dates")
            if r["service_id"] in services and r["date"] == DAY
        ]
        calls = [
            keep(
                r,
                "trip_id stop_id stop_sequence arrival_time departure_time pickup_type drop_off_type timepoint",
            )
            for r in records(z, "stop_times")
            if TRIPS.get(r["trip_id"]) == r["stop_id"]
        ]
    return {
        "credit": "Data provided by MassDOT",
        "archive": URL,
        "sha256": PIN,
        "service_date": DAY,
        "stops": stops,
        "pathways": links,
        "transfers": transfers,
        "trips": trips,
        "calendar": calendars,
        "calendar_dates": exceptions,
        "stop_times": calls,
    }


def canonical(data):
    return (json.dumps(data, ensure_ascii=False, indent=2) + "\n").encode()


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("schedule", type=Path)
    ap.add_argument(
        "--write",
        action="store_true",
        help="Replace source/haymarket.json after checking the archive hash.",
    )
    a = ap.parse_args()
    raw = canonical(project(a.schedule))
    if a.write:
        FILE.write_bytes(raw)
    check(FILE.read_bytes() == raw, "projection differs")
    print(
        "Verified the complete retained component, four transfers and the two scheduled calls against the pinned ZIP."
    )
