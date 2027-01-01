"""A walk-through of the 09:02 request, with links between four sources of evidence."""

import csv
import io

from verify import (
    BUILDS,
    EVIDENCE,
    check,
    features,
    first,
    time_of,
    trace_walk,
    trip_id,
)

KEY = "access-chair-090200"


def table(plans, display, source):
    stream = io.StringIO(newline="")
    writer = csv.writer(stream, lineterminator="\n")
    writer.writerow(
        [
            "build",
            "station",
            "walk_start",
            "walk_end",
            "walk_s",
            "trip_id",
            "train_start",
            "train_end",
            "from_level",
            "from_name",
            "to_level",
            "to_name",
            "vertical_direction",
            "en",
            "fi",
            "sv",
            "separate_labelled_trace",
        ]
    )
    for arm in BUILDS:
        ordinary = first(plans["boston"][arm][KEY])
        labelled = first(plans["trace"][arm][KEY])
        train = ordinary[1]
        rendered = display[f"boston-{arm}-{KEY}.json"]
        for i, station in [(0, "Haymarket"), (2, "Jackson Square")]:
            leg = ordinary[i]
            rows = rendered[i // 2]
            labels = [" ".join(rows[lang]["defaultText"]) for lang in ("en", "fi", "sv")]
            lifts = features(leg, "ElevatorUse")
            lift = lifts[0] if lifts else {}
            origin, dest = (lift.get(k) or {} for k in ["from", "to"])
            writer.writerow(
                [
                    arm,
                    station,
                    time_of(leg, "start"),
                    time_of(leg, "end"),
                    int(leg["duration"]),
                    trip_id(train),
                    time_of(train, "start"),
                    time_of(train, "end"),
                    origin.get("level"),
                    origin.get("name"),
                    dest.get("level"),
                    dest.get("name"),
                    lift.get("verticalDirection"),
                    *labels,
                    " ".join(trace_walk(labelled, i, source)),
                ]
            )
    return stream.getvalue().encode()


def explain(plans, display, source, verbose):
    raw = table(plans, display, source)
    check(raw == (EVIDENCE / "0902.csv").read_bytes(), "09:02 walkthrough")
    if not verbose:
        return
    rows = list(csv.DictReader(io.StringIO(raw.decode())))
    print("\n09:02:00 EST · 31 Dec 2026 · wheelchair preference · first returned train")
    print("Local model only. Data provided by MassDOT. Map © OpenStreetMap contributors.")
    print("1. Compare the walks and scheduled departures")
    for start, end in zip(rows[::2], rows[1::2], strict=True):
        print(
            f"   {start['build']:8}  {start['walk_start']} + {start['walk_s']:>3} s"
            f"  →  {start['train_start']} train {start['trip_id']}"
            f"  →  {end['walk_end']} trip end"
        )
    print("2. Read each pair of default indoor rows, Haymarket then Jackson Square")
    for start, end in zip(rows[::2], rows[1::2], strict=True):
        print(f"   {start['build']:8}  {start['en'] or '(no elevator row)'}  |  {end['en']}")
    print("3. Identify links in the separate sign-labelled control")
    for row in (rows[0], rows[4]):
        print(f"   {row['build']:8}  {row['separate_labelled_trace']}")
    print("   Rows 020 and 030 each have stair_count = −19. Row 016 is an elevator.")
    print("4. Check the first train by hand")
    print(
        "   120 s to 09:04. The 42 s approach fits. The 196 s approach needs the 09:11 train."
    )
    print("   Subway boarding slack is 0 s. No transit transfer occurs on this trip.")
