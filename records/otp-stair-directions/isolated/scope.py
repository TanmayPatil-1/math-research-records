"""Count GTFS stair records and directed links in three pinned LandingLevels inputs."""

import argparse
from collections import Counter
import csv
from hashlib import sha256
from io import TextIOWrapper
from pathlib import Path
from zipfile import ZipFile


SOURCES = {
    "VBB": (
        "otp/data/vbb-tables.zip",
        "2c676f52f54cd95b2abeb5b882de111ff3475f8fbf15444556e9a77f0d43829f",
    ),
    "MBTA": (
        "otp/data/mbta-stations.zip",
        "67db5b985ee95f58d76abd02556658e4b3f2561ae254211ea2a0b55a519abea3",
    ),
    "Edmonton": (
        "field/data/edmonton.zip",
        "3a53175467a37dee366d7013302c4d595c0354232f643e9983b7d1fcaf052100",
    ),
}
COLUMNS = (
    "records",
    "stairs",
    "blank",
    "up",
    "down",
    "unknown",
    "signs",
    "counted_escalators",
    "counted_elevators",
)
EXPECTED = {
    "VBB": (128462, 4458, 4458, 0, 0, 4458, 0, 0, 0),
    "MBTA": (9535, 910, 0, 455, 455, 0, 313, 0, 0),
    "Edmonton": (295, 92, 6, 86, 86, 12, 147, 47, 1),
}


def summary(rows):
    """Expand only mode-2 pathways into their permitted directions."""
    counts = Counter()
    for row in rows:
        counts["records"] += 1
        raw_count = row["stair_count"]
        n = int(raw_count or 0)
        mode = row["pathway_mode"]
        if mode != "2":
            if n:
                # The builder dispatches modes 4 and 5 to distinct types of edges.
                if mode not in ("4", "5"):
                    raise ValueError("Nonzero count on an ordinary nonstair pathway")
                counts[
                    "counted_escalators" if mode == "4" else "counted_elevators"
                ] += 1
            continue
        counts["stairs"] += 1
        counts["blank"] += not raw_count
        directions = [(n, "signposted_as")]
        if row["is_bidirectional"] == "1":
            directions.append((-n, "reversed_signposted_as"))
        for value, field in directions:
            counts["up" if value > 0 else "down" if value < 0 else "unknown"] += 1
            counts["signs"] += bool(row.get(field))
    return tuple(counts[k] for k in COLUMNS)


def run(landing):
    print("feed", *COLUMNS, sep=",")
    for feed, (name, digest) in SOURCES.items():
        path = landing / name
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError("Different source archive " + name)
        with ZipFile(path) as archive:
            with TextIOWrapper(
                archive.open("pathways.txt"), encoding="utf-8-sig", newline=""
            ) as f:
                result = summary(csv.DictReader(f))
        if result != EXPECTED[feed]:
            raise ValueError((feed, result))
        print(feed, *result, sep=",")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--landing", required=True, type=Path, help="Extracted LandingLevels folder"
    )
    run(parser.parse_args().landing)
