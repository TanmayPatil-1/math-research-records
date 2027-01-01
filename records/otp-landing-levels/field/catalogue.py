"""A finite, offline screen of catalogue metadata and optional local GTFS files."""

import csv
from fractions import Fraction
from hashlib import sha256
import io
from zipfile import ZipFile

from service import check, encode


def digest(data):
    return {"bytes": len(data), "sha256": sha256(data).hexdigest()}


def rows(data):
    return csv.DictReader(io.StringIO(data.decode("utf-8-sig"), newline=""), strict=True)


def project(data):
    results = []
    for r in rows(data):
        if r["data_type"] != "gtfs":
            continue
        features = set(r["features"].split("|"))
        results.append((
            r["id"], r["status"], r["is_official"], int(r["urls.authentication_type"] == "0"),
            int("Levels" in features), int("Pathway Connections" in features),
        ))
    return encode(("id", "status", "official", "public_source", "levels", "connections"), results)


def selected(flags):
    return [
        row["id"] for row in rows(flags)
        if row["status"] == "active" and row["official"] == "True"
        and row["public_source"] == row["levels"] == row["connections"] == "1"
        and row["id"] != "mdb-437"  # MBTA was previously tested.
    ]


def count(tables):
    pathways = list(rows(tables["pathways.txt"]))
    lifts = [r for r in pathways if r["pathway_mode"].strip() == "5"]
    counts = {
        "pathways": len(pathways), "lift_rows": len(lifts), "untimed_rows": 0,
        "unresolved_rows": 0, "matches": 0, "generic_pairs": 0, "match_directions": 0,
    }
    if not lifts:
        return counts
    levels = {r["level_id"]: Fraction(r["level_index"]) for r in rows(tables["levels.txt"])}
    stops = {
        r["stop_id"]: (r.get("location_type", "").strip() or "0", levels.get(r.get("level_id")))
        for r in rows(tables["stops.txt"])
    }
    for p in lifts:
        missing = not p.get("traversal_time", "").strip()
        counts["untimed_rows"] += int(missing)
        ends = [stops.get(p[k], ("?", None)) for k in ("from_stop_id", "to_stop_id")]
        kinds, indices = zip(*ends)
        if None in indices:
            counts["unresolved_rows"] += 1
            continue
        if missing and "3" in kinds and abs(indices[0] - indices[1]) not in (0, 1):
            counts["matches"] += 1
            counts["generic_pairs"] += int(kinds == ("3", "3"))
            counts["match_directions"] += 1 + int(p["is_bidirectional"] == "1")
    return counts


def verify_zip(archive, entry):
    """Verify records against pinned *uncompressed* table digests. Never extract files."""
    required = entry["checked_tables"]
    tables = {}
    with ZipFile(archive) as z:
        for name, expected in required.items():
            check(z.namelist().count(name) == 1, "missing or ambiguous table " + name)
            check(z.getinfo(name).file_size == expected["bytes"], "wrong size " + name)
            data = z.read(name)
            check(digest(data) == expected, "table differs " + name)
            tables[name] = data
    check(count(tables) == entry["counts"], "screen counts differ")


def screen(sources, flags):
    entries = sources["screen"]
    check([r["id"] for r in entries] == selected(flags), "screen selection differs")
    return [
        {
            "id": r["id"], "country": r["country"], "provider": r["provider"],
            "start": r.get("feed_start_date", ""), "end": r.get("feed_end_date", ""),
            "schedule_tables_present": int(r["schedule_tables_present"]),
            **r["counts"], "observed": r["observation"], "source": r["url"],
        }
        for r in entries
    ]
