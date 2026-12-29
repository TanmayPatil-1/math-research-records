"""Check proposed changes by joining the official warning list to MBTA stops.

This implementation needs no imported functions from audit.py. It applies only
when the schedule has no location groups, so an eligible stop without a warning
is directly used. It checks the cross-mode screen using the stop-level extension.
"""
import csv
from io import TextIOWrapper
import json
from pathlib import Path
import sqlite3
from zipfile import ZipFile


def verify(archive, official_folder, candidate):
    read = lambda p: json.loads(p.read_text(encoding="utf-8"))
    notices = read(official_folder / "report.json")["notices"]
    group, = [row for row in notices if row["code"] == "stop_without_stop_time"]
    ids = [item["stopId"] for item in group["sampleNotices"]]
    if group["totalNotices"] != len(set(ids)) or len(ids) != len(set(ids)):
        raise ValueError("Truncated or repeated warning IDs")
    db = sqlite3.connect(":memory:")
    try:
        db.executescript("""
          CREATE TABLE warning(id TEXT PRIMARY KEY);
          CREATE TABLE point(id TEXT PRIMARY KEY, station TEXT, label TEXT, mode TEXT);
          CREATE INDEX families ON point(station);
        """)
        db.executemany("INSERT INTO warning VALUES(?)", ((i,) for i in ids))
        with ZipFile(archive) as z:
            if "location_group_stops.txt" in z.namelist():
                raise ValueError("SQL check assumes no location groups")
            with TextIOWrapper(z.open("stops.txt"), encoding="utf-8-sig", newline="") as f:
                for s in csv.DictReader(f):
                    if s["location_type"] in ("0", ""):
                        db.execute("INSERT INTO point VALUES(?,?,?,?)",
                                   tuple(s[k] for k in ["stop_id", "parent_station",
                                                        "platform_code", "vehicle_type"]))
        if db.execute("SELECT count(*) FROM warning JOIN point USING(id)").fetchone()[0] != len(ids):
            raise ValueError("A warning has no matching platform")
        # Require a direct, same-station sibling for broad. For narrow require an
        # uncoded one. Max over siblings tests whether at least one also matches mode.
        groups = db.execute("""
          SELECT p.id, p.station, p.mode,
                 max(CASE WHEN s.label='' THEN 1 ELSE 0 END) AS narrow,
                 max(CASE WHEN s.label='' AND s.mode=p.mode THEN 1 ELSE 0 END) AS matching,
                 max(CASE WHEN s.label='' AND s.mode='' THEN 1 ELSE 0 END) AS unknown
          FROM point p JOIN warning w ON w.id=p.id
          JOIN point s ON s.station=p.station AND s.id<>p.id
          LEFT JOIN warning w2 ON w2.id=s.id
          WHERE w2.id IS NULL AND p.station<>'' AND p.label<>''
          GROUP BY p.id, p.station, p.mode
        """).fetchall()
    finally:
        db.close()
    broad = {r[0] for r in groups}
    narrow = {r[0] for r in groups if r[3]}
    mismatch = {r[0] for r in groups if r[2] and r[3] and not r[4] and not r[5]}
    changed = candidate["changes"]
    expected = [
        {s["stop"] for s in changed},
        {s["stop"] for s in changed if s["uncoded_scheduled"]},
        {s["stop"] for s in changed if s["mode_mismatch"]},
    ]
    for label, left, right in zip(["broad", "narrow", "mode_mismatch"],
                                  [broad, narrow, mismatch], expected, strict=True):
        if left != right or len(left) != candidate["summary"][label]:
            raise ValueError(f"SQL disagreement in {label}: {sorted(left ^ right)}")
    return {"official": len(ids), "broad": len(broad), "narrow": len(narrow),
            "mode_mismatch": len(mismatch), "ids_match": True}


if __name__ == "__main__":
    import argparse
    args = argparse.ArgumentParser(description=__doc__)
    for arg in ["zip", "official", "details"]:
        args.add_argument(arg, type=Path)
    opt = args.parse_args()
    print(json.dumps(verify(opt.zip, opt.official, json.loads(opt.details.read_bytes())), sort_keys=True))
