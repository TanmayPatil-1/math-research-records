"""Cross-check the saved example's entire browser JSON export against the Python binding."""
import argparse
import json
from pathlib import Path
import sys
from google.transit import gtfs_realtime_pb2 as rt

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from railcheck import analyze


def check(export):
    content = json.loads(Path(export).read_bytes())
    ev = ROOT / "evidence"
    result = analyze(ev/"schedule.zip", sorted(ev.glob("*.pb")))
    src, rows = [], []
    for i, b in enumerate(result["bulletins"]):
        src.append({key:b[key] for key in ("file", "timestamp", "entities", "updates")})
        for r in b["rows"]:
            rows.append(dict(source=i, entity=r["entity"], trip=r["trip"], date=r["date"],
                             route=r["route"], sequence=r["sequence"], direct=r["direct"],
                             assigned=r["assigned"], missing=r["missing"],
                             tripStatus=rt.TripDescriptor.ScheduleRelationship.Value(r["trip_status"]),
                             stopStatus=rt.TripUpdate.StopTimeUpdate.ScheduleRelationship.Value(r["stop_status"]),
                             blank="" in (r["direct"], r["assigned"]),
                             conflict=r["outcome"] == "conflicting-ids"))
    expected = dict(stops=result["stops"], sources=src, updates=len(rows), rows=rows,
                    unresolved=sum(bool(r["missing"]) for r in rows), missing_ids=result["missing_ids"],
                    blanks=sum(r["blank"] for r in rows), assignments=sum(bool(r["assigned"]) for r in rows),
                    conflicts=sum(r["conflict"] for r in rows))
    for field, value in expected.items():
        if json.dumps(content.get(field), sort_keys=True) != json.dumps(value, sort_keys=True):
            raise ValueError("Export disagrees in " + field)
    print(f"PASS browser and Python agree on all {len(rows):,} rows and aggregate counts.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path, help="JSON saved with Export all JSON in the built-in example")
    check(parser.parse_args().export)
