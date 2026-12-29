"""Optionally check the public evidence against separate complete Fintraffic source files."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from zipfile import ZipFile

EV = Path(__file__).resolve().parent / "evidence"
KEEP = {"type", "commercialStop", "stationShortCode", "commercialTrack", "cancelled",
        "scheduledTime", "actualTime", "liveEstimateTime"}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def full_schedule(path, meta):
    original = sha256(path.read_bytes()).hexdigest()
    require(original == meta["archive"]["sha256"] == meta["schedule"]["sha256"],
            "This is not the exact recorded full schedule")
    with ZipFile(path) as src, ZipFile(EV/"schedule.zip") as excerpt:
        require(sorted(excerpt.namelist()) == sorted(meta["tables"]), "table list differs")
        for f, spec in meta["tables"].items():
            data = src.read(f)
            require(len(data) == spec["size"] and sha256(data).hexdigest() == spec["sha256"]
                    and data == excerpt.read(f), "table mismatch " + f)
    print("PASS whole schedule hash and all six extracted tables")


def history(folder, meta):
    subset = json.loads((EV/"history.json").read_bytes())
    checked = set()
    for train, spec in meta["history"].items():
        raw = (folder / ("history-" + train + ".json")).read_bytes()
        status = "original bytes" if sha256(raw).hexdigest() == spec["sha256"] else "different response"
        # The history can grow after capture. Check the identified versions in either case.
        versions = json.loads(raw)
        for eid, selected in subset.items():
            if str(selected["train"]) != train:
                continue
            match, = [h for h in versions if h["json"]["version"] == selected["version"]]
            info = match["json"]
            records = [{key:val for key,val in r.items() if key in KEEP}
                       for r in info["timeTableRows"] if r.get("commercialStop")]
            projection = dict(train=info["trainNumber"], date=info["departureDate"],
                              version=info["version"], fetched=match["id"]["fetchDate"], rows=records)
            require(projection == selected, "schedule or history projection differs at " + eid)
            checked.add(eid)
        print(f"PASS train {train} ({status})")
    require(checked == set(subset) and len(checked) == 9, "train version coverage")
    print("PASS all nine train versions and their commercial timetable rows")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("schedule", type=Path, help="Full original gtfs-passenger-stops.zip for 2026-12-29")
    parser.add_argument("--history", type=Path, help="Folder containing history-N.json for all six trains")
    args = parser.parse_args()
    metadata = json.loads((EV/"sources.json").read_bytes())
    full_schedule(args.schedule, metadata)
    if args.history:
        history(args.history, metadata)
