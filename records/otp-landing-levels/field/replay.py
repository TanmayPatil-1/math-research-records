"""Read-only check for elevator decisions in two real transit schedules. No downloads."""

import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path
import sys
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))  # Also support python -I.
import catalogue
import model
import results
import service
import traces
import validation
from service import check

DATA = HERE / "data"
EVIDENCE = HERE / "evidence"


def as_json(record):
    return (json.dumps(record, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode()


def as_csv(rows):
    fields = tuple(rows[0])
    return service.encode(fields, ([row[key] for key in fields] for row in rows))


def read_json(path):
    return json.loads(path.read_bytes())


def pinned(path, expected):
    check(path.stat().st_size == expected["bytes"], f"wrong file size {path}")
    h = sha256()
    with path.open("rb") as f:
        while piece := f.read(1024 * 1024):
            h.update(piece)
    check(h.hexdigest() == expected["sha256"], f"different source {path}")


def verify_files():
    for line in (HERE / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        check(sha256((HERE / name).read_bytes()).hexdigest() == digest, f"{name} differs")


def platforms(site):
    return {s for s in site.linked if site.kind(s) == "0"}


def edmonton_data():
    with ZipFile(DATA / "edmonton.zip") as archive:
        site = model.Site(archive)
    with ZipFile(DATA / "service.zip") as archive:
        projection = {n: archive.read(n) for n in archive.namelist()}
    calls = service.audit(projection, platforms(site))
    return site, projection, calls


def edmonton_outputs(site, calls):
    lifts = site.inventory()
    queries = list(model.comparisons(site, calls))
    stations = list(results.edmonton_stations(site, queries))
    report = {
        "station_groups": len(stations),
        "linked_locations": len(site.linked),
        "platforms": len(platforms(site)),
        "elevators": results.lift_counts(lifts),
        "experimental_stepFree_structure": results.edmonton_structure(site, lifts),
        "stairs": results.stairs(site),
        "queries": {
            mask: results.query_counts([r for r in queries if r["filter"] == mask])
            for mask in ("stepFree", "none")
        },
    }
    mapped = list(model.comparisons(site, calls, speed=1.0))
    report["mapped_1_m_per_s"] = {
        "stairs": results.stairs(site, speed=1.0),
        "queries": {
            mask: results.query_counts([r for r in mapped if r["filter"] == mask])
            for mask in ("stepFree", "none")
        },
    }
    return {
        "edmonton.json": as_json(report),
        "mapped_queries.csv": as_csv(mapped),
        "elevators.csv": as_csv(lifts),
        "queries.csv": as_csv(queries),
        "stations.csv": as_csv(stations),
        "service.csv": as_csv(calls),
    }


def external_archive(file, record, entry):
    pinned(file, record)
    catalogue.verify_zip(file, entry)
    with ZipFile(file) as archive:
        for name, expected in record["members"].items():
            check(catalogue.digest(archive.read(name)) == expected, f"member mismatch {name}")
        site = model.Site(archive)
        rail = "0" if entry["id"] == "mdb-714" else "1"
        projection = service.project(archive, platforms(site), rail)
    return site, projection


def sofia_outputs(site, calls):
    report = results.sofia(site, calls)
    mapped = results.sofia(site, calls, speed=1.0)
    report["mapped_1_m_per_s"] = {key: mapped[key] for key in ("queries", "stairs")}
    report["SU18_sensitivity"] = {}
    for speed in (1.0, 1.2, 1.25, 1.33):
        forward = model.walking(site, ("SU18", "SU_N8", "SU_N9"), speed=speed)
        back = model.walking(site, ("SU18", "SU_N9", "SU_N8"), speed=speed)
        check(forward == back, "asymmetric staircase")
        trial = model.Search(site, "experimental", "none", speed=speed)
        choices = ["SU18" in trial.best(u, v).links for u, v in (("SU_E1", "M8"), ("M8", "SU_E1"))]
        check(choices == [forward[1] < 516000] * 2, "experimental threshold")
        report["SU18_sensitivity"][str(speed)] = {
            "ms": forward[0], "weight_x1000": forward[1], "experimental_uses_stairs": choices[0],
        }
    return report


def verify_sofia(path, sources, entry, java_folder, report_folder):
    site, projection = external_archive(path, sources["sofia"], entry)
    calls = service.audit(projection, platforms(site))
    recomputed = sofia_outputs(site, calls)
    check(as_json(recomputed) == (EVIDENCE / "sofia.json").read_bytes(), "Sofia summary")
    if java_folder:
        for folder, speed in ((java_folder, 1.33), (java_folder / "mapped", 1.0)):
            if speed == 1.0 and not folder.is_dir():
                print("Mapped Sofia trace check skipped. Use the companion --mapped option.")
                continue
            for phase in model.PHASES:
                with (folder / f"{phase}_routes.csv").open(encoding="utf-8", newline="") as f:
                    traces.check_routes(site, phase, csv.DictReader(f, strict=True), "stationLocal", speed=speed)
                with (folder / f"{phase}_hops.csv").open(encoding="utf-8", newline="") as f:
                    traces.check_hops(site, phase, csv.DictReader(f, strict=True), "stationLocal")
            print(f"Sofia Java traces matched all three builds at {speed} m/s.")
    if report_folder:
        validate_report(report_folder, site, "sofia", sources)
    print("Sofia archive, service and all 566 directions matched the saved model results.")


def validate_report(folder, site, city, sources):
    observed = validation.normalize(folder, site, sources[city]["sha256"])
    recorded = read_json(EVIDENCE / "validation.json")[city]
    check(observed == recorded, f"{city} validator summary")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--edmonton", type=Path, help="original full Edmonton GTFS ZIP")
    parser.add_argument("--sofia", type=Path, help="original full Sofia GTFS ZIP")
    parser.add_argument("--catalogue", type=Path, help="original feeds_v2.csv")
    parser.add_argument("--screen", action="append", nargs=2, metavar=("ID", "ZIP"), default=[])
    parser.add_argument("--upstream", type=Path, help="companion Java review packet")
    parser.add_argument("--sofia-traces", type=Path, help="local Sofia-only Java trace directory")
    parser.add_argument("--edmonton-report", type=Path, help="Edmonton validator output directory")
    parser.add_argument("--sofia-report", type=Path, help="Sofia validator output directory")
    args = parser.parse_args()
    if (args.sofia_traces or args.sofia_report) and not args.sofia:
        parser.error("Sofia traces and reports need the original --sofia archive")

    verify_files()
    sources = read_json(DATA / "sources.json")
    entries = {r["id"]: r for r in sources["screen"]}
    with ZipFile(DATA / "catalogue.zip") as archive:
        flags = archive.read("flags.csv")
    check(catalogue.digest(flags) == sources["catalogue"]["flags"], "catalogue flag projection")
    summary = catalogue.screen(sources, flags)
    check(as_csv(summary) == (EVIDENCE / "screen.csv").read_bytes(), "catalogue selection")
    if args.catalogue:
        pinned(args.catalogue, sources["catalogue"])
        check(catalogue.project(args.catalogue.read_bytes()) == flags, "catalogue projection")
    for key, path in args.screen:
        check(key in entries, f"unrecognized screen ID {key}")
        catalogue.verify_zip(Path(path), entries[key])
        print(f"{key} station table checks passed.")
    print(f"Catalogue selection matched {len(entries)} listings. Other feeds need --screen to check rows.")

    site, projection, calls = edmonton_data()
    catalogue.verify_zip(DATA / "edmonton.zip", entries["mdb-714"])
    if args.upstream:
        attribution = read_json(DATA / "otp-traces.json")
        for name, digest in attribution["inputs"].items():
            payload = (args.upstream / name).read_bytes()
            check(sha256(payload).hexdigest() == digest, f"different companion input {name}")
    for name, relative, speed in (("otp-traces.zip", "", 1.33), ("mapped-traces.zip", "mapped", 1.0)):
        with ZipFile(DATA / name) as archive:
            traces.verify(site, archive, speed=speed)
            if args.upstream:
                source = args.upstream / "evidence" / relative
                for filename in traces.FILES:
                    raw = (source / filename).read_bytes()
                    check(traces.station_only(raw) == archive.read(filename), f"companion trace {filename}")
                traces.verify_controls(args.upstream, relative, speed)
                print(f"Companion harness, patches, controls and Edmonton projection matched at {speed} m/s.")
    for name, data in edmonton_outputs(site, calls).items():
        check((EVIDENCE / name).read_bytes() == data, f"Edmonton output {name}")
    if args.edmonton:
        _, remade = external_archive(args.edmonton, sources["edmonton"], entries["mdb-714"])
        check(remade == projection, "Edmonton service projection differs")
        print("Original Edmonton archive and extracted service projection matched.")
    if args.edmonton_report:
        validate_report(args.edmonton_report, site, "edmonton", sources)
    print("Edmonton matched 672 lift traces, 5,184 station searches and 4,056 GraphQL elevator features across three builds and two request settings.")

    if args.sofia:
        verify_sofia(args.sofia, sources, entries["mdb-2848"], args.sofia_traces, args.sofia_report)
    else:
        print("Sofia source replay skipped. Use --sofia with the pinned GTFS ZIP.")


if __name__ == "__main__":
    main()
