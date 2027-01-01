"""Compare MobilityData GTFS Validator reports without collecting machine metadata."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
from zipfile import ZipFile
import csv
import io

ROOT = Path(__file__).resolve().parents[1]


def check(value, why):
    if not value:
        raise ValueError(why)


def clean(report):
    r = json.loads((report / "report.json").read_bytes())
    fields = ("validatorVersion", "countryCode", "dateForValidation", "counts")
    data = {k: r["summary"][k] for k in fields}
    data["notices"] = sorted(r["notices"], key=lambda n: n["code"])
    data["system"] = json.loads((report / "system_errors.json").read_bytes())["notices"]
    return data


def verify(reports=None):
    summary = json.loads((ROOT / "evidence/validator.json").read_bytes())
    for name, trips in [("connection", 2), ("platforms", 14)]:
        result = summary[name]
        n = result["counts"]
        check(
            result["validatorVersion"] == "9.0.1"
            and result["dateForValidation"] == "2026-12-28"
            and result["countryCode"] == "DE",
            name,
        )
        check(
            not result["system"]
            and all(v["severity"] in ("WARNING", "INFO") for v in result["notices"]),
            name,
        )
        checksums = summary["sha256"]
        path = ROOT / "fixture" / (name + ".gtfs.zip")
        check(checksums[path.name] == sha256(path.read_bytes()).hexdigest(), path.name)
        with ZipFile(path) as z:

            def table(key):
                return list(
                    csv.DictReader(
                        io.TextIOWrapper(
                            z.open(key + ".txt"), encoding="utf8", newline=""
                        )
                    )
                )

            check(
                not {"pathways.txt", "transfers.txt", "shapes.txt"}.intersection(
                    z.namelist()
                ),
                name,
            )
            check(
                len(table("trips")) == n["Trips"] == trips
                and len(table("stop_times")) == (4 if trips == 2 else 42),
                name,
            )
            check(
                len(table("routes")) == n["Routes"]
                and len(table("stops")) == n["Stops"],
                name,
            )
            for r in table("routes"):
                check(r["route_type"] in ("100", "109"), name)
        if reports is not None:
            check(result == clean(reports / name), name + " report changed")
        warnings = sum(
            v["totalNotices"] for v in result["notices"] if v["severity"] == "WARNING"
        )
        print(f"{name}: {trips} trips, 0 validator errors, {warnings} warnings.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--reports",
        type=Path,
        help="folder with connection and platforms report directories",
    )
    verify(parser.parse_args().reports)
