"""Verify the offline synthetic example or replay pinned MBTA schedules.

Supply the official validator JAR yourself to enable the external baseline check.
This script does not download or install software or data.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import audit
import example
import independent


def read(name):
    return json.loads((ROOT / name).read_bytes())


def tables(path, snapshot):
    with ZipFile(path) as z:
        for key, digest in snapshot["tables"].items():
            with z.open(key + ".txt") as f:
                audit.check(hashlib.file_digest(f, "sha256").hexdigest() == digest,
                            f"Changed table: {key}")


def run_official(jar, archive, date, output):
    subprocess.run(["java", "-XX:ActiveProcessorCount=2", "-Xmx5g", "-Duser.timezone=UTC",
                    "-jar", str(jar), "-svu", "-q", "-t", "2", "-c", "US", "-d", date,
                    "-i", str(archive), "-o", str(output)], timeout=900, check=True)


def replay(ident, archive, date, expected, official):
    report = audit.analyze(archive, official, date)
    observed = report["summary"]
    if official is not None:
        independent.verify(archive, official, report)
    match = expected.copy()
    if official is None:
        match["official_ids_match"] = None
    if observed != match:
        keys = [k for k in match if observed.get(k) != match[k]]
        raise ValueError(f"{ident} differs from the recorded result: {keys}")
    selected = {x["stop"] for x in report["changes"] if x["mode_mismatch"]}
    narrow = {x["stop"] for x in report["changes"] if x["uncoded_scheduled"]}
    broad = {x["stop"] for x in report["changes"]}
    if ident == "synthetic":
        audit.check((broad, narrow, selected) == ({"G-1", "M-1", "P-1"}, {"G-1", "M-1"}, {"M-1"}),
                    "Unexpected synthetic IDs")
    else:
        ids = set((ROOT / "mismatch-ids.txt").read_text(encoding="utf-8").split())
        audit.check(selected == ids, f"{ident} cross-mode IDs changed")
    print(f"{ident}  warnings={observed['warnings']}  broad={len(broad)}  "
          f"narrow={len(narrow)}  cross_mode={len(selected)}  "
          + ("official+SQL=match" if official is not None else "official+SQL=skipped"),
          flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jar", type=Path, help="Local validator 9.0.1 JAR with the pinned digest")
    parser.add_argument("--data", type=Path, help="Also check all four YYYYMMDD.zip files in this folder")
    parser.add_argument("--snapshot", choices=[r["id"] for r in read("sources.json")["snapshots"]],
                        help="Limit --data to one archived ZIP")
    opts = parser.parse_args()
    if opts.snapshot and not opts.data:
        parser.error("--snapshot requires --data")
    sources, expected = read("sources.json"), read("expected.json")
    if opts.jar:
        audit.check(audit.digest(opts.jar) == sources["jar"]["sha256"], "Wrong validator JAR")
    with tempfile.TemporaryDirectory(prefix="platform-check-") as tmp:
        folder = Path(tmp)
        synthetic = folder / "example.zip"
        example.build(synthetic)
        cases = [("synthetic", synthetic, "2026-12-28", None)]
        if opts.data:
            for snapshot in sources["snapshots"]:
                if opts.snapshot and snapshot["id"] != opts.snapshot:
                    continue
                archive = opts.data / (snapshot["id"]+".zip")
                cases.append((snapshot["id"], archive, snapshot["validation_date"], snapshot))
        for ident, archive, date, snapshot in cases:
            if snapshot:
                audit.check(audit.digest(archive) == snapshot["sha256"],
                            f"{ident} ZIP has changed. Use the pinned version or run audit.py separately.")
                tables(archive, snapshot)
            official = None
            if opts.jar:
                official = folder / ident
                run_official(opts.jar, archive, date, official)
            replay(ident, archive, date, expected[ident], official)
    print("PASS requested comparisons")


if __name__ == "__main__":
    main()
