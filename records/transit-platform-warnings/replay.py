"""Rebuild the pinned schedule check. Run from an extracted checkout with Python 3.11+."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import check
from static import fetch


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--fetch", type=Path, metavar="DIR", help="Download the schedule and CLI into DIR, verify and stop")
    p.add_argument("--data", type=Path, metavar="DIR", help="Re-run the validator from verified local files in DIR")
    p.add_argument("--protobuf", action="store_true", help="Also use Protocol Buffers and SQLite, requires --data")
    a = p.parse_args()
    if a.fetch and (a.data or a.protobuf) or a.protobuf and not a.data:
        p.error("Use --fetch alone. Use --protobuf with --data.")
    inputs = check.json_file(ROOT / "evidence/sources.json")["schedule"]
    jar = check.json_file(ROOT / "static/sources.json")["jar"]
    if a.fetch:
        a.fetch.mkdir(parents=True, exist_ok=True)
        fetch.retrieve({"url": inputs["url"], "sha256": inputs["zip_sha256"]}, a.fetch / "20261221.zip")
        fetch.retrieve(jar, a.fetch / "validator.jar")
        return
    if not a.data:
        subprocess.run([sys.executable, "-IB", ROOT / "check.py"], check=True)
        return
    archive = (a.data / "20261221.zip").resolve()
    binary = (a.data / "validator.jar").resolve()
    check.require(digest(archive) == inputs["zip_sha256"], "Static archive changed")
    check.require(digest(binary) == jar["sha256"], "Wrong executable digest")
    with tempfile.TemporaryDirectory() as tmp:
        target = Path(tmp) / "report"
        subprocess.run(["java", "-XX:ActiveProcessorCount=2", "-Xmx5g", "-Duser.timezone=UTC",
                        "-jar", binary, "-svu", "-q", "-c", "US", "-d", inputs["validation_date"],
                        "-t", "2", "-i", archive, "-o", target], timeout=900, check=True)
        check.require(check.json_file(target / "system_errors.json")["notices"] == [], "System errors reported")
        official = check.json_file(target / "report.json")
        check.require(official["summary"]["validatorVersion"] == inputs["validator"] and
                      official["summary"]["dateForValidation"] == inputs["validation_date"], "CLI metadata mismatch")
        expected = check.json_file(ROOT / "evidence/warnings.json")
        check.require(check.warnings(expected) == check.warnings(official), "Different warning sets")
        print("PASS all official warning IDs", flush=True)
        subprocess.run([sys.executable, "-IB", ROOT / "check.py", "--schedule", archive], check=True)
    if a.protobuf:
        subprocess.run([sys.executable, "-IB", ROOT / "crosscheck.py", archive], check=True)


if __name__ == "__main__":
    main()
