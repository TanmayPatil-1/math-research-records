"""Check the station review kit offline. Optional agency and browser runs are documented in NOTE.md."""

from argparse import ArgumentParser
from base64 import b64encode
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
DEMO = ROOT / "fixtures/demo.zip"


def require(value, label):
    if not value:
        raise ValueError(label)


def manifest():
    path = ROOT / "SHA256SUMS"
    if not path.is_file():
        print(
            "No outer digest list in this working copy. Running the functional checks.",
            flush=True,
        )
        return
    lines = path.read_text(encoding="utf-8").splitlines()
    entries = {key: val for val, key in (row.split("  ", 1) for row in lines)}
    require(len(entries) == len(lines) and "verify.py" in entries, "manifest")
    for name, expected in entries.items():
        src = ROOT / name
        require(
            src.resolve().is_relative_to(ROOT)
            and not src.is_symlink()
            and sha256(src.read_bytes()).hexdigest() == expected,
            name,
        )
    print("Checked", len(entries), "file digests.", flush=True)


def call(*cmd, expected=0):
    run = subprocess.run(
        [sys.executable, "-IB", *cmd], cwd=ROOT, capture_output=True, timeout=300
    )
    require(
        run.returncode == expected,
        (cmd, run.returncode, run.stderr.decode(errors="replace")[-1000:]),
    )
    return run.stdout


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument(
        "--shell",
        action="store_true",
        help="test each of the 72 archives through the command line as well",
    )
    args = p.parse_args()
    manifest()
    source = (ROOT / "Review.html").read_bytes()
    require(
        source.count(b64encode(DEMO.read_bytes())) == 1,
        "the viewer must embed exactly the fixture tested",
    )
    require(b"connect-src 'none'" in source, "missing offline content policy")
    print("The browser sample is the checked demo ZIP.", flush=True)
    for script in ("examples", "matrix", "detours"):
        result = call(
            f"checks/{script}.py",
            *(["--shell"] if args.shell and script == "examples" else []),
        )
        print(result.decode("utf-8").strip(), flush=True)
    reference = (ROOT / "fixtures/demo.expected.json").read_bytes()
    require(call("station_review.py", DEMO) == reference, "demo CLI")
    with TemporaryDirectory() as folder:
        export = Path(folder) / "review.json"
        call("station_review.py", DEMO, "--output", export)
        require(export.read_bytes() == reference, "saved report")
        call("station_review.py", DEMO, "--output", export, expected=1)
        require(export.read_bytes() == reference, "write refusal")
    for reverse in (False, True):
        d = json.loads(
            call(
                "detour.py", DEMO, "--record", "2", *(["--reverse"] if reverse else [])
            )
        )
        require(
            (d["from_stop_id"], d["to_stop_id"])
            == (("002", "001") if reverse else ("001", "002")),
            "demo direction",
        )
        require(
            d["status"] == "found"
            and [k["pathway_id"] for k in d["links"]] == ["arcade-lift"],
            "demo detour",
        )
    print(
        "PASS. Run checks/browser.py for the browser and checks/field.py for the agency comparison."
    )


if __name__ == "__main__":
    main()
