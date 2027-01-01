"""Check the transit experiments with local files only. No build or download is required."""

import argparse
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
sys.path[:0] = [str(ROOT), str(ROOT / "checks")]
import bundle  # noqa: E402
import arms  # noqa: E402
import combined  # noqa: E402
import defaults  # noqa: E402
import grid  # noqa: E402
import help_patch  # noqa: E402


def run(script, *opts):
    print("Checking", script.parent.name + "/" + script.name, flush=True)
    subprocess.run(
        [sys.executable, "-IB", script, *opts],
        cwd=script.parent,
        check=True,
    )


def check_kits(folder, core, args):
    copies = {}
    for kit, meta in bundle.KITS.items():
        copies[kit] = bundle.verify_folder(folder / kit, meta["manifest_sha256"])
    print("Five pinned kit manifests and their listed files agree.")
    for name, local, source in (
        ("BerlinLifts", "closures.patch", "patches/closures.patch"),
        ("LandingLevels", "landing.patch", "otp/patches/upstream.patch"),
        ("StairMode", "mode.patch", "patches/mode.patch"),
    ):
        bundle.require(
            copies[name][source] == core["patches/" + local], name + " routing diff"
        )
    print("All three individual routing patches match the standalone kits.")
    if (folder / "Start.html").exists() or (folder / "SHA256SUMS").is_file():
        items = bundle.verify_folder(folder)
        count = bundle.check_start(items)
        expected = {
            "Start.html": core["checks/Start.html.in"],
            "SHA256SUMS": items["SHA256SUMS"],
        }
        for name, files in {**copies, "TransitChecks": core}.items():
            expected.update({name + "/" + k: v for k, v in files.items()})
        bundle.require(items == expected, "unexpected or missing desk manifest entries")
        print("TransitDesk manifest and", count, "local start-page links agree.")
    stairs = folder / "StairMode"
    arms.verify(folder / "LandingLevels", args.arms)
    combined.compare(folder / "BerlinLifts", stairs, args.fresh)
    run(ROOT / "diagnostic/replay.py", "--stairs", stairs)
    if args.all:
        for name in bundle.KITS:
            script = "replay.py" if name == "BostonDirections" else "verify.py"
            run(folder / name / script)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--kits", type=Path, help="TransitDesk root or parent of five pinned folders"
    )
    p.add_argument(
        "--all",
        action="store_true",
        help="also run each kit's standard offline verifier",
    )
    p.add_argument(
        "--arms", type=Path, help="compare all 64 newly generated station outputs"
    )
    p.add_argument(
        "--fresh", type=Path, help="compare all 20 newly generated combined outputs"
    )
    args = p.parse_args()
    if not args.kits and (args.all or args.arms or args.fresh):
        p.error("--all, --arms and --fresh require --kits")
    core = bundle.verify_folder(ROOT)
    bundle.verify_folder(ROOT / "diagnostic")
    print("TransitChecks and diagnostic manifests agree with the listed files.")
    arms.recorded()
    help_patch.help_sources()
    help_patch.reports()
    defaults.verify()
    grid.verify()
    print("Matched the embedded 81-point grid across seven settings.")
    if args.kits:
        check_kits(args.kits.resolve(), core, args)
    else:
        print(
            "For the cross-kit replay, pass --kits with the extracted TransitDesk directory."
        )
    print("All requested offline checks passed.")


if __name__ == "__main__":
    main()
