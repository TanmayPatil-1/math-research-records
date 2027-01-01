"""Check or refresh the offline viewer's data using only the two published evidence tables."""

import argparse
import csv
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def rows(filename):
    with (ROOT / "evidence" / filename).open(encoding="utf-8") as fh:
        return list(csv.DictReader(fh))


def payload():
    names = ["station", "train_start", "en", "fi", "sv", "from_name", "to_name"]
    pairs = {key: [] for key in ("release", "patched", "signed", "both")}
    for row in rows("0902.csv"):
        pairs[row["build"]].append({key: row[key] for key in names})
    if any(
        [r["station"] for r in values] != ["Haymarket", "Jackson Square"]
        for values in pairs.values()
    ):
        raise ValueError("two station rows are required for each build")
    windows = {}
    for row in rows("window.csv"):
        windows.setdefault(row["build"], []).append(
            {k: v for k, v in row.items() if k not in {"build", "response_sha256"}}
        )
    for name, arm in windows.items():
        if len(arm) != 2 or sum(int(r["starts"]) for r in arm) != 301:
            raise ValueError(name)
    if windows["release"] != windows["patched"] or windows["signed"] != windows["both"]:
        raise ValueError("landing-only directions affected the timing comparison")
    body = {"pairs": pairs, "windows": {k: windows[k] for k in ("release", "signed")}}
    return json.dumps(
        body, ensure_ascii=False, sort_keys=True, separators=(",", ":")
    ).replace("<", "\\u003c")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--refresh",
        action="store_true",
        help="replace embedded data with the current tables",
    )
    args = parser.parse_args()
    path = ROOT / "Viewer.html"
    raw = path.read_text(encoding="utf-8")
    start = '<script type="application/json" id="data">'
    if raw.count(start) != 1:
        raise ValueError("data container")
    before, rest = raw.split(start)
    saved, end, after = rest.partition("</script>")
    if not end:
        raise ValueError("unterminated data")
    wanted = payload()
    if args.refresh:
        path.write_text(before + start + wanted + end + after, encoding="utf-8")
    elif wanted != saved:
        raise ValueError("the viewer does not match the evidence")
    print("PASS 8 instruction rows, 3 languages and all 301 timing choices per build")


if __name__ == "__main__":
    main()
