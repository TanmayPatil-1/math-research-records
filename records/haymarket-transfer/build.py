"""Regenerate the single-file HTML demonstration from the checked projection."""

import argparse
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parent


def render():
    c = runpy.run_path(str(ROOT / "check.py"))
    d = json.loads(c["model"]["FILE"].read_bytes())
    expected = c["verify"](d)
    b = c["serialize"](expected)
    c["check"](b == c["FILE"].read_bytes(), "matrix changed")
    e = []
    for r in d["pathways"]:
        e.append(
            [
                r["from_stop_id"],
                r["to_stop_id"],
                r["facility_id"],
                int(r["wheelchair_traversal_time"]) if r["facility_id"] else 0,
                r["pathway_id"],
                r["record"],
            ]
        )
    cases = [
        [r["from_stop_id"], r["to_stop_id"], int(r["min_wheelchair_time"]), r["record"]]
        for r in d["transfers"]
    ]
    payload = json.dumps(
        {"arcs": e, "cases": cases, "csv": b.decode(), "devices": c["DEVICES"]},
        ensure_ascii=True,
        separators=(",", ":"),
    ).replace("<", "\\u003c")
    template = (ROOT / "viewer.template").read_text(encoding="utf-8")
    c["check"](template.count("@@INPUT@@") == 1, "missing data slot")
    return template.replace("@@INPUT@@", payload).encode("utf8")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    data = render()
    target = ROOT / "Haymarket.html"
    if args.write:
        target.write_bytes(data)
    if data != target.read_bytes():
        raise ValueError("outdated viewer")
    print("Offline reader matches the graph, transfers and all expected results.")
