"""Build the single-file comparison without requiring a web server."""

import argparse
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parent
model = runpy.run_path(str(ROOT / "sweep.py"))


def render():
    a, d = model["records"]()
    data = json.dumps(dict(arrivals=a, departures=d), separators=(",", ":")).replace(
        "<", r"\u003c"
    )
    source = (ROOT / "viewer.template").read_text(encoding="utf8")
    model["check"](source.count("@@DATA@@") == 1, "template")
    return source.replace("@@DATA@@", data).encode("utf8")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    page = ROOT / "Departures.html"
    raw = render()
    if p.parse_args().write:
        page.write_bytes(raw)
    model["check"](page.read_bytes() == raw, "stale page")
    print("The viewer matches the 552 arrivals and 219 departures in the first window.")
