"""Render the first trip at Neuenhagen gate 015 as an accessible static diagram."""

import argparse
from html import escape
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from sources import check  # noqa: E402
from viewer import data  # noqa: E402

OUT = HERE.parent / "StationWalk.svg"
KEY = "enter-000300817015-walk"


def render(info):
    chair, journeys = info[KEY]
    walk = journeys[0]
    length = sum(m for kind, m in walk["before"])
    staircase = [m for kind, m in walk["after"] if kind == "stairs"]
    check(
        not chair and walk["before"] == [["path", 161]] and staircase == [11, 11, 7],
        "example",
    )
    check(walk["enter"] and walk["gate"] == "000300817015", "gate")
    width = 1010
    start = 40
    units = (width - 2 * start) / length
    deep = "#103e3b"
    paper = "#f6faf8"
    ink = "#163935"
    green = "#aee2c8"
    amber = "#ffb867"
    white = "#ffffff"
    grey = "#e0e8eb"
    desc = "Then ".join(
        f"{'stairs' if k == 'stairs' else 'walk'} for {m} m. " for k, m in walk["after"]
    )
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} 390" width="{width}" height="390" role="img" aria-labelledby="title desc">',
        '<title id="title">One 161 m pathway contains three stair segments</title>',
        f'<desc id="desc">{escape(desc)}Both builds return the same train and walk time. Directions shown for a test network.</desc>',
    ]

    def box(x, y, w, h, fill):
        parts.append(
            f'<rect x="{x:.2f}" y="{y}" width="{w:.2f}" height="{h}" fill="{fill}"/>'
        )

    def text(x, y, value, size=19, weight=600, color=ink, anchor="start"):
        parts.append(
            f'<text x="{x:.2f}" y="{y}" font-family="Arial, Helvetica, sans-serif" font-size="{size}" font-weight="{weight}" fill="{color}" text-anchor="{anchor}">{escape(value)}</text>'
        )

    box(0, 0, width, 390, paper)
    box(0, 0, width, 77, deep)
    box(start, 20, 58, 37, "#cefa87")
    text(start + 29, 46, "S5", 23, 700, deep, "middle")
    text(start + 76, 47, "Neuenhagen   /   Entrance to platform", 27, 700, white)
    text(width - start, 45, "28 Dec 2026   ·   CET", 18, 500, white, "end")
    text(start, 116, "Original instructions", 22, 700)
    text(width - start, 116, "No station stair flags", 18, 500, ink, "end")
    box(start, 131, length * units, 46, grey)
    text(width / 2, 161, f"Pathway   {length} m", 20, 700, ink, "middle")
    text(start, 218, "With stair directions", 22, 700)
    text(
        width - start,
        218,
        f"{len(staircase)} stair segments   ·   {sum(staircase)} m of stairs",
        18,
        500,
        ink,
        "end",
    )
    pos = start
    for i, (kind, m) in enumerate(walk["after"]):
        w = m * units
        center = pos + w / 2
        is_stair = kind == "stairs"
        box(
            pos + (2 if i else 0),
            233,
            w - (2 if i else 0),
            46,
            amber if is_stair else green,
        )
        if is_stair:
            parts.append(
                f'<path transform="translate({center - 12:.2f} 244)" d="M1 24 H9 V16 H17 V8 H25 V0" fill="none" stroke="#703500" stroke-width="3" stroke-linejoin="round"/>'
            )
        else:
            text(center, 262, "Walk", 17, 600, deep, "middle")
        text(center, 305, f"{m} m", 17, 700, ink, "middle")
        pos += w
    box(0, 328, width, 62, deep)
    text(
        start,
        365,
        f"Same {walk['seconds']} s walk   ·   Same {walk['departure']} train",
        21,
        700,
        white,
    )
    text(
        width - start,
        364,
        "Test data   ·   Powered by VBB: www.vbb.de",
        16,
        500,
        white,
        "end",
    )
    parts.append("</svg>")
    return ("\n".join(parts) + "\n").encode("utf-8")


def verify():
    check(render(data()) == OUT.read_bytes(), "example diagram")
    print("The diagram matches the two instruction sequences.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, help="write a regenerated SVG to a new path")
    args = p.parse_args()
    if args.out:
        with args.out.open("xb") as f:
            f.write(render(data()))
    else:
        verify()
