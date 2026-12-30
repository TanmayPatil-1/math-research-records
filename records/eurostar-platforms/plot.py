"""Build the figure from the assignment ledger. Run after check.py."""
from collections import defaultdict
import csv
from html import escape
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def draw():
    feeds = json.loads((ROOT/"evidence/sources.json").read_bytes())["eurostar"]["snapshots"]
    groups = defaultdict(list)
    with (ROOT/"evidence/assignments.csv").open(newline="") as f:
        for r in csv.DictReader(f):
            groups[r["trip_id"], r["sequence"]].append(r)
    records = []
    for (trip, seq), events in groups.items():
        if len(events) < 2:
            continue
        a, b = sorted(events, key=lambda x: len(x["samples"]) - len(x["samples"].lstrip(".")))
        split = a["samples"].find(".")
        delay = "D" in b["samples"]
        if (len(events) != 2 or a["scheduled_stop"] != "paris_nord" or
            a["samples"] != "N"*split + "."*(47-split) or
            b["samples"] != "."*split + ("D" if delay else "N")*(47-split)):
            raise ValueError("Figure assumes two contiguous runs at each visit")
        records.append((split, delay, trip, seq, a["assigned_stop_id"].split("_")[-1],
                        b["assigned_stop_id"].split("_")[-1]))
    if len(records) != 7:
        raise ValueError("visit count changed")
    w, h, x0, step = 1050, 535, 197, 14
    x1 = x0 + 47*step
    ink, soft, blue, pale = "#112d41", "#43596a", "#00695f", "#e1ebf1"
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}" role="img" aria-labelledby="title desc">',
           '<title id="title">Seven Paris-Nord visits with a change of assigned platform</title>',
           '<desc id="desc">Five visits always lacked timing predictions. Two included a delay only after the assigned ID changed. Six changes were first seen in the 09:33:15 UTC bulletin.</desc>',
           '<rect width="100%" height="100%" fill="#ffffff"/>',
           '<g font-family="DejaVu Sans, Arial, sans-serif">']

    def label(x, y, text, size=15, color=ink, bold=False, align="start"):
        out.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" '
                   f'font-weight="{700 if bold else 400}" text-anchor="{align}">{escape(text)}</text>')

    def box(x, y, width, height, color):
        out.append(f'<rect x="{x}" y="{y}" width="{width}" height="{height}" fill="{color}" rx="3"/>')

    label(28, 37, "Platform IDs changed for seven visits at Paris-Nord", 26, bold=True)
    label(28, 65, "Eurostar feed  /  29 Dec 2026  /  47 samples at five-minute intervals  /  UTC", 15, soft)
    for x, title in [(28,"TRIP ID"),(143,"SEQ."),(x0,"PLATFORM CODE IN EACH UPDATE"),(881,"TIMING FIELD")]:
        label(x, 107, title, 13, soft, True)
    for slot in (0, 14, 40, 46):
        x = x0 + slot*step + step//2
        align = "start" if slot == 0 else "end" if slot in (40, 46) else "middle"
        label(x, 140, feeds[slot]["header"][11:19], 13, soft, slot in (14,40), align)
        box(x-1, 145, 2, 9, soft)
    for n, (j, delay, trip, seq, before, after) in enumerate(sorted(records)):
        y = 157 + n*43
        label(28, y+22, trip, 15, ink, True)
        label(159, y+22, seq, 15, soft, align="middle")
        switch = x0+j*step
        box(x0, y, switch-x0-2, 33, pale)
        box(switch, y, x1-switch, 33, blue)
        for slot in range(47):
            x = x0+slot*step+step//2
            box(x-1, y+28, 2, 2, "#a5bbcc" if slot < j else "#92cfc5")
        label((x0+switch)//2, y+22, before, 16, ink, True, "middle")
        label((switch+x1)//2, y+22, after, 16, "#ffffff", True, "middle")
        label(881, y+22, "Delay after switch" if delay else "None", 14, ink if delay else soft, delay)
    box(28, 473, 20, 14, pale)
    label(56, 486, "Earlier ID", 14, soft)
    box(167, 473, 20, 14, blue)
    label(195, 486, "Later ID", 14, soft)
    label(303, 486, "Each dot marks one bulletin. All seven visits started with NO_DATA.", 14, soft)
    label(28, 516, "Source  /  Eurostar GTFS Realtime. These are published assignments. Actual train movements are unknown.", 13, soft)
    return "\n".join(out + ["</g>", "</svg>", ""])


if __name__ == "__main__":
    print(draw(), end="")
