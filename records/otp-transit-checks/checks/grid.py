"""Rebuild the 81-point Neuenhagen grid from two local diagnostic files."""

import argparse
import csv
import gzip
from hashlib import sha256
from html.parser import HTMLParser
import io
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INPUTS = {
    "points.csv": "f9f12d5014b41d5bd4a4c9c8cb1da77bde4cc6a64e06e11db388637244f335b1",
    "replies.json.gz": "fbedda115e6fdd0d97e58d97cfb142046947c38ec784488465e73b301263b412",
}
GRIDS = {
    "default": "default",
    "window90": "window",
    "factor1": "factor",
    "budget90": "ninety",
    "budget6h": "wide",
    "walk": "walk",
}
# Null means unavailable. An absent feature alone cannot establish accessibility.
EMPTY = dict.fromkeys(
    ("s", "trip", "stairs", "stationStairs", "entrance", "cost", "error", "links")
)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def read(name):
    raw = (ROOT / "diagnostic/evidence" / name).read_bytes()
    require(sha256(raw).hexdigest() == INPUTS[name], "Different diagnostic " + name)
    return raw


def development(reply, row, condition):
    """Split stair features at entry. Only the CSV supplies inferred link IDs."""
    errors = reply["routingErrors"]
    if errors:
        require(
            not reply["edges"]
            and errors == [{"code": "NO_STOPS_IN_RANGE", "inputField": "FROM"}],
            "Unexpected routing error",
        )
        return dict(EMPTY, error=errors[0]["code"])

    walk, train = reply["edges"][0]["node"]["legs"]
    require((walk["mode"], train["mode"]) == ("WALK", "RAIL"), "Unexpected legs")
    features = [step["feature"] or {} for step in walk["steps"]]
    kinds = [f.get("__typename") for f in features]
    require(kinds.count("Entrance") == 1, "Expected one station entrance")
    index = kinds.index("Entrance")
    ids = row.get(condition + "_links")
    return dict(
        EMPTY,
        s=int(walk["duration"]),
        trip=train["trip"]["gtfsId"],
        stairs="StairsUse" in kinds[:index],
        stationStairs="StairsUse" in kinds[index:],
        entrance=features[index]["entranceId"].removeprefix("1:"),
        cost=walk["generalizedCost"],
        links=ids.split("|") if ids else None,
    )


def data():
    """Return rows south to north, west to east, preserving zero-padded GTFS IDs."""
    rows = list(csv.DictReader(io.StringIO(read("points.csv").decode("utf-8"))))
    replies = json.loads(gzip.decompress(read("replies.json.gz")))
    grid = {(n, e): f"{n:+d}{e:+d}" for n in range(-4, 5) for e in range(-4, 5)}
    require(len(rows) == len(grid), "Grid size")
    for name in GRIDS.values():
        require(set(replies[name]) == set(grid.values()), "Incomplete grid " + name)

    by_id = {r["case"]: r for r in rows}
    points = []
    for (n, e), key in grid.items():
        row = by_id["grid-" + key]
        point = dict(
            id=row["case"],
            row=n,
            col=e,
            lat=float(row["latitude"]),
            lon=float(row["longitude"]),
            entrance=row["entrance"],
        )
        require(
            point["lat"] == (52520860 + 20 * n) / 1_000_000
            and point["lon"] == (13699894 + 30 * e) / 1_000_000,
            "Unexpected grid coordinate " + key,
        )
        for condition, name in GRIDS.items():
            item = development(replies[name][key], row, condition)
            seconds = row[condition + "_s"]
            require(item["s"] == (int(seconds) if seconds else None), condition + key)
            point[condition] = item
        require(point["default"]["error"] == (row["origin_error"] or None), key)
        require(point["budget6h"]["entrance"] == point["entrance"], key)
        # The separate 2.10.0 archive is unnecessary. The table records only these
        # three fields, including the count strictly before the entrance.
        point["release"] = dict(
            EMPTY,
            s=int(row["release_s"]),
            trip=row["release_trip"],
            stairs=bool(int(row["release_stairs"])),
        )
        points.append(point)
    return {"points": points}


def encode():
    """Minified ASCII JSON safe inside an HTML script data block."""
    text = json.dumps(data(), separators=(",", ":"), ensure_ascii=True, allow_nan=False)
    return text.translate({60: r"\u003c", 62: r"\u003e", 38: r"\u0026"})


class PointBlock(HTMLParser):
    """Inspect the actual element, so commented or duplicate copies cannot pass."""

    def __init__(self):
        super().__init__()
        self.inside = False
        self.contents = None

    def handle_starttag(self, tag, attrs):
        fields = dict(attrs)
        if fields.get("id") == "points":
            require(self.contents is None, "Duplicate points element")
            require(
                tag == "script" and fields.get("type") == "application/json",
                "Expected a points JSON script",
            )
            self.contents = ""
            self.inside = True

    def handle_data(self, text):
        if self.inside:
            self.contents += text

    def handle_endtag(self, tag):
        if tag == "script":
            self.inside = False


def verify():
    page = PointBlock()
    page.feed((ROOT / "Access.html").read_bytes().decode("utf-8"))
    page.close()
    require(not page.inside and page.contents == encode(), "Access.html grid differs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dump", action="store_true", help="print the embedded JSON")
    if parser.parse_args().dump:
        print(encode())
    else:
        verify()
        print("Access.html matches 81 points across seven conditions.")
