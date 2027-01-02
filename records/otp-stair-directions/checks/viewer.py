"""Derive the comparison viewer from the real and sign-labelled S5 responses."""

import csv
import gzip
from html.parser import HTMLParser
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
KIT = HERE.parent
EVIDENCE = KIT / "comparison/evidence"
sys.path.insert(0, str(HERE))
from sources import check  # noqa: E402


def data_file(arm, signs="normal"):
    return json.loads(
        gzip.decompress((EVIDENCE / f"{arm}-{signs}.json.gz").read_bytes())
    )


def breakdown(leg, enter):
    steps = leg["steps"]
    (index,) = [
        i
        for i, s in enumerate(steps)
        if (s["feature"] or {}).get("__typename") == "Entrance"
    ]
    info = steps[index]["feature"]
    street = steps[:index] if enter else steps[index + 1 :]
    section = steps[index:] if enter else steps[: index + 1]
    street_flags = sum(
        (s["feature"] or {}).get("__typename") == "StairsUse" for s in street
    )
    result = []
    for step in section:
        feature = step["feature"] or {}
        code = feature.get("__typename")
        d = int(step["distance"])
        check(d == step["distance"] and d >= 0, "station distance")
        if code == "Entrance":
            tag = "entry" if enter else "exit"
        elif code == "StairsUse":
            check(feature["verticalDirection"] == "UNKNOWN", "direction")
            tag = "stairs"
        else:
            check(code is None and step["streetName"] == "pathway", "station label")
            tag = "path"
        if d:
            result.append([tag, d])
    return info["entranceId"].removeprefix("1:"), street_flags, result


def make_case(before, after, trace):
    old, new, control = [x["node"]["legs"] for x in (before, after, trace)]
    modes = [x["mode"] for x in old]
    check(sorted(modes) == ["RAIL", "WALK"], "leg modes")
    index = modes.index("WALK")
    enter = index == 0
    walk = new[index]
    train = new[1 - index]
    check(old[1 - index] == train == control[1 - index], "train mismatch")
    properties = [
        {k: v for k, v in q[index].items() if k != "steps"} for q in (old, new, control)
    ]
    check(properties[0] == properties[1] == properties[2], "walk fields")
    gate, street, first = breakdown(old[index], enter)
    gate2, street2, second = breakdown(walk, enter)
    check((gate, street) == (gate2, street2), "outside feature")
    links = []
    for item in control[index]["steps"]:
        if item["streetName"].startswith("trace-"):
            tag = (item["feature"] or {}).get("__typename")
            check(tag in (None, "StairsUse"), "trace marker")
            links.append(
                [item["streetName"][6:], int(item["distance"]), int(tag == "StairsUse")]
            )
    check(
        sum(d for k, d in first)
        == sum(d for k, d in second)
        == sum(d for _, d, _ in links)
        > 0,
        "distance sum",
    )
    check(
        [d for t, d in second if t == "stairs"] == [d for _, d, s in links if s],
        "stair sequence",
    )
    return {
        "gate": gate,
        "enter": enter,
        "street": street,
        "before": first,
        "after": second,
        "links": links,
        "seconds": int(walk["duration"]),
        "cost": walk["generalizedCost"],
        "trip": train["trip"]["gtfsId"],
        "departure": train["start"]["scheduledTime"][11:19],
        "arrival": train["end"]["scheduledTime"][11:19],
    }


def data():
    before = data_file("before")
    after = data_file("after")
    labels = data_file("after", "trace")
    with (EVIDENCE / "changes.csv").open(encoding="utf-8", newline="") as f:
        index = {r["case"]: r for r in csv.DictReader(f)}
    check(
        len(index) == 186
        and set(index) == {k for k in before if before[k] != after[k]},
        "changed requests",
    )
    output = {}
    for key in [*sorted(index), "gate-chair"]:
        legs = [
            make_case(*triple)
            for triple in zip(
                *(x[key]["edges"] for x in (before, after, labels)), strict=True
            )
        ]
        check(len(legs) == 2, "journey count")
        left = legs[0]
        if key in index:
            row = index[key]
            check(
                row["station_links"].split("|") == [link[0] for link in left["links"]],
                "link IDs",
            )
            check(
                row["station_stairs"].split("|")
                == [link[0] for link in left["links"] if link[2]],
                "stair IDs",
            )
            check(
                row["entrance"] == left["gate"]
                and row["first_trip"] == left["trip"].removeprefix("1:"),
                "trip and gate",
            )
            chair = bool(int(row["wheelchair"]))
        else:
            chair = True
            check(all(x["before"] == x["after"] for x in legs), "control")
        output[key] = [chair, legs]
    check(
        sum(
            s for chair, legs in output.values() for x in legs for _, _, s in x["links"]
        )
        == 396,
        "new features",
    )
    return output


def encode():
    return json.dumps(
        data(), separators=(",", ":"), ensure_ascii=True, allow_nan=False
    ).translate({60: r"\u003c", 62: r"\u003e", 38: r"\u0026"})


class Contents(HTMLParser):
    def __init__(self):
        super().__init__()
        self.chunks = []
        self.active = False
        self.count = 0

    def handle_starttag(self, tag, attrs):
        if tag == "script" and dict(attrs).get("id") == "walks":
            check(dict(attrs).get("type") == "application/json", "script type")
            self.active = True
            self.count += 1

    def handle_endtag(self, tag):
        if tag == "script":
            self.active = False

    def handle_data(self, text):
        if self.active:
            self.chunks.append(text)


def verify():
    parser = Contents()
    parser.feed((KIT / "Viewer.html").read_text(encoding="utf-8"))
    parser.close()
    check(
        parser.count == 1 and not parser.active and "".join(parser.chunks) == encode(),
        "viewer payload",
    )
    print("Viewer matches both itineraries for every changed request and one control.")


if __name__ == "__main__":
    verify()
