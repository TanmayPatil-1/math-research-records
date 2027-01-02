"""Inject single errors into in-memory copies of known walk responses and require rejection."""

from collections import Counter
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from compare import ARMS, FEEDS, STAIR, Model, compare, split, study  # noqa: E402
from live import inputs, require  # noqa: E402


def test(stairs):
    _, params, query = inputs(stairs)
    model = Model(stairs)
    data = compare(HERE / "evidence")
    counts = Counter()

    def reject(legs, enter, label):
        try:
            model.walk(legs, enter)
        except ValueError:
            counts[label] += 1
            return
        raise AssertionError("accepted " + label)

    def change(legs, enter, item, key, value, label):
        saved = item[key]
        item[key] = value
        try:
            reject(legs, enter, label)
        finally:
            item[key] = saved

    for key in params:
        for i, edge in enumerate(data["before"]["normal"][key]["edges"]):
            for j, leg in enumerate(edge["node"]["legs"]):
                if leg["mode"] != "WALK":
                    continue
                enter = j == 0
                legs = {
                    (a, f): data[a][f][key]["edges"][i]["node"]["legs"][j]
                    for a in ARMS
                    for f in FEEDS
                }
                _, _, markers, _ = model.walk(legs, enter)
                for feed in FEEDS:
                    _, _, steps = split(legs["after", feed], enter)
                    if not markers:
                        require(
                            steps and steps[0]["feature"] is None, "expected plain step"
                        )
                        change(legs, enter, steps[0], "feature", STAIR, "extra flag")
                        continue
                    for step in steps:
                        if step["feature"] != STAIR:
                            continue
                        for name, value, label in (
                            ("feature", None, "omitted flag"),
                            (
                                "feature",
                                dict(STAIR, verticalDirection="UP"),
                                "invented direction",
                            ),
                            ("distance", step["distance"] + 1, "wrong length"),
                            ("lat", step["lat"] + 0.001, "wrong position"),
                        ):
                            change(legs, enter, step, name, value, label)
                        if feed == "trace":
                            change(legs, enter, step, "streetName", "lost", "lost sign")
                if markers:
                    _, _, steps = split(legs["after", "normal"], enter)
                    k = next(k for k, s in enumerate(steps) if s["feature"] == STAIR)
                    if 0 < k < len(steps) - 1:
                        steps[k - 1]["distance"] += 1
                        steps[k + 1]["distance"] -= 1
                        try:
                            reject(legs, enter, "shifted offset with same total length")
                        finally:
                            steps[k - 1]["distance"] -= 1
                            steps[k + 1]["distance"] += 1
    require(
        counts
        == {
            "extra flag": 7404,
            "omitted flag": 792,
            "invented direction": 792,
            "wrong length": 792,
            "wrong position": 792,
            "lost sign": 396,
            "shifted offset with same total length": 40,
        },
        str(counts),
    )
    for field in ("duration", "generalizedCost", "trip", "legGeometry"):
        leg = data["after"]["normal"]["day-314853855"]["edges"][0]["node"]["legs"][0]
        old = leg[field]
        leg[field] = "changed"
        try:
            study(stairs, params, query, data)
        except ValueError as exc:
            require("non-step fields" in str(exc), str(exc))
        else:
            raise AssertionError("accepted changed " + field)
        finally:
            leg[field] = old
    print(
        f"Rejected all {sum(counts.values()):,} instruction errors and four changes to other leg fields."
    )


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--stairs", type=Path, required=True)
    test(parser.parse_args().stairs.resolve())
