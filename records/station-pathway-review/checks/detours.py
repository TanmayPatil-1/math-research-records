"""Compare the detour tool with simple-path enumeration on every directed four-node graph."""

from itertools import permutations
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from detour import Network, ReviewError  # noqa: E402


def require(value, message):
    if not value:
        raise AssertionError(message)


def prepare(path, paths, flag="1"):
    lines = [
        "pathway_id,from_stop_id,to_stop_id,pathway_mode,is_bidirectional,stair_count",
        f"review,A,B,2,{flag},",
        "escalator,A,B,4,1,",
        "known,A,B,2,1,-15",
    ]
    for i, (a, b, mode, direction) in enumerate(paths, 5):
        lines.append(f"p{i},{a},{b},{mode},{direction},")
    with ZipFile(path, "w") as z:
        z.writestr("stops.txt", "stop_id\nA\nB\nC\nD\n")
        z.writestr("pathways.txt", "\n".join(lines) + "\n")
    return Network(path)


def oracle(paths, source, target):
    """Enumerate simple paths with no graph data structures from the reader."""
    hops = {}
    for n, (a, b, mode, reverse) in enumerate(paths, 5):
        for u, v in [(a, b), (b, a)] if reverse == "1" else [(a, b)]:
            hops.setdefault(
                (u, v),
                {
                    "record": n,
                    "pathway_id": f"p{n}",
                    "from_stop_id": u,
                    "to_stop_id": v,
                    "pathway_mode": str(mode),
                },
            )
    if source == target:
        return []
    candidates = []
    middle = sorted(set("ABCD") - {source, target})
    for length in range(3):
        for route in permutations(middle, length):
            chain = (source, *route, target)
            links = [hops.get(edge) for edge in zip(chain, chain[1:])]
            if all(links):
                candidates.append(links)
        if candidates:
            return min(
                candidates, key=lambda route: tuple(edge["record"] for edge in route)
            )
    return None


def exercise(network, paths):
    for reverse, a, b in [(False, "A", "B"), (True, "B", "A")]:
        require(
            network.detour(2, reverse=reverse)
            == network.detour(2, reverse=reverse, target=b),
            "default target",
        )
        for target in "ABCD":
            expected = oracle(paths, a, target)
            got = network.detour(2, reverse=reverse, target=target)
            require(
                got
                == {
                    "record": 2,
                    "status": "none" if expected is None else "found",
                    "from_stop_id": a,
                    "to_stop_id": target,
                    "links": expected or [],
                },
                (paths, a, target, got, expected),
            )


def rejected(callback):
    try:
        callback()
    except ReviewError:
        return
    raise AssertionError("invalid query accepted")


def main():
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "links.zip"
        edges = list(permutations("ABCD", 2))
        for mask in range(1 << len(edges)):
            paths = [
                (a, b, (1, 3, 5, 6, 7)[i % 5], "0")
                for i, (a, b) in enumerate(edges)
                if mask >> i & 1
            ]
            exercise(prepare(path, paths), paths)
        # A later equal-length path has a smaller final record. The first link wins.
        for sample in (
            [
                ("D", "B", 1, "0"),
                ("C", "A", 3, "1"),
                ("A", "D", 5, "0"),
                ("B", "C", 7, "1"),
            ],
            [
                ("C", "A", 6, "1"),
                ("A", "C", 1, "0"),
                ("B", "C", 5, "1"),
                ("C", "C", 3, "1"),
            ],
        ):
            exercise(prepare(path, sample), sample)
        for bad in ("", "2", "01"):
            network = prepare(path, [("A", "B", 1, "0"), ("C", "D", 1, bad)])
            require(network.detour(2)["status"] == "unavailable", bad)
        network = prepare(path, [], "0")
        rejected(lambda: network.detour(2, reverse=True))
        rejected(lambda: network.detour(3))
        rejected(lambda: network.detour(4))
        rejected(lambda: network.detour(2, target="X"))
        rejected(lambda: network.detour(2, target=""))
    print(
        "4,096 directed graphs and 32,768 source/target queries agree with enumeration."
    )
    print(
        "Additional ties, reverse edges, duplicate endpoints, loops and unavailable directions passed."
    )


if __name__ == "__main__":
    main()
