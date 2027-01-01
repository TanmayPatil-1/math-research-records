"""Independent replay of both template selection rules given the Java street-search table.

No graph code here. Street searches, ordered edge equality and c1 come from
checks/Matrix.java. See the optional fresh-build recipe in NOTE.md.
"""

from collections import Counter, defaultdict
import csv
from functools import lru_cache
import itertools
import json
import lzma
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[1]
EVIDENCE = ROOT / "evidence"
IDS = tuple("F.PA" + str(i) for i in range(1, 7)) + ("F.A 9", "F.A 10")
PLATFORMS = tuple(range(1, 9)) + tuple(range(11, 17))
PROFILES = ("walk", "wheelchair")
KEYS = tuple(
    (p, a, b) for p in PROFILES for a, b in itertools.permutations(PLATFORMS, 2)
)


def check(ok, *message):
    if not ok:
        raise ValueError(message)


class PathInfo(NamedTuple):
    used: int
    seconds: int
    cost: int
    stairs: int
    escalators: int
    unnamed: int


@lru_cache(None)
def info(s):
    if s == "-":
        return None
    d = PathInfo(*map(int, s.split("/")))
    check(0 <= d.used < 256 and min(d[1:]) >= 0, s)
    return d


def names(mask):
    return [v for j, v in enumerate(IDS) if mask >> j & 1]


def opened(routes, mask):
    return next((r for r in routes if not r.used & mask), None)


def templates(arm):
    result = defaultdict(list)
    with (EVIDENCE / arm / "templates.csv").open(encoding="utf8", newline="") as f:
        rows = csv.reader(f)
        check(
            next(rows) == ["profile", "from", "to", "rank", "path"], "templates header"
        )
        for p, a, b, i, s in rows:
            ls = result[p, int(a), int(b)]
            check(len(ls) == int(i) and info(s) is not None, "rank", p, a, b, i)
            ls.append(info(s))
    check(set(result) == set(KEYS), arm, "missing platforms")
    return dict(result)


def matrix(arm, choices):
    result = {k: {} for k in KEYS}
    with lzma.open(
        EVIDENCE / arm / "matrix.csv.xz", "rt", encoding="utf8", newline=""
    ) as f:
        rows = csv.reader(f)
        check(
            next(rows)
            == ["profile", "from", "to", "mask", "stored", "fresh", "sameEdges"],
            "matrix header",
        )
        for p, a, b, c, u, v, s in rows:
            key = p, int(a), int(b)
            mask = int(c)
            check(mask in range(256) and mask not in result[key], key, c)
            stored, fresh = info(u), info(v)
            check(opened(choices[key], mask) == stored, "priority", key, c)
            check(fresh is None or not fresh.used & mask, "closed", key, c)
            # For a matching descriptor require the Java test also recorded the
            # same ordered edge sequence. No stored detour may be a false positive.
            check(
                s in ("0", "1") and int(s) == (stored == fresh), "edge mismatch", key, c
            )
            check(stored is None or stored == fresh, "wrong route", key, c)
            result[key][mask] = fresh
    for key, r in result.items():
        check(len(r) == 256, key)
    return result


def reconstruct(fresh, expanded):
    """Enumerate combinations of the known references, never of the path set."""
    best = fresh[0]
    known = set(names(best.used))
    blocked = []
    found = {}
    calls = []
    ranks = {}
    for k in range(1, 1 + len(IDS)):
        tasks = []
        for cut in itertools.combinations(sorted(known), k):
            mask = sum(1 << IDS.index(i) for i in cut)
            extra = bool(mask & ~best.used)
            if extra and (
                not expanded
                or opened([best, *found.values()], mask)
                or any(failure & mask == failure for failure in blocked)
            ):
                continue
            tasks.append((mask, k if extra else 0))
        for mask, rank in tasks:
            calls.append(mask)
            path = fresh[mask]
            if path is None:
                blocked.append(mask)
                continue
            known.update(names(path.used))
            key = path.used, path.seconds, path.cost
            if key in found:
                check(found[key] == path, "ambiguous equal-cost tie")
            found[key] = path
            ranks[key] = min(rank, ranks.get(key, rank))

    def order(key):
        used, seconds, cost = key
        return (ranks[key], cost, seconds, "[" + ", ".join(sorted(names(used))) + "]")

    return [best] + [found[k] for k in sorted(found, key=order)], calls, len(known)


def replay():
    ts = [templates(a) for a in ("before", "after")]
    fresh = matrix("before", ts[0])
    check(fresh == matrix("after", ts[1]), "fresh searches changed")
    summary = {}
    calls = [set(), set()]
    union = 0
    counts = Counter()
    directed = defaultdict(set)
    combinations = defaultdict(set)
    for key in KEYS:
        p, a, b = key
        f = fresh[key]
        old, new = (s[key] for s in ts)
        check(new[: len(old)] == old, "priority not preserved", key)
        for n, expected in enumerate((old, new)):
            predicted, requests, size = reconstruct(f, n)
            check(
                predicted == expected,
                "independent reconstruction",
                key,
                n,
                predicted,
                expected,
            )
            calls[n].update((p, a, m) for m in requests)
            union = max(union, size)
        for m, r in f.items():
            check(opened(new, m) == r, "incomplete", key, m)
            if not r:
                counts[p, "unavailable"] += 1
                # Every one-bit extension of an unavailable set must be unavailable.
                check(
                    all(f[m | 1 << i] is None for i in range(8)), "nonmonotone", key, m
                )
            elif opened(old, m):
                counts[p, "preserved"] += 1
            else:
                n = m.bit_count()
                check(n >= 2, "single-closure regression")
                counts[p, n] += 1
                directed[p, n].add((a, b))
                combinations[p, n].add(m)
                if p == "wheelchair":
                    check(
                        not (r.stairs or r.escalators or r.unnamed),
                        "inspect recovery",
                        key,
                        m,
                        r,
                    )
    for p in PROFILES:
        summary[p] = {
            "preserved": counts[p, "preserved"],
            "no_route": counts[p, "unavailable"],
            "recovered": sum(counts[p, n] for n in range(9)),
            "recoveries_by_closed_count": {
                str(n): dict(
                    rows=counts[p, n],
                    directions=len(directed[p, n]),
                    masks=len(combinations[p, n]),
                )
                for n in range(2, 9)
            },
            "all_recovered_directions": len(
                set.union(*(directed[p, n] for n in range(2, 9)))
            ),
        }
        check(summary[p]["recovered"] == (2464 if p == "wheelchair" else 3712), p)
    for n, arm in enumerate(("before", "after")):
        with_ids = sum(len(z) for z in ts[n].values() if z[0].used)
        check(len(calls[n]) == [189, 369][n] and with_ids == [539, 821][n], arm)
        stats = json.loads((EVIDENCE / arm / "build.json").read_bytes())
        check(
            stats
            == dict(
                edges=2979,
                vertices=1115,
                patterns=14,
                matches=14,
                stops=31,
                searches=len(calls[n]),
                templates=with_ids,
            ),
            arm,
            stats,
        )
        summary[arm] = {
            "paths": sum(map(len, ts[n].values())),
            "extra_searches": len(calls[n]),
            "searches_by_closed_count": dict(
                sorted(Counter(str(m.bit_count()) for _, _, m in calls[n]).items())
            ),
        }
    summary["max_distinct_ids_per_transfer"] = union
    summary["cases"] = len(KEYS) * 256
    return summary


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2, sort_keys=True))
