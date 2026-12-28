#!/usr/bin/env python3
"""Check an optimal deletion certificate against the original JSON array."""
import argparse
from itertools import combinations
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from codebook import book, strict_json


def require(condition, why):
    if not condition:
        raise ValueError(why)


def deletions(word):
    return [word, {"".join(s) for s in combinations(word, 6)},
            {"".join(s) for s in combinations(word, 5)}]


def conflict(a, b):
    # With equal lengths an alignment of cost <= 4 deletes 0, 1, or 2
    # symbols from each side. At 2 deletions no substitutions remain.
    if sum(x != y for x, y in zip(a[0], b[0])) <= 4:
        return True
    if not a[2].isdisjoint(b[2]):
        return True
    return any(sum(x != y for x, y in zip(u, v)) <= 2 for u in a[1] for v in b[1])


def verify(source, cert, symbols="0123"):
    require(type(source) is list and 1 <= len(source) <= 128, "wrong list size")
    words = book(source, symbols)
    required = {"format", "alphabet", "words", "minimum_required", "kept_indices",
                "removed_indices", "minimum_removals", "nodes", "proof"}
    require(type(cert) is dict and cert.keys() == required, "wrong certificate fields")
    require(cert["format"] == "macedon-repair-1" and cert["alphabet"] == symbols and
            cert["words"] == words, "source or alphabet mismatch")
    require(type(cert["minimum_required"]) is int and cert["minimum_required"] == 5,
            "wrong distance model")
    pool = set(range(len(words)))

    def indices(seq):
        require(type(seq) is list and all(type(i) is int and i in pool for i in seq),
                "invalid indices")
        require(seq == sorted(set(seq)), "indices must be distinct and ordered")
        return set(seq)

    kept, removed = indices(cert["kept_indices"]), indices(cert["removed_indices"])
    require(kept and removed == pool - kept, "kept and removed partition")
    require(type(cert["minimum_removals"]) is int and cert["minimum_removals"] == len(removed),
            "wrong removal count")
    forms = list(map(deletions, words))
    blocked = [set() for _ in words]
    for i, j in combinations(pool, 2):
        if conflict(forms[i], forms[j]):
            blocked[i].add(j)
            blocked[j].add(i)
    require(all(not (blocked[i] & kept) for i in kept), "kept pair is too close")
    count = 0

    def bound(p, k, tree):
        nonlocal count
        count += 1
        require(count <= 100000 and k >= 0, "budget exceeded or impossible bound")
        if tree is None:
            require(len(p) <= k, "unproved cardinality leaf")
            return
        require(type(tree) is dict, "unknown proof node")
        if set(tree) == {"groups"}:
            groups = tree["groups"]
            require(type(groups) is list and len(groups) <= k, "excess groups")
            seen = set()
            for group in groups:
                g = indices(group)
                require(g and g <= p and not seen & g, "invalid partition")
                require(all(j in blocked[i] for i, j in combinations(g, 2)), "compatible pair in group")
                seen.update(g)
            require(seen == p, "uncovered candidate")
            return
        require(set(tree) == {"pivot", "take", "skip"}, "missing branch")
        v = tree["pivot"]
        require(type(v) is int and v in p, "pivot outside pool")
        rest = p - {v}
        bound(rest - blocked[v], k-1, tree["take"])
        bound(rest, k, tree["skip"])

    bound(pool, len(kept), cert["proof"])
    require(type(cert["nodes"]) is int and cert["nodes"] == count, "wrong proof size")
    return {"verified": True, "input_size": len(words), "maximum_kept": len(kept),
            "minimum_removals": len(removed), "kept_words": [words[i] for i in sorted(kept)],
            "removed_indices": sorted(removed), "removed_words": [words[i] for i in sorted(removed)]}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("certificate", type=Path)
    p.add_argument("--alphabet", default="0123")
    p.add_argument("--extract", action="store_true", help="output just the verified kept list")
    args = p.parse_args()
    try:
        result = verify(strict_json(args.source), strict_json(args.certificate), args.alphabet)
    except (OSError, ValueError, RecursionError) as exc:
        print(f"Certificate rejected — {exc}", file=sys.stderr)
        return 2
    print(json.dumps(result["kept_words"] if args.extract else result, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
