#!/usr/bin/env python3
"""Find a largest subset of an input list with minimum unit edit distance five."""
import argparse
from itertools import combinations
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from codebook import book, distance, strict_json


class Limit(Exception):
    pass


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def solve(words, symbols="0123", limit=20000):
    if type(words) is not list or not 1 <= len(words) <= 128:
        raise ValueError("supply 1 to 128 distinct tokens")
    if type(limit) is not int or not 1 <= limit <= 100000:
        raise ValueError("the node limit must be between 1 and 100000")
    words = book(words, symbols)
    n = len(words)
    edges = [0]*n
    for i, j in combinations(range(n), 2):
        if distance(words[i], words[j]) >= 5:
            edges[i] |= 1 << j
            edges[j] |= 1 << i
    all_words = (1 << n) - 1

    # Obtain a lower bound by seeding the greedy clique with every token.
    best = []
    for start in range(n):
        p, chosen = edges[start], [start]
        while p:
            v = max(bits(p), key=lambda i: (edges[i] & p).bit_count())
            chosen.append(v)
            p &= edges[v]
        if len(chosen) > len(best):
            best = chosen

    def groups(p):
        # In each group every two tokens conflict, so at most one can stay.
        ordered = sorted(bits(p), key=lambda i: -(edges[i] & p).bit_count())
        classes = []
        for v in ordered:
            for j, mask in enumerate(classes):
                if not mask & edges[v]:
                    classes[j] |= 1 << v
                    break
            else:
                classes.append(1 << v)
        return classes

    count = 0

    def search(p, chosen):
        nonlocal count, best
        count += 1
        if count > limit:
            raise Limit("node budget reached, no optimum certified")
        if len(chosen) > len(best):
            best = chosen
        if p.bit_count() + len(chosen) <= len(best):
            return None
        partition = groups(p)
        if len(partition) + len(chosen) <= len(best):
            return {"groups": [list(bits(m)) for m in partition]}
        # The last color is the first one made redundant if its members go.
        v = min(bits(partition[-1]), key=lambda i: (edges[i] & p).bit_count())
        take = search(p & edges[v], chosen + [v])
        skip = search(p ^ (1 << v), chosen)
        return {"pivot": v, "take": take, "skip": skip}

    proof = search(all_words, [])
    return {"format": "macedon-repair-1", "alphabet": symbols, "words": words,
            "minimum_required": 5, "kept_indices": sorted(best),
            "removed_indices": sorted(set(range(n)) - set(best)),
            "minimum_removals": n-len(best), "nodes": count, "proof": proof}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path, help="JSON array of tokens in the desired order")
    p.add_argument("--alphabet", default="0123")
    p.add_argument("--nodes", type=int, default=20000)
    args = p.parse_args()
    try:
        result = solve(strict_json(args.source), args.alphabet, args.nodes)
    except Limit as exc:
        print(str(exc), file=sys.stderr)
        return 3
    except (OSError, ValueError, RecursionError) as exc:
        print(f"Invalid input — {exc}", file=sys.stderr)
        return 2
    print(json.dumps(result, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    sys.exit(main())
