#!/usr/bin/env python3
"""Recompute the local auditor's JSON, optionally checking the original token list."""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from codebook import alignments, book, distance, strict_json


def canonical(data):
    # Retain type differences such as true versus 1 and 5.0 versus 5.
    return json.dumps(data, ensure_ascii=True, allow_nan=False, sort_keys=True, separators=(",", ":"))


def verify(report, source=None, alphabet=None):
    if type(report) is not dict or type(report.get("words")) is not list:
        raise ValueError("expected the object saved by audit.html")
    if not 2 <= len(report["words"]) <= 128:
        raise ValueError("expected 2 to 128 words")
    symbols = report.get("alphabet")
    words = book(report["words"], symbols)
    if source is not None and book(source, symbols) != words:
        raise ValueError("the token list differs from the supplied source")
    if alphabet is not None and alphabet != symbols:
        raise ValueError("the alphabet differs from the supplied one")
    table, conflicts, counts = [], [], Counter()
    for i, j in combinations(range(len(words)), 2):
        a, b = words[i], words[j]
        d = distance(a, b)
        if d != alignments(a, b):
            raise RuntimeError(f"distance methods disagree at indices {i} and {j}")
        table.append([i, j, d])
        counts[str(d)] += 1
        if d < 5:
            conflicts.append([i, j, d])
    table.sort(key=lambda row: (row[2], row[0], row[1]))
    expected = dict(alphabet=symbols, words=words, size=len(words), pairs=len(table),
                    minimum=table[0][-1], histogram=dict(counts), valid=not conflicts,
                    meets_21_target=not conflicts and len(words) >= 21,
                    conflicts=conflicts, pairTable=table, index_origin=0, required_distance=5,
                    metric="Levenshtein with unit insertions, deletions and substitutions",
                    checks=["prefix dynamic programming", "all equal-length survivor alignments"])
    if expected.keys() != report.keys():
        raise ValueError("missing or unexpected report fields")
    for key in expected:
        if canonical(report[key]) != canonical(expected[key]):
            raise ValueError(f"report does not reproduce field {key}")
    return {key: expected[key] for key in ("size", "pairs", "minimum", "valid", "meets_21_target")}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("report", type=Path)
    p.add_argument("--source", type=Path, help="original JSON array of words in the same order")
    p.add_argument("--alphabet", help="require this alphabet in the same order")
    p.add_argument("--require-target", action="store_true", help="require at least 21 separated words")
    args = p.parse_args()
    try:
        source = None
        if args.source is not None:
            source = strict_json(args.source)
            if type(source) is not list:
                raise ValueError("the source must be a JSON array")
        summary = verify(strict_json(args.report), source, args.alphabet)
    except (OSError, ValueError, RecursionError) as exc:
        print(f"Report rejected — {exc}", file=sys.stderr)
        return 2
    print(json.dumps(dict(summary, reproduced=True, source_checked=source is not None), sort_keys=True))
    return 0 if summary["meets_21_target" if args.require_target else "valid"] else 1


if __name__ == "__main__":
    sys.exit(main())
