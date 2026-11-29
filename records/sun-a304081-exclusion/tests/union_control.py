#!/usr/bin/env python3
"""Positive control for src/union_coverage.py (GPT audit condition C3).

Feeds the shipped union_cardinality() synthetic segment sets with
KNOWN overlaps and checks it reports overlap > 0 and the exact union,
verified independently by brute-force set enumeration:

  case 1: an exactly duplicated segment (same start, step, count)
          -> overlap must equal the segment's full count;
  case 2: a modulus-510,510 segment overlapped by a modulus-9,699,690
          segment in one of its 19 normalized classes, partially
          overlapping in index -> known nonzero overlap;
  case 3: two segments in disjoint normalized classes
          -> overlap must be exactly 0 (negative control).

A segment is (start_value, step, count): values start + i*step,
i in [0, count). Exit 0 iff every case matches the brute-force truth.
"""
import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "..", "src", "union_coverage.py")
spec = importlib.util.spec_from_file_location("union_coverage", SRC)
uc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(uc)

BIG = 9699690
SMALL = 510510


def brute(segments):
    s = set()
    total = 0
    for start, step, count in segments:
        total += count
        for i in range(count):
            s.add(start + i * step)
    return len(s), total - len(s)


def check(name, segments):
    u, overlap_classes = uc.union_cardinality(segments)
    seg_sum = sum(c for _, _, c in segments)
    overlap = seg_sum - u
    bu, boverlap = brute(segments)
    ok = (u == bu) and (overlap == boverlap)
    print(f"{name}: segments={segments}")
    print(f"  union_coverage.py: union={u} overlap={overlap} "
          f"overlap_classes={overlap_classes}")
    print(f"  brute force:       union={bu} overlap={boverlap}")
    print(f"  -> {'OK' if ok else 'MISMATCH'}")
    return ok


def main():
    ok = True
    # Case 1: exact duplicate of a 500-value segment.
    seg = (1200009554434, BIG, 500)
    ok &= check("case 1 (exact duplicate segment)", [seg, seg])
    # Case 2: a 510,510-step segment (300 values from a class start)
    # overlapped by a 9,699,690-step segment in one shared normalized
    # class. Splitting the small segment into its 19 subclasses, the
    # j=0 subclass holds the values first_small + a*9,699,690 for
    # a = 0..15 (300 = 19*15 + 15). A big segment starting at a=8 with
    # count 20 covers a = 8..27 of that class, so the overlap is
    # exactly a = 8..15 -> 8 values; expected union 300 + 20 - 8 = 312.
    r_small = 2706394 % SMALL
    first_small = 1200000000000 + ((r_small - 1200000000000) % SMALL)
    start_big = first_small + 8 * BIG
    ok &= check("case 2 (cross-modulus partial overlap)",
                [(first_small, SMALL, 300), (start_big, BIG, 20)])
    # Case 3: disjoint classes.
    ok &= check("case 3 (disjoint classes, negative control)",
                [(1200009554434, BIG, 500), (1200009554435, BIG, 500)])
    print("UNION CONTROL:", "PASSED" if ok else "FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
