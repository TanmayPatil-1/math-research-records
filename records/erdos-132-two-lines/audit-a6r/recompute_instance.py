#!/usr/bin/env python3
"""A6-R Stage I — deterministic recomputation of the finite instance in
"Rare distances on two lines" (two-lines-final.tex, paragraph "A finite instance").

Instance, per the manuscript (line 135): 106 points on each of two aligned
unit-spaced rows, squared height 105. Rows aligned and unit-spaced, so:
  row 1: (i, 0)        for i = 0..105
  row 2: (j, sqrt(105)) for j = 0..105
All work is in exact integer arithmetic on SQUARED distances:
  within-row pair: (i - i')^2
  cross-row pair:  (i - j)^2 + 105
Distinct squared distances are in bijection with distinct distances.
n = 212 points; a distance is RARE if its multiplicity is <= n = 212 and
HEAVY if its multiplicity is > 212 (manuscript's definitions).
No numbers are taken from any prose report; everything is computed here.
"""
from collections import Counter
from math import isqrt

H2 = 105          # squared height
ROW = 106         # points per row
N = 2 * ROW       # 212 points

counts = Counter()         # all pairs, by squared distance
within_counts = Counter()  # within-row pairs only
cross_counts = Counter()   # cross-row pairs only

# within-row pairs (both rows have identical within-row squared distances)
for row in range(2):
    for i in range(ROW):
        for j in range(i + 1, ROW):
            counts[(j - i) ** 2] += 1
            within_counts[(j - i) ** 2] += 1

# cross-row pairs
for i in range(ROW):
    for j in range(ROW):
        counts[(i - j) ** 2 + H2] += 1
        cross_counts[(i - j) ** 2 + H2] += 1

total_pairs = sum(counts.values())
distinct = len(counts)
rare = sum(1 for sq, m in counts.items() if m <= N)
heavy = {sq: m for sq, m in counts.items() if m > N}

print(f"points n = {N} (two rows of {ROW}), squared height = {H2}")
print(f"total unordered pairs = {total_pairs}  (expected 22366)")
print(f"distinct distances = {distinct}  (expected 207)")
print(f"rare distances (multiplicity <= {N}) = {rare}  (expected 203)")
print(f"heavy distances (multiplicity > {N}) = {len(heavy)}  (expected 4)")
print("heavy length -> multiplicity mapping (length = sqrt of squared distance):")
for sq in sorted(heavy):
    r = isqrt(sq)
    assert r * r == sq, f"heavy squared distance {sq} is not a perfect square"
    print(f"  {r} -> {heavy[sq]}   (squared distance {sq})")

print()
print("shared (cross-row realised, integer-length) pairs (d, s) with s^2 = d^2 - 105:")
for sq in sorted(heavy):
    d = isqrt(sq)
    s2 = d * d - H2
    s = isqrt(s2)
    assert s * s == s2
    # s is the horizontal offset: cross pairs at offset s contribute, and d must
    # also occur within-row for the length to be shared
    print(f"  d = {d}, s = {s}: s^2 = {s2} = {d}^2 - 105 = {d*d - H2}  exact: {s*s == d*d - H2}; "
          f"total multiplicity {counts[sq]} = within-row {within_counts[sq]} + cross-row {cross_counts[sq]} "
          f"(cross-row pairs have horizontal offset s = {s})")

print()
print("cross-checks against the manuscript's prose (line 135):")
print(f"  separate list sizes: within-row distinct = {ROW - 1} (105), "
      f"row+pin distinct = {len({(i - j) ** 2 + H2 for i in range(ROW) for j in range(ROW)})} (106)")
print(f"  rare via 211 - 2*4 = {211 - 2 * len(heavy)}  (manuscript's arithmetic; direct count above is authoritative)")
print(f"  max non-heavy multiplicity = {max(m for sq, m in counts.items() if m <= N)}")
