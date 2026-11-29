#!/usr/bin/env python3
"""
A6-R Stage III — independent spot-checks (validator's own script, written
independently of stage2_recompute.py; different enumeration structure).
All distance work in exact integer arithmetic on SQUARED distances.

Checks:
  S1. V11 parallel construction, M = 15:
      n=80 -> mult(d=8)=130, mult(d=4)=150 ; n=81 -> 132, 152.
  S2. V12 intersecting construction, M = 15, n = 80 (m = 79, u = 39):
      |H| = 78, |C| = 40, |H cap C| = 2 (squared lengths 16 and 64).
  S3. V04 (Lemma l:row) brute force, L <= 16: count of integer sets
      S subset [0,L] with 0,L in S satisfying q0 < 3(s-1)/2, and the
      number of violations of the lemma's conclusion. Reviewer claims
      1,136 sets / 0 violations.
"""
from itertools import combinations
from collections import Counter

print("S1. V11 parallel construction, M = 15")
M = 15
for n in (80, 81):
    lo, hi = n // 2, n - n // 2          # floor(n/2), ceil(n/2)
    rowA = list(range(lo))
    rowB = list(range(hi))
    mult = Counter()
    for row in (rowA, rowB):             # within-row pairs
        for x, y in combinations(row, 2):
            mult[(y - x) ** 2] += 1
    for x in rowA:                       # cross-row pairs
        for y in rowB:
            mult[(x - y) ** 2 + M] += 1
    print(f"  n={n}: mult(d=8)={mult[64]} (claim "
          f"{130 if n == 80 else 132}), mult(d=4)={mult[16]} (claim "
          f"{150 if n == 80 else 152})")

print("S2. V12 intersecting construction, M = 15, n = 80")
n = 80
m = n - 1                                # 79 row points
u = (m - 1) // 2                         # 39
row = list(range(m))
H = {(y - x) ** 2 for x, y in combinations(row, 2)}
C = {(x - u) ** 2 + M for x in row}
print(f"  |H|={len(H)} (claim 78), |C|={len(C)} (claim 40), "
      f"|H cap C|={len(H & C)} (claim 2), shared squared={sorted(H & C)}")

print("S3. V04 brute force, subsets of [0,L] containing 0 and L, L <= 16")
total_hyp = 0
violations = 0
for L in range(2, 17):
    interior = list(range(1, L))
    for r in range(len(interior) + 1):
        for extra in combinations(interior, r):
            S = {0, L} | set(extra)
            s = len(S)
            posdiffs = {x - y for x in S for y in S if x > y}
            d = len(posdiffs)
            q0 = 2 * d - (s - 1)
            if q0 < 3 * (s - 1) / 2:
                total_hyp += 1
                DS = {(x - y) % L for x in S for y in S}
                q = len(DS)
                concl = q <= q0 and all((q * x) % L == 0 for x in S)
                if not concl:
                    violations += 1
                    print("  VIOLATION:", sorted(S), "q0=", q0, "q=", q)
print(f"  sets satisfying strict hypothesis: {total_hyp} (claim 1136); "
      f"violations: {violations} (claim 0)")
print("done")
