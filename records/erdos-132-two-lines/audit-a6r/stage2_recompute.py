#!/usr/bin/env python3
"""
A6-R Stage II independent recomputation (reviewer's own script).
All distance work is exact integer arithmetic on SQUARED distances.
Sections:
  A. V14 finite instance: 106+106 aligned unit rows, squared height 105.
  B. V14 three lines: rows at heights 0, 2m, 4m, m = 2..40.
  C. V11 parallel construction small case: M = 15, n = 80 (even), n = 81 (odd).
  D. V12 intersecting construction small case: M = 15, n = 80.
  E. V04 (Lemma l:row) brute force over integer sets in [0, L], L <= 16.
  F. V10 random-divisor moment formulas checked exactly on small prime products.
"""
from itertools import combinations
from math import isqrt, log, ceil
from fractions import Fraction

def is_square(k):
    r = isqrt(k)
    return r * r == k

print("=" * 70)
print("A. V14 FINITE INSTANCE: 106 + 106 rows, squared height 105, n = 212")
print("=" * 70)
m = 106
H2 = 105
n = 2 * m
# squared-distance multiplicities
from collections import Counter
cnt = Counter()
# within-row pairs (two rows, identical): sq = (i-j)^2
for i in range(m):
    for j in range(i + 1, m):
        cnt[(i - j) ** 2] += 2  # two rows
# cross pairs: sq = (i-j)^2 + 105
for i in range(m):
    for j in range(m):
        cnt[(i - j) ** 2 + H2] += 1
total_pairs = sum(cnt.values())
print("total pairs:", total_pairs, " expected C(212,2) =", n * (n - 1) // 2)
distinct = len(cnt)
print("distinct distances D:", distinct)
# horizontal lengths: integers 1..105 (sq a perfect square <= 105^2, realized within row)
horiz_sq = {d * d for d in range(1, m)}
# cross squared values realized: (i-j)^2 + 105
cross_sq = {(i - j) ** 2 + H2 for i in range(m) for j in range(m)}
shared_sq = sorted(s for s in horiz_sq if s in cross_sq)
print("shared squared lengths (in both H and C):", shared_sq)
heavy = {}
rare_count = 0
for sq, mult in cnt.items():
    if mult > n:
        heavy[sq] = mult
    else:
        rare_count += 1
print("heavy squared lengths -> multiplicity:", heavy)
print("heavy length -> multiplicity mapping:")
for sq in sorted(heavy):
    assert is_square(sq)
    print(f"   length {isqrt(sq)} -> {heavy[sq]}")
print("rare distances R:", rare_count)
print("manuscript claims: shared 53,19,13,11; separate lists 105 and 106;",
      "211 - 2*4 = 203 rare")
print("check 211-2*4 =", 211 - 2 * 4, "; D =", distinct,
      "; |H| =", len([s for s in horiz_sq if s in cnt]),
      "; |C| =", len(cross_sq))

print()
print("=" * 70)
print("B. V14 THREE LINES: m points per row, heights 0, 2m, 4m; claim R = 3m - ceil(m/4)")
print("=" * 70)
all_ok = True
for mm in range(2, 41):
    npts = 3 * mm
    c = Counter()
    rows = [(i, h) for h in (0, 2 * mm, 4 * mm) for i in range(mm)]
    for (x1, y1), (x2, y2) in combinations(rows, 2):
        c[(x1 - x2) ** 2 + (y1 - y2) ** 2] += 1
    R = sum(1 for mult in c.values() if mult <= npts)
    claim = 3 * mm - ceil(mm / 4)
    ok = (R == claim)
    all_ok &= ok
    if mm <= 6 or not ok:
        print(f"  m={mm}: R computed={R}, claim={claim}, D={len(c)}, ok={ok}")
print("three-line formula holds for all m in 2..40:", all_ok)

print()
print("=" * 70)
print("C. V11 PARALLEL CONSTRUCTION: M = 15 (factor pairs (1,15),(3,5)), n = 80, 81")
print("=" * 70)
M = 15
pairs_ab = [(1, 15), (3, 5)]
for n in (80, 81):
    a_sz = n // 2          # floor(n/2)
    b_sz = n - a_sz        # ceil(n/2)
    A = list(range(a_sz))
    B = list(range(b_sz))
    q = b_sz - 1
    # squared distance multiplicities over the whole configuration
    c = Counter()
    for x1, x2 in combinations(A, 2):
        c[(x1 - x2) ** 2] += 1
    for x1, x2 in combinations(B, 2):
        c[(x1 - x2) ** 2] += 1
    for x in A:
        for y in B:
            c[(x - y) ** 2 + M] += 1
    H = {d * d for d in range(1, q + 1)}
    Cset = {(x - y) ** 2 + M for x in A for y in B}
    print(f" n={n}: |A|={a_sz}, |B|={b_sz}, q={q}, |H|={len(H)} (claim q={q}),"
          f" |C|={len(Cset)} (claim q+1={q + 1})")
    for (al, be) in pairs_ab:
        d = (al + be) // 2
        s = (be - al) // 2
        mult = c[d * d]
        formula = (n - 2 * d) + (n - 2 * s)
        print(f"   pair ({al},{be}): d={d}, s={s}, d^2-s^2={d*d - s*s},"
              f" mult(d) computed={mult}, formula (n-2d)+(n-2s)={formula},"
              f" heavy(>n)={mult > n}, match={mult == formula}")
    R = sum(1 for mult in c.values() if mult <= n)
    print(f"   rare count R={R}; bound check R <= n - 2*#pairs = {n - 2 * len(pairs_ab)}:"
          f" {R <= n - 2 * len(pairs_ab)}")

print()
print("=" * 70)
print("D. V12 INTERSECTING CONSTRUCTION: M = 15, n = 80 (m = 79 row + 1 pin)")
print("=" * 70)
n = 80
mm = n - 1
u = (mm - 1) // 2
row = list(range(mm))
c = Counter()
for x1, x2 in combinations(row, 2):
    c[(x1 - x2) ** 2] += 1
for x in row:
    c[(x - u) ** 2 + M] += 1
H = {d * d for d in range(1, mm)}
Cset = {(x - u) ** 2 + M for x in row}
inter = H & Cset
print(f" m={mm}, u={u}, |H|={len(H)} (claim m-1={mm - 1}),"
      f" |C|={len(Cset)} (claim 1+ceil((m-1)/2)={1 + ceil((mm - 1) / 2)})")
print(f" separate total={len(H) + len(Cset)} (claim 3n/2+O(1) = {3 * n // 2} + O(1))")
print(f" D = |H union C| = {len(H | Cset)}; |H cap C| = {len(inter)};"
      f" shared squared lengths: {sorted(inter)}")
print(f" factor-pair shared lengths present (16=4^2 via s=1, 64=8^2 via s=7):"
      f" {16 in inter and 64 in inter}")

print()
print("=" * 70)
print("E. V04 LEMMA l:row BRUTE FORCE: subsets of [0,L] containing 0 and L, L <= 16")
print("=" * 70)
violations = 0
tested_hyp = 0
for L in range(2, 17):
    interior = list(range(1, L))
    for mask in range(1 << len(interior)):
        S = [0] + [interior[i] for i in range(len(interior)) if mask >> i & 1] + [L]
        s = len(S)
        diffs = {x - y for x in S for y in S if x > y}
        d = len(diffs)
        q0 = 2 * d - (s - 1)
        if q0 < 3 * (s - 1) / 2:
            tested_hyp += 1
            # projected difference set in Z/LZ
            DS = {(x - y) % L for x in S for y in S}
            q = len(DS)
            # conclusion: q <= q0 and every point is a multiple of L/q mod L,
            # i.e. q*x == 0 (mod L); set then lies in AP {0, L/q, ..., L} (q+1 terms)
            ok = q <= q0 and all((q * x) % L == 0 for x in S)
            if not ok:
                violations += 1
                print("  VIOLATION:", S, "d=", d, "q0=", q0, "q=", q)
print(f" sets satisfying the strict hypothesis: {tested_hyp}; violations: {violations}")

print()
print("=" * 70)
print("F. V10 RANDOM DIVISOR MOMENTS: M = product of odd primes 3..p")
print("=" * 70)
def primes_upto(x):
    sieve = [True] * (x + 1)
    out = []
    for i in range(2, x + 1):
        if sieve[i]:
            out.append(i)
            for j in range(i * i, x + 1, i):
                sieve[j] = False
    return out
for pmax in (13, 19, 29):
    ps = [p for p in primes_upto(pmax) if p >= 3]
    r = len(ps)
    divs = [1]
    for p in ps:
        divs += [d * p for d in list(divs)]
    assert len(divs) == 2 ** r
    Mv = 1
    for p in ps:
        Mv *= p
    mean = sum(log(d) for d in divs) / len(divs)
    var = sum((log(d) - mean) ** 2 for d in divs) / len(divs)
    mean_f = 0.5 * log(Mv)
    var_f = 0.25 * sum(log(p) ** 2 for p in ps)
    print(f" p_r={pmax}, r={r}: E[log U] computed={mean:.12f} formula={mean_f:.12f}"
          f" diff={abs(mean - mean_f):.2e}; Var computed={var:.12f} formula={var_f:.12f}"
          f" diff={abs(var - var_f):.2e}")
print("done")
