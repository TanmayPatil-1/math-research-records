#!/usr/bin/env python3
"""Sanity checks for the A306477 (Sun 2-4-6-8) enumerator.

OEIS A306477: a(n) = #ways to write n as
  C(w+2,2) + C(x+3,4) + C(y+5,6) + C(z+7,8),  w,x,y,z >= 0
i.e. C(W,2)+C(X,4)+C(Y,6)+C(Z,8) with W>=2, X>=3, Y>=5, Z>=7.
Sun's conjecture form: C(w,2)+C(x,4)+C(y,6)+C(z,8), w,x,y,z >= 2.
The VALUE SETS per term are identical under both parameterizations:
  C(.,2): {1,3,6,10,...}   (min 1, no 0)
  C(.,4): {0,1,5,15,...}
  C(.,6): {0,1,7,28,...}
  C(.,8): {0,1,9,45,...}
so existence of a representation is the same question in both.
"""
from math import comb

def terms(k, mlo, nmax):
    out = []
    m = mlo
    while True:
        v = comb(m, k)
        if v > nmax: break
        out.append((m, v))
        m += 1
    return out

def count_a(n):
    """Count in the OEIS shifted parameterization (exact a(n))."""
    cnt = 0
    T2 = [v for _, v in terms(2, 2, n)]
    T4 = [v for _, v in terms(4, 3, n)]
    T6 = [v for _, v in terms(6, 5, n)]
    T8 = [v for _, v in terms(8, 7, n)]
    s8 = set(T8); s6 = set(T6)
    for a in T2:
        for b in T4:
            r = n - a - b
            if r < 0: break
            # need c + d = r, c in T6, d in T8
            for c in T6:
                if c > r: break
                if (r - c) in s8:
                    cnt += 1
    return cnt

OEIS = [1,3,4,4,3,3,5,6,5,5,8,8,6,4,6,10,10,8,6,6,6,10,9,6,6,7,7,6,8,10,
        10,7,4,7,7,9,13,12,9,6,5,6,11,12,12,13,10,9,8,9,11,15,12,8,8,10,
        14,11,7,8,12,9,8,9,10,11,13,8,5,9,10,13,14,12,8,7,6,12,14,14]

bad = []
for i, expect in enumerate(OEIS, start=1):
    got = count_a(i)
    if got != expect:
        bad.append((i, expect, got))
print(f"a(n) check n=1..{len(OEIS)}: {'ALL MATCH OEIS' if not bad else 'MISMATCHES: ' + str(bad)}")

# OEIS worked examples (existence + stated counts)
def reps(n):
    out = []
    T2 = terms(2, 2, n); T4 = terms(4, 2, n); T6 = terms(6, 2, n); T8 = terms(8, 2, n)
    s8 = {v: m for m, v in T8}
    for mw, a in T2:
        for mx, b in T4:
            for my, c in T6:
                r = n - a - b - c
                if r < 0: break
                if r in s8:
                    out.append((mw, mx, my, s8[r]))
    return out

for n, expect_count in [(1,1),(4655,2),(9590,2),(24935,2),(33845,2),(192080,2),(23343989,1)]:
    r = reps(n)
    ok = len(r) == expect_count
    print(f"n={n}: found {len(r)} reps (OEIS says {expect_count}) {'OK' if ok else 'MISMATCH'} e.g. {r[:2]}")
