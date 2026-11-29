#!/usr/bin/env python3
"""Independent cross-check (different implementation from check.c):
numpy-vectorized scan. For every (v8, v6) pair, form R1 = N - v8 - v6 and
test ALL v4 at once as a vector: R2 = R1 - V4; R2 is a valid triangular
number C(w,2), w>=2, iff 8*R2+1 is an odd perfect square.
Uses float64 sqrt + exact integer correction (values < 2^53, safe).
"""
import numpy as np
from math import comb

N = 896315812331399

def values(k, vmax):
    out, m, prev = [], 2, None
    while True:
        v = comb(m, k)
        if v > vmax and m > k: break
        if v != prev: out.append(v); prev = v
        m += 1
    return np.array(out, dtype=np.int64)

V8 = values(8, N - 1); V6 = values(6, N - 1); V4 = values(4, N - 1)
print(f"|V8|={len(V8)} |V6|={len(V6)} |V4|={len(V4)}")

pairs = 0; hits = 0
for v8 in V8:
    for v6 in V6:
        s = int(v8) + int(v6)
        if s > N - 1: break
        R1 = N - s
        R2 = R1 - V4
        R2 = R2[R2 >= 1]
        pairs += 1
        if R2.size == 0: continue
        x = 8 * R2 + 1
        r = np.sqrt(x.astype(np.float64)).astype(np.int64)
        # exact integer correction of the float sqrt
        r = np.where((r + 1) * (r + 1) <= x, r + 1, r)
        r = np.where(r * r > x, r - 1, r)
        r = np.where((r + 1) * (r + 1) <= x, r + 1, r)
        r = np.where(r * r > x, r - 1, r)
        good = (r * r == x) & ((r + 1) // 2 >= 2)
        if good.any():
            hits += int(good.sum())
            idx = np.nonzero(good)[0]
            for i in idx:
                w = (int(r[i]) + 1) // 2
                print(f"HIT: v8={v8} v6={v6} v4={V4[V4 <= R1-1][i] if False else ''} R2={R2[i]} w={w}")
print(f"pairs tested: {pairs}")
print(f"representations found: {hits}")
print("VERDICT:", "REFUTED" if hits else "CONFIRMED (no representation; a(n)=0)")
