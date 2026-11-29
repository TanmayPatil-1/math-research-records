#!/usr/bin/env python3
"""
Conjecture 3.16 (Sun, arXiv:1402.6641) -- bounded probe of the LARGE-m regime.

Exact statement (paper, p.13): Let m > 0 and n > 2m+1 be integers. If
m = 1 and 2 | n, or m = 3 and n not congruent 1 (mod 6), or m in {2,4,5,...},
then there is a prime p < n such that q = floor((n-p)/m) and
p_q - q + 1 (or q^2 - 2) are both prime.

OEIS disambiguation (Sun's own entries): A238134 reads the claim as
"q and p_q - q + 1 both prime" (Form A); A238701 as "q and q^2 - 2 both
prime" (Form B). We track margins under Form A, Form B, and the
disjunction (Either) separately. A zero under Either refutes every
reading; a zero under one form refutes the both-forms reading.

Sun verified m = 1..40, n = 2m+2..10^6 (Remark 3.16). This probe covers
m >= 41 (never verified at any n), via exact coverage counting:
for fixed m and good q, the n hit by a prime p are the intervals
[p + qm, p + qm + m - 1]; we accumulate witness counts with numpy
difference arrays (bincount), giving the exact margin #{valid p} per n.
"""
import numpy as np
import sys, time, json

def sieve(n):
    is_p = bytearray(b"\x01") * (n + 1)
    is_p[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if is_p[i]:
            step = i
            start = i * i
            is_p[start:n + 1:step] = b"\x00" * ((n - start) // step + 1)
    return is_p

def mr_prime(n):
    """Deterministic Miller-Rabin for n < 3.3e24 (Jaeschke set)."""
    if n < 2: return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0: return n == p
    d = n - 1; r = 0
    while d % 2 == 0: d //= 2; r += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0: continue
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1: break
        else:
            return False
    return True

NMAX = 10 ** 6
t0 = time.time()
is_p = sieve(NMAX)
primes = np.flatnonzero(is_p).astype(np.int64)  # primes[k-1] = p_k
print(f"sieve to {NMAX}: {len(primes)} primes, {time.time()-t0:.1f}s", flush=True)

# p_q for q up to pi(NMAX); we need q <= NMAX // 41
QMAX = NMAX // 41 + 2
pq = np.zeros(QMAX + 1, dtype=np.int64)
pq[1:len(primes) + 1] = primes[:QMAX] if len(primes) >= QMAX else primes
# good[q] tables
goodA = np.zeros(QMAX + 1, dtype=bool)
goodB = np.zeros(QMAX + 1, dtype=bool)
for q in range(2, QMAX + 1):
    if not is_p[q]:
        continue
    if is_p[pq[q] - q + 1]:
        goodA[q] = True
    if mr_prime(q * q - 2):
        goodB[q] = True
goodE = goodA | goodB
print(f"good q <= {QMAX}: A={goodA.sum()} B={goodB.sum()} Either={goodE.sum()} "
      f"(primes in range: {sum(1 for q in range(2, QMAX+1) if is_p[q])})", flush=True)

def margins_for_m(m, N, good):
    """Exact witness counts #{prime p < n : floor((n-p)/m) good} for n <= N."""
    diff = np.zeros(N + m + 2, dtype=np.int64)
    qmax = (N - 2) // m
    for q in np.flatnonzero(good[:qmax + 1]):
        # p prime, p <= N - q*m ; intervals [p+qm, p+qm+m-1]
        starts = primes[primes <= N - q * m] + q * m
        if starts.size == 0:
            continue
        diff += np.bincount(starts, minlength=N + m + 2)
        diff -= np.bincount(starts + m, minlength=N + m + 2)
    return np.cumsum(diff[:N + 1])

def run_tier(m_lo, m_hi, N, label):
    out = {}
    worst = []  # (margin, m, n, form)
    for m in range(m_lo, m_hi + 1):
        for form, good in (("A", goodA), ("B", goodB), ("E", goodE)):
            cnt = margins_for_m(m, N, good)
            lo = 2 * m + 2
            seg = cnt[lo:N + 1]
            mn = int(seg.min())
            n_at = lo + int(seg.argmin())
            zeros = int((seg == 0).sum())
            out.setdefault(form, []).append((m, mn, n_at, zeros))
            worst.append((mn, m, n_at, form, zeros))
        if m % 20 == 0:
            print(f"  [{label}] m={m} done {time.time()-t0:.0f}s", flush=True)
    return out, worst

results = {}
all_worst = []
# Tier 1: m = 41..150, full n to 10^6 (same n-ceiling as Sun, new m)
o, w = run_tier(41, 150, NMAX, "tier1")
results["tier1_m41_150_N1e6"] = o; all_worst += w
# Tier 2: m = 151..600, n to 3*10^5
o, w = run_tier(151, 600, 300_000, "tier2")
results["tier2_m151_600_N3e5"] = o; all_worst += w
# Tier 3: extreme strip: m = 601..5000, n in (2m+1, 3m+2] plus a margin window to 6m
for m in range(601, 5001):
    N = 6 * m
    for form, good in (("A", goodA), ("B", goodB), ("E", goodE)):
        cnt = margins_for_m(m, N, good)
        lo = 2 * m + 2
        seg = cnt[lo:N + 1]
        mn = int(seg.min()); n_at = lo + int(seg.argmin()); zeros = int((seg == 0).sum())
        results.setdefault("tier3_m601_5000_N6m", {}).setdefault(form, []).append((m, mn, n_at, zeros))
        all_worst.append((mn, m, n_at, form, zeros))
    if m % 1000 == 0:
        print(f"  [tier3] m={m} done {time.time()-t0:.0f}s", flush=True)

all_worst.sort()
print("\n=== smallest margins overall (margin, m, n, form, #zeros-in-m-row) ===")
for row in all_worst[:25]:
    print(row)
zero_rows = [r for r in all_worst if r[0] == 0]
print(f"\nrows with min-margin 0: {len(zero_rows)}")
for r in zero_rows[:50]:
    print("ZERO:", r)

with open("conj316_probe_results.json", "w") as f:
    json.dump({"results": {k: (v if not isinstance(v, dict) else v) for k, v in results.items()},
               "worst": all_worst[:200]}, f, indent=1, default=str)
print(f"total {time.time()-t0:.0f}s; saved conj316_probe_results.json")
