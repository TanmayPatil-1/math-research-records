#!/usr/bin/env python3
"""Conj 3.16 follow-up: margin behaviour by n/m ratio band, sample m values.
Margin = #{prime p < n : q = floor((n-p)/m) is good under the Either reading
(q prime and (p_q - q + 1 prime or q^2 - 2 prime))}."""
import numpy as np

def sieve(n):
    is_p = bytearray(b"\x01") * (n + 1)
    is_p[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i:n + 1:i] = b"\x00" * ((n - i * i) // i + 1)
    return is_p

def mr_prime(n):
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
        else: return False
    return True

NMAX = 10 ** 6
is_p = sieve(NMAX)
primes = np.flatnonzero(is_p).astype(np.int64)
QMAX = NMAX // 41 + 2
goodE = np.zeros(QMAX + 1, dtype=bool)
for q in range(2, QMAX + 1):
    if is_p[q] and (is_p[primes[q - 1] - q + 1] or mr_prime(q * q - 2)):
        goodE[q] = True

def margins(m, N):
    diff = np.zeros(N + m + 2, dtype=np.int64)
    for q in np.flatnonzero(goodE[:(N - 2) // m + 1]):
        starts = primes[primes <= N - q * m] + q * m
        diff += np.bincount(starts, minlength=N + m + 2)
        diff -= np.bincount(starts + m, minlength=N + m + 2)
    return np.cumsum(diff[:N + 1])

for m, N in ((41, NMAX), (75, NMAX), (150, NMAX), (300, 300_000), (600, 300_000)):
    cnt = margins(m, N)
    ns = np.arange(2 * m + 2, N + 1)
    seg = cnt[2 * m + 2:]
    ratio = ns / m
    print(f"m={m}, N={N}: overall min={seg.min()} at n={ns[seg.argmin()]}")
    for lo_r, hi_r in ((2, 3), (3, 6), (6, 20), (20, 100), (100, 10**9)):
        band = seg[(ratio > lo_r) & (ratio <= hi_r)]
        if band.size:
            print(f"   n/m in ({lo_r},{hi_r}]: count={band.size} min={band.min()} "
                  f"mean={band.mean():.1f} frac<=5={float((band <= 5).mean()):.4f}")
