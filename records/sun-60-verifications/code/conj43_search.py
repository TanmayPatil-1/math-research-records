"""Conjecture 4.3(i) (Sun): for n > 127 there is k < n-2 with p(k + phi(n-k)/2)
prime (p = partition function; the argument must be integral, so phi(n-k)
must be even). Sun verified n <= 25,000.

Approach: precompute phi (sieve), partition numbers p(m) exactly (pentagonal
DP), and primality of every p(m) (sympy isprime = Baillie-PSW + Miller-Rabin).
Then the per-n margin = #{valid k} is a table lookup. We record margins:
n with margin 0 beyond n=127 would be a counterexample; small margins mark
where the conjecture is tightest (targeted statistic, not a bare range claim).
Smoke range by default; raise NMAX to extend in later sessions (checkpoints:
partitions/primality tables are cached to conj43_tables.npz).
"""
import sys, time
import numpy as np
from sympy import isprime

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 2000   # verify n up to NMAX
MMAX = (3 * NMAX) // 2 + 10                              # partition args up to ~3n/2

def phi_sieve(n):
    phi = np.arange(n + 1, dtype=np.int64)
    for i in range(2, n + 1):
        if phi[i] == i:
            phi[i::i] -= phi[i::i] // i
    return phi

def partitions_upto(N):
    p = [0] * (N + 1); p[0] = 1
    for n in range(1, N + 1):
        s = 0; k = 1
        while True:
            g1 = k * (3 * k - 1) // 2; g2 = k * (3 * k + 1) // 2
            if g1 > n: break
            term = p[n - g1] + (p[n - g2] if g2 <= n else 0)
            s += term if k % 2 == 1 else -term
            k += 1
        p[n] = s
    return p

def main():
    t0 = time.time()
    phi = phi_sieve(NMAX)
    print(f"phi done {time.time()-t0:.1f}s", flush=True)
    parts = partitions_upto(MMAX)
    assert parts[:11] == [1,1,2,3,5,7,11,15,22,30,42]
    print(f"partitions to {MMAX} done {time.time()-t0:.1f}s; p({MMAX}) has {len(str(parts[MMAX]))} digits", flush=True)
    pprime = np.zeros(MMAX + 1, dtype=bool)
    for m in range(1, MMAX + 1):
        if parts[m] > 2 and isprime(parts[m]):
            pprime[m] = True
    print(f"primality of p(m) done {time.time()-t0:.1f}s; #prime partition values: {int(pprime.sum())}", flush=True)
    np.savez("conj43_tables.npz", phi=phi, pprime=pprime)
    fails, margins = [], []
    with open("conj43_margins.csv", "w") as mf:
        mf.write("n,margin\n")
        for n in range(128, NMAX + 1):
            ks = np.arange(1, n - 2, dtype=np.int64)
            ph = phi[n - ks]
            even = (ph % 2 == 0)
            m = ks + ph // 2
            ok = even & (m <= MMAX)
            cnt = int(np.count_nonzero(ok & pprime[np.minimum(m, MMAX)])) if ks.size else 0
            margins.append((n, cnt))
            mf.write(f"{n},{cnt}\n")
            if cnt == 0:
                fails.append(n)
    margins.sort(key=lambda t: t[1])
    print("FAILURES (margin 0, n in 128..%d): %s" % (NMAX, fails))
    print("smallest margins:", margins[:10])
    print(f"TOTAL {time.time()-t0:.1f}s")

if __name__ == "__main__":
    main()
