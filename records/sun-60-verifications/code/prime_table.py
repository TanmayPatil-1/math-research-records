"""Segmented sieve building a prime table up to X, saved as int32 .npy.

Memory-light: sieves in blocks of SEG numbers (odd-only bytearray per block).
Usage: python3 prime_table.py [X]   (default X = 1_600_000_000, covers n<=40000 for n^2)
"""
import sys, time
import numpy as np

X = int(sys.argv[1]) if len(sys.argv) > 1 else 1_600_000_000
OUT = f"primes_up_to_{X}.npy"
SEG = 1 << 26  # numbers per segment

def small_primes(limit):
    s = bytearray(b"\x01") * (limit + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(limit ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = b"\x00" * len(s[i * i::i])
    return [i for i, v in enumerate(s) if v]

def main():
    t0 = time.time()
    base = small_primes(int(X ** 0.5) + 1)
    # pi(1.6e9) ~ 79.4M; allocate with headroom
    cap = int(X / (np.log(X) - 1.0) * 1.02) + 100
    primes = np.empty(cap, dtype=np.int32)
    cnt = 0
    primes[cnt] = 2; cnt += 1
    low = 3
    while low <= X:
        high = min(low + SEG, X + 1)  # exclusive
        n_odds = (high - low + 1) // 2
        seg = np.ones(n_odds, dtype=bool)  # seg[i] <-> number low + 2*i (low odd)
        for p in base:
            if p == 2:
                continue
            pp = p * p
            if pp >= high:
                break
            start = max(pp, ((low + p - 1) // p) * p)
            if start % 2 == 0:
                start += p
            i0 = (start - low) // 2
            seg[i0::p] = False
        idx = np.flatnonzero(seg)
        vals = (low + 2 * idx).astype(np.int32)
        primes[cnt:cnt + len(vals)] = vals
        cnt += len(vals)
        if low % (SEG * 8) == 3 or high > X:
            print(f"  sieved to {high-1:,}  primes so far {cnt:,}  {time.time()-t0:.1f}s", flush=True)
        low = high if high % 2 == 1 else high + 1
        if low % 2 == 0:
            low += 1
    primes = primes[:cnt]
    np.save(OUT, primes)
    print(f"DONE: pi({X:,}) = {cnt:,}  saved {OUT}  total {time.time()-t0:.1f}s")

if __name__ == "__main__":
    main()
