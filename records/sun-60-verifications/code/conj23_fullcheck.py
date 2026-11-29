"""Full check of Conjecture 2.3 for specific n, with three independent
implementations of pi(jn):
  A: prime table (segmented sieve to 1.6e9) + numpy searchsorted;
  B: fresh plain segmented sieve over [0, n^2] written independently,
     pi at multiples of n recorded during the sweep;
  C: sympy.primepi for every j (independent library implementation).
Each table is scanned exhaustively (plain loops) for a witness pair
(j,k), 1<=j<k<=n, k = 1 (mod j), pi(jn) | pi(kn). All three must agree.
Usage: python3 conj23_fullcheck.py 1021 2617
"""
import sys
import numpy as np
from sympy import primepi

primes = np.load("primes_up_to_1600000000.npy").astype(np.int64)

def table_A(n):
    return [int(np.searchsorted(primes, j * n, side="right")) for j in range(n + 1)]

def table_B(n):
    X = n * n
    V = [0] * (n + 1)
    seg = 1 << 20
    cnt = 0
    small = []
    s = bytearray(b"\x01") * (int(X ** 0.5) + 1)
    for i in range(2, len(s)):
        if s[i]:
            small.append(i)
            s[i * i::i] = b"\x00" * len(s[i * i::i])
    low = 0
    nxt = 1  # next multiple index j to record (record pi(jn) when sweep passes jn)
    while low <= X:
        high = min(low + seg, X + 1)
        arr = bytearray(b"\x01") * (high - low)
        for p in small:
            start = max(p * p, ((low + p - 1) // p) * p)
            arr[start - low::p] = b"\x00" * len(arr[start - low::p])
        if low == 0:
            arr[0:2] = b"\x00\x00"
        # count primes in this block, recording pi(jn) at multiples of n
        # (record AFTER counting pos itself: pi(jn) includes jn if prime)
        pos = low
        for v in arr:
            if v:
                cnt += 1
            if nxt <= n and pos == nxt * n:
                V[nxt] = cnt
                nxt += 1
            pos += 1
        low = high
    while nxt <= n:
        V[nxt] = cnt; nxt += 1
    return V

def table_C(n):
    return [int(primepi(j * n)) for j in range(n + 1)]

def scan(V, n):
    """Exhaustive plain-loop witness scan. V[j] = pi(jn)."""
    pairs = []
    for j in range(1, n):
        vj = V[j]
        if vj == 0:
            continue
        k = j + 1
        while k <= n:
            if V[k] % vj == 0:
                pairs.append((j, k))
            k += j
    return pairs

for n in [int(x) for x in sys.argv[1:]]:
    VA = table_A(n)
    VB = table_B(n)
    VC = table_C(n)
    pA, pB, pC = scan(VA, n), scan(VB, n), scan(VC, n)
    print(f"n={n}: tables A==B: {VA == VB}, A==C: {VA == VC}")
    print(f"  witness pairs: A:{len(pA)} B:{len(pB)} C:{len(pC)}; first pairs: {pA[:3]}")
    print(f"  smallest-j witness: {pA[0] if pA else None}")
