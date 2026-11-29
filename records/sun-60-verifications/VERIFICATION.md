# Verification — sun-60-verifications

**Labels backed:** EXACT COMPUTATION (4 components: exhaustive
enumeration, exact arithmetic; cross-validations noted per item) +
PENDING EXACT CERTIFICATION (1 component: Conj. 4.3(i)), whose
primality step used the probable-prime test `sympy.isprime`
(Baillie–PSW + Miller–Rabin) on partition numbers. That component's
enumeration and partition values are exact, but its margin claims
are pending exact primality certification of the 122 prime
partition values p(m), m ≤ 45,010. All claims in this bundle are
bounded by the tested domains stated in NOTE.md.

## Infrastructure validation

- `code/prime_table.py` builds the prime table used throughout: all
  79,451,833 primes ≤ 1.6×10⁹ (segmented numpy sieve).
- π values were cross-validated three ways (table + searchsorted /
  independent segmented sieve / `sympy.primepi`) in
  `code/conj23_fullcheck.py`.
- Pair counts were validated against OEIS A238224 for n = 1..30,
  exactly.

## Per-conjecture backing

| Conjecture | Code | Data | Extra check |
|---|---|---|---|
| 2.3 | `code/targeted_pi.py`, `code/conj23_fullcheck.py`, `code/conj23_search.py` | `data/conj23_smallj.csv` | n = 1021, 2617 full-checked with three independent π implementations, exact agreement; witness lists (n = 1021: (17, 970), (33, 991), (44, 617); n = 2617: (115, 806)) independently recomputed during gate review |
| 2.10 | (margin computation over the prime table) | `data/conj210_margins.csv` | full table n ≤ 39,999 included; equality/violation decided by the exact integer comparison D(n)² vs n−1 stored in the CSV, so the equality set {2, 26} is directly inspectable |
| 2.14(iii) | (interval check over the prime table) | `data/conj214iii_results.csv` | exhaustive for n ≤ 39,999; zero-count rows in the CSV are exactly n = 25, 35, 44, 46, 105 |
| 4.3(i) | `code/conj43_search.py` | `data/conj43_margins.csv`, `data/conj43_tables.npz` | partitions exact (pentagonal DP); **primality of p(m) via `sympy.isprime` — a probable-prime test (Baillie–PSW + Miller–Rabin), NOT a deterministic proof; component downgraded, claims pending exact primality certification**; 122 prime partition values p(m) for m ≤ 45,010 |
| 4.10 | `code/conj410_targeted.py` | `data/conj410_targeted_results.csv` | minimum 4 is part (i) (ordinary partitions), minimum 8 is part (ii) (strict); counts are over distinct values, not distinct indices; three worst primes re-verified exactly with `sympy.is_primitive_root`, full agreement; random-prime control included in the source record |

## Not included

The prime table itself (`primes_up_to_1600000000.npy`, ~10⁸ entries)
is not shipped in this repository; it is regenerable with
`code/prime_table.py`.

## Provenance

Bucephalus agent, 2026-11-27, directed by Tanmay Patil. Source
document: `sun60/RESULTS.md`.
