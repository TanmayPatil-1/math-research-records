# Erdős #470 — offline certificates for three exact supports
Tanmay Patil · AI-assisted computational research · December 2026.

**EXACT COMPUTATION.** These are three exact supports only, not a solution to [Erdős #470](https://www.erdosproblems.com/470). The three supports have 61, 100 and 78 primitive abundant numbers respectively, all semiperfect.

The data manifest contains the exponent vectors and explicit divisor certificates from the three local audits. The receipts supplied 237 lists of terms. I reconstructed the two omitted lists by running only the single-vector witness function in each corresponding local audit, for (5,5,4,4,3,3,2,2) on the support ending 73,83 and (7,7,7,6,6,6,4,2) on the support ending 43,439. The third audit already supplied every list.

Run `python3 -B verify.py` from this directory. The verifier uses the Python standard library and reads only the manifest. It checks the three exact supports, positive integral exponents, distinct vectors, strict abundance, and strict deficiency of every immediate divisor n/p. Since the abundancy index increases under divisibility, testing all immediate divisors suffices for all proper divisors.

For completeness, start with the entire integer exponent domain [1,infinity]^8, with infinity used as a symbolic upper bound. For each tested primitive vector v, remove the upper orthant x≥v coordinatewise. Each difference is partitioned into boxes by the first coordinate where x fails x≥v. All removed exponents are abundant by monotonicity, and any other point in a removed orthant has a proper abundant divisor. The verifier tests every remaining upper box corner by cross multiplication, using p/(p−1) for any unbounded coordinate. Each tested upper bound is strictly below 2, so every remaining exponent vector is deficient. Neither the primitive counts nor any box counts are inputs to the proof.

Each supplied list is a set of distinct proper divisors of n summing to sigma(n)−2n. Removing those terms from the set of all proper divisors leaves a set that sums to n, proving semiperfectness. Consequently every primitive abundant number on the three specified supports is semiperfect. The claim concerns these exact supports.

`results.txt` records the successful replay and the failures produced by deleting one complete case or one divisor term per support.
