**Verification status: EXACT COMPUTATION + INDEPENDENT CROSS-VALIDATION**

# Extension of the published computational verification frontier for Sun's prime–Pell conjecture in the residue class 120 mod 210

## 1. The conjecture

Z.-W. Sun, "Mixed sums of primes and other terms" (arXiv:0901.3075),
Conjecture 1.7 (posed Jan 10, 2009):

> Any integer n > 5 can be written as the sum of an odd prime, a Pell
> number and twice a Pell number. We can require further that the two
> Pell numbers are positive.

Operative form (OEIS A154536, Sun's own remark): n = p + P_s + 2·P_t
with p an odd prime and **s, t > 0** (P_0 = 0 does not count), where
P_0 = 0, P_1 = 1, P_{k+1} = 2P_k + P_{k−1}.

Prior verification: D. S. McNeil verified the conjecture for **all
n ≤ 5×10¹³**, with no counterexample (Remark 1.8 of the same paper).
Sun (Mar 10, 2009, Poonen-style heuristic) predicted that infinitely
many n ≡ 120 (mod 210) fail — which is why this residue class is the
interesting frontier.

## 2. This record

The class n ≡ 120 (mod 210) was checked beyond McNeil's bound:

- **Range:** the first 100,000,000 class members strictly above
  5×10¹³, i.e. n from 50,000,000,000,070 to 50,020,999,999,860.
- **Result: zero failures.** Every one of the 10⁸ values has a
  representation n = p + P_s + 2·P_t with s, t ≥ 1 and p an odd prime.
- **Effect:** for this residue class, every member up to
  50,020,999,999,860 (≈ 5.0021×10¹³) has now been checked — McNeil's
  all-n verification up to 5×10¹³ covers the class below the bound,
  and this record covers the 10⁸ class members immediately above
  it. For every other residue class the published verified bound
  remains 5×10¹³; **no contiguous all-n extension beyond 5×10¹³ is
  claimed.**
- **Runtime:** 1,365.1 s (≈ 22.8 min). Full checkpoint log in
  `logs/coverage.log` (a checkpoint every 10⁶ values); `logs/failures.txt`
  is empty.

## 3. Implementations, primality, and what was cross-validated

The full 100,000,000-value search is a single-implementation
**EXACT COMPUTATION** (`search.c`); an independent second
implementation (`check.py`) **cross-validated portions** of it —
hence the combined label. The distinction matters and is stated
exactly:

- `search.c` — C production search over all 10⁸ new-range values.
  Pair sums P_s + 2·P_t (s, t ≥ 1) precomputed (1,294 sums at
  n ~ 5×10¹³). **Primality procedure (as implemented):** trial
  division by the primes ≤ 37, then Miller–Rabin with the base set
  {2, 325, 9375, 28178, 450775, 9780504, 1795265022} (Jaeschke /
  Sinclair), using __int128 mulmod. That base set is **deterministic
  for every n < 2⁶⁴**: in the range searched (~5×10¹³) the test is
  an exact primality proof, not a probable-prime test.
- `check.py` — independent Python implementation, with its own
  Miller–Rabin (same deterministic base set), a sieve validation
  mode, and a `verify N` mode printing the full (s, t) pair table.

**Exactly what `check.py` validated:**

- Below McNeil's bound: all n ∈ [6, 200,000] (sieve mode) — 0
  failures; and all class members n ≡ 120 (mod 210) up to 10⁷
  (47,619 values) — 0 failures. `search.c` also ran those same
  47,619 class values — 0 failures, in agreement.
- In the new range: the head (first 20,001 values) and the tail
  (last 200,001 values) — 0 failures, in agreement with C.

So 220,002 of the 100,000,000 new-range values were independently
cross-validated by the second implementation; the remaining
99,779,998 values rest on the C implementation alone (with its
checkpoint log as the run record). No part of the new range other
than the head and tail portions above was reproduced in Python.

## 4. Honest scope

The extension is real but small in relative terms: the class frontier
moved by 20,999,999,860 (≈ 2.1×10¹⁰). No counterexample was found and none is claimed;
the conjecture is not proved. The next unchecked class member is
n = 50,021,000,000,070.

## Source

Working record: `sun-pell/NOTES.md` in the program archive,
2026-11-27. Provenance: Bucephalus agent, directed by Tanmay Patil —
see the repository's [ATTRIBUTION.md](../../ATTRIBUTION.md).
