**Verification status: INDEPENDENTLY REPRODUCED**

# A306477 — independent verification of the Epoch AI counterexample to Sun's 2-4-6-8 conjecture

**Discovery credit.** The counterexample reproduced here —
a(896,315,812,331,399) = 0 — was discovered and reported by **Tom
Adamczewski / Epoch AI** (reported 2026-08-24, during the OEIS Open
research effort; credited there to Claude Fable 5 and GPT-5.6 Sol),
and noted on OEIS A306477 by Seiichi Manyama on Oct 20, 2026.

**This record is an additional independent computational
reproduction of the A306477 counterexample discovered during the
OEIS Open research effort, with exhaustive search-domain
documentation and reproducibility materials.** It is not the first
independent replication: an earlier independent replication was
published by Scott Sun
(github.com/suns1232023/sun-2468-conjecture). **This note claims no
discovery credit of any kind** — its value is a further independent,
exact verification with a fully documented search domain and
published method.

## 1. Result: CONFIRMED

n = 896,315,812,331,399 genuinely has **no** admissible
representation. The Epoch AI claim is correct; OEIS's "now disproved"
annotation is accurate.

## 2. Statement — with a correction that matters

Sun's "2-4-6-8" conjecture, per OEIS A306477 and Sun's MathOverflow
question 323541 (Feb 19, 2019), is:

> Every positive integer n can be written as
> **C(w,2) + C(x,4) + C(y,6) + C(z,8)** with integers w, x, y, z > 1.

There is no prime term and there are no powers: the "2-4-6-8" name
refers to the lower arguments of the binomial coefficients. (An
earlier informal description of this conjecture as "prime plus terms
built from the powers 2, 4, 6, 8" is wrong, and any verification
method built on it — e.g. Miller–Rabin — does not apply. The
verification below enumerates the actual term sets, which is exact.)

Term value sets (duplicates removed; identical under Sun's
parameterization w, x, y, z ≥ 2 and OEIS's shifted counting
parameterization):

- C(·,2) ∈ {1, 3, 6, 10, …} — note: **no 0**; the minimum term is 1.
- C(·,4) ∈ {0, 1, 5, 15, …}
- C(·,6) ∈ {0, 1, 7, 28, …}
- C(·,8) ∈ {0, 1, 9, 45, …}

## 3. Method (exact, exhaustive — no sampling or heuristics)

For n = 896,315,812,331,399: enumerate every pair (v8, v6) of
C(·,8)- and C(·,6)-values with v8 + v6 ≤ n − 1; for the remainder
R1 = n − v8 − v6, scan every C(·,4)-value v4 ≤ R1 − 1 and test
whether R2 = R1 − v4 is triangular, i.e. whether 8·R2 + 1 is a
perfect square (exact integer test; all values < 2⁵³). A hit would
be a representation; zero hits over the full space proves a(n) = 0.

**Why this enumeration is a certificate.** Fix one enumerated
(Y, Z) pair — in the code's terms, one pair of values
(v6, v8) = (C(Y,6), C(Z,8)). A representation using this pair would
need C(W,2) + C(X,4) = R1 := n − C(Y,6) − C(Z,8) for some admissible
W, X. The scan tests **every** admissible X: every distinct
C(·,4)-value v4 with v4 ≤ R1 − 1 (the full X domain for this pair;
v4 = R1 would force C(W,2) = 0, impossible for W ≥ 2). For each
such v4, the remainder R := R1 − v4 = n − C(X,4) − C(Y,6) − C(Z,8)
satisfies R ≥ 1, and R = C(W,2) for some integer W ≥ 2 **if and
only if** 8R + 1 is a perfect square: C(W,2) = W(W−1)/2 = R
⟺ (2W−1)² = 8R + 1, and the code tests exactly this — computing
s = ⌊√(8R+1)⌋ with an exact integer correction and checking
s² = 8R + 1, then W = (s+1)/2 ≥ 2. So if no v4 in the scan passes
the square test, **no admissible (W, X) exists for this (Y, Z)
pair**. Running this over all 248,160 enumerated (Y, Z) pairs
(2,755,643,831 (v8, v6, v4) triples in the C implementation) with
zero hits therefore excludes every admissible tuple (W, X, Y, Z).

**Search domain vs. the canonical bounds.** The canonical domain
for the conjecture (zero-valued binomial terms permitted) is
W ≥ 2, X ≥ 3, Y ≥ 5, Z ≥ 7. The implementations enumerate
*distinct term values* built from m ≥ 2 for each binomial; for
k ∈ {4, 6, 8} the value 0 arising from m < k is included exactly
once. The enumerated value sets are therefore identical to those
arising from the canonical bounds — C(·,4) from X ≥ 3 gives
{0, 1, 5, 15, …}, C(·,6) from Y ≥ 5 gives {0, 1, 7, 28, …},
C(·,8) from Z ≥ 7 gives {0, 1, 9, 45, …}, and C(·,2) from W ≥ 2
gives {1, 3, 6, 10, …} (the triangular test enforces W ≥ 2 and
R ≥ 1). Since existence of a representation depends only on the
value sets, no admissible tuple can be missed by this enumeration.
(The parameter lower bounds do affect representation *counts* when
zero-valued terms have several preimages — see the n = 1 sanity
note in §4 — but not existence, which is all that is at issue.)

Two independent implementations were run and agree:

1. `code/check.c` (scalar C, gcc -O3): term lists |V8| = 275
   (m ≤ 281), |V6| = 928 (m ≤ 932), |V4| = 12,110 (m ≤ 12,112);
   **2,755,643,831 triples tested, 0 representations**, 12.0 s.
2. `code/crosscheck.py` (Python + NumPy, vectorized scan, float64
   sqrt with exact integer correction): **248,160 pairs tested,
   0 representations**, ~61 s.

## 4. Sanity evidence (enumerator validated before the main run)

`code/sanity.py` (output in `data/run_sanity.log`):

- Computed a(n) for **n = 1..80 matches the OEIS A306477 sequence
  exactly** (all 80 values).
- All OEIS worked examples reproduced, including a(4655) = a(9590) =
  a(24935) = a(33845) = a(192080) = 2 with the published tuples, and
  a(23343989) = 1 with the unique published tuple
  23343989 = C(365,2) + C(76,4) + C(40,6) + C(34,8).
- (The n = 1 count differs between parameterizations — 8 vs OEIS's
  1 — purely because zero-valued terms have several parameter
  preimages in Sun's form; existence, the only thing at issue, is
  identical. All nonzero cases agree.)

## Source

Working record: `a306477-verify/VERDICT.md` in the program archive,
2026-11-27. Provenance: Bucephalus agent, directed by Tanmay Patil —
see the repository's [ATTRIBUTION.md](../../ATTRIBUTION.md).
