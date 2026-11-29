**Verification status: EXACT COMPUTATION (4 components) + PENDING EXACT CERTIFICATION (1 component). The Conj. 4.3(i) component used a probable-prime test for the primality of partition numbers and is pending exact certification accordingly (see §4.3(i) and VERIFICATION.md). All claims below are bounded by their tested domains.**

# Sun-60 targeted verification bundle

Five verifications of conjectures from Z.-W. Sun, "Problems on
Combinatorial Properties of Primes" (arXiv:1402.6641), each over an
explicitly stated finite domain. In every case the value of the
record is precision: exception sets, equality cases, and margins
*within the tested domain*, each backed by per-instance data in
`data/`. No counterexample was found anywhere in this bundle, and
none is claimed. Method and validation: see
[VERIFICATION.md](VERIFICATION.md).

## Conj. 2.14(iii) — exception set within the tested domain

The conjecture asserts a prime in [π(n²), π((n+1)²)], with Sun's
listed exceptions {25, 35, 44, 46, 105}. The check was exhaustive
for all n ≤ 39,999 (`data/conj214iii_results.csv`): **within the
exhaustively tested domain, the observed exception set was exactly
{25, 35, 44, 46, 105}, agreeing with Sun's conjectured list** — no
new exception up to n = 39,999. The interval is prime-rich at scale
(median 122 primes for n > 1000), while prime gaps grow only
polylogarithmically — the failures found are confined to small n.

## Conj. 2.10 — equality cases within the tested range

The conjecture asserts #{distinct block counts} > √(n−1), with
equality only at n = 2, 26. Full margin table for n ≤ 39,999
(`data/conj210_margins.csv`): **within the tested range, equality
occurred exactly at n = 2, 26**, and no violation occurred.
Equality and violation were decided by the exact integer comparison
D(n)² ≥ n−1 (the CSV stores D(n), D(n)², and n−1 for every n), not
by floating-point comparison against √(n−1). The margin
D(n) − √(n−1) grows steeply: minimum over n ≥ 100 is 1.90; over
n ≥ 1000, 23.8; over n ≥ 10,000, 184; over n ≥ 30,000, 494.
Tightness is a small-n phenomenon.

## Conj. 2.3 — tight cases within the tested domain

The conjecture concerns divisibility π(jn) | π(kn) with k ≡ 1 (mod j)
(Sun's bound: 30,000). The tested domain for the tight-case claims
is all n ≤ 39,999: a targeted filter tested witnesses for j ≤ 12
for every such n (`data/conj23_smallj.csv`), and every n in
30,001..39,999 has a witness with j ≤ 12. Only two n ≤ 39,999 have
**no** small-j witness — n = 1021 and n = 2617, both inside Sun's
range — and both were then full-checked over all 1 ≤ j < k ≤ n with
three independent π implementations, agreeing exactly:

- n = 1021: exactly **3** witness pairs in total:
  (j, k) = (17, 970), (33, 991), (44, 617).
- n = 2617: exactly **1** witness pair in total, (j, k) = (115, 806)
  — a genuine near-miss (a(2617) = 1, like OEIS's a(379) = 1 example).

Within the tested domain the conjecture holds to n = 39,999; the
tight cases are the isolated small n above.

## Conj. 4.3(i) — margins (component downgraded: probable-prime primality)

The margin #{valid k} was computed for all n = 128..30,000
(`data/conj43_margins.csv`; Sun's bound: 25,000). **No failures.**
Within the tested domain, precisely four integers had one
qualifying witness: 145, 150, 151, 170; no n > 719 has margin ≤ 5;
the minimum margin for n ≥ 20,000 is 15.

> **Primality flag (read before citing this component).** The
> primality of the partition numbers p(m) (m ≤ 45,010) was tested
> with `sympy.isprime`, which is a **probable-prime test**
> (Baillie–PSW combined with Miller–Rabin), not a deterministic
> primality proof. The enumeration over k and the partition values
> themselves are exact, but because the margins count witnesses
> whose validity rests on those primality outcomes, this component
> is **downgraded from EXACT COMPUTATION** and its claims above are
> marked **pending exact primality certification** of the 122 prime
> partition values used. (No Baillie–PSW pseudoprime is known, but
> probable-prime is not proof, and this record does not present it
> as such.)

## Conj. 4.10 — congruence-targeted margins

Sun's verified range for part (i) was P < 2×10⁷. The search
targeted the exposed family just past that bound: all 2,380 primes
with P ≡ 1 (mod 30030), ω(P−1) ≥ 7, 2×10⁷ < P ≤ 3×10⁸ (observed
primitive-root density ratios φ(P−1)/(P−1) ≤ 0.1918), testing both
part (i) (ordinary partition values) and part (ii) (strict-partition
values) (`data/conj410_targeted_results.csv`).

**Counting convention.** For each prime, the witness count is the
number of **distinct partition values** g = p(m) (resp. distinct
strict-partition values g = q(m)), over m ≥ 1 with g ≥ 2, such that
g is a primitive root modulo P — distinct values, not distinct
indices m (repeated values are counted once).

**Result.** Among the tested primes in the specified domain, the
minimum observed witness count was four, attained at
P = 97,897,801. No zero counts occurred. That minimum is for
**part (i)** (ordinary partitions; density ratio at that prime
0.1906); the minimum for **part (ii)** (strict partitions) was 8.
Control (150 random primes in range): minimum 15, median 34, vs
targeted median 17 — targeting halves the margin, as designed, but
the floor is 4, not 0. Counts for the three worst primes were
re-verified exactly with `sympy.is_primitive_root`, in full
agreement.

## Source

Working record: `sun60/RESULTS.md` in the program archive,
2026-11-27. Provenance: Bucephalus agent, directed by Tanmay Patil —
see the repository's [ATTRIBUTION.md](../../ATTRIBUTION.md).
