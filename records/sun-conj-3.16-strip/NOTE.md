**Verification status: PROOF (strip result, §2) + EXACT COMPUTATION (margin data, §3)**

# An elementary strip result and computational extension for Sun's Conjecture 3.16

## 1. The conjecture

Z.-W. Sun, "Problems on Combinatorial Properties of Primes"
(arXiv:1402.6641), Conjecture 3.16 (p. 13, dated 2014-03-03):

> Let m > 0 and n > 2m + 1 be integers. If m = 1 and 2 | n, or m = 3
> and n ≢ 1 (mod 6), or m ∈ {2, 4, 5, …}, then there is a prime p < n
> such that q = ⌊(n − p)/m⌋ and p_q − q + 1 (or q² − 2) are both prime.

The parenthetical "(or q² − 2)" is ambiguous in the paper; Sun's own
OEIS entries split it into two parallel forms with identical side
conditions — A238134 (Form A: q and p_q − q + 1 both prime) and
A238701 (Form B: q and q² − 2 both prime). Everything below holds
under Form A, under Form B, and under their disjunction, because the
witness produced is good under both forms simultaneously.

Sun verified all m = 1, …, 40 and n = 2m + 2, …, 10⁶. The computation
in §3 covers m = 41..5000, a region Sun never verified at any n.

## 2. Proof: the strip 2m + 2 ≤ n ≤ 3m + 1 holds for every m

The argument in this section is elementary — a single forced
witness — and no priority is claimed for the observation itself.
The record's contribution is the explicit statement and proof,
together with the exact computation in §3 over a region Sun did
not verify.

**Claim.** Let m ≥ 1 and let n satisfy 2m + 2 ≤ n ≤ 3m + 1 (i.e.
n > 2m + 1 and 2 ≤ (n − 2)/m < 3, equivalently n/m ∈ (2 + 2/m,
3 + 1/m]). Then the prime p = 2 witnesses
Conjecture 3.16 for (m, n), under both forms.

**Proof.** First, q = 2 is good under both forms: 2 is prime;
p₂ − 2 + 1 = 3 − 2 + 1 = 2 is prime (Form A); and 2² − 2 = 2 is prime
(Form B).

Take p = 2, which is prime, and p < n since n ≥ 2m + 2 ≥ 4 > 2.
From 2m + 2 ≤ n ≤ 3m + 1 we get 2m ≤ n − 2 ≤ 3m − 1, hence

  2 ≤ (n − 2)/m < 3,

so q = ⌊(n − p)/m⌋ = ⌊(n − 2)/m⌋ = 2. Since q = 2 is good under both
forms, p = 2 is a valid witness. ∎

**Scope.** This covers the entire strip for every m in the
unrestricted case m ∈ {2, 4, 5, …}; the same witness also covers the
admissible n for m = 1 and m = 3 that fall in the strip. At the
boundary n = 2m + 2, p = 2 is the *only* possible witness (q ≥ 2
forces p ≤ n − 2m = 2), so the margin there is exactly 1 by
construction — tight, but provably never 0.

This proves the strip only. It does not prove Conjecture 3.16 in
general, and nothing here should be read as doing so. The strip
result (§2, PROOF) and the margin data (§3, EXACT COMPUTATION) are
distinct components of this record: §2 is a proof for all m; §3 is
a finite computation over the tiers below.

## 3. Exact margins beyond the strip (computation)

**Margin definition.** The *margin* of an admissible pair (m, n) is
the number of qualifying prime witnesses: the count of primes
p < n such that q = ⌊(n − p)/m⌋ is good. Margins are computed under
Form A, under Form B, and under their disjunction. Under the
disjunction reading, a prime p counts **once** if its q is good
under Form A, under Form B, or under both — a witness satisfying
both forms is still a single witness and contributes 1 to the
margin, never 2. A margin of 0 would be a counterexample to the
corresponding reading.

Exact margins — not samples — were computed for **293,924,880**
unique admissible (m, n) pairs, all with m ≥ 41 (the tiers are
disjoint in m, so the total is the sum of the tier counts; each
pair is counted once regardless of how many forms were tracked):

- Tier 1: m = 41…150, all n with 2m + 2 ≤ n ≤ 1,000,000 (Sun's
  n-ceiling, new m) — 109,978,880 pairs.
- Tier 2: m = 151…600, all n with 2m + 2 ≤ n ≤ 300,000 —
  134,661,600 pairs.
- Tier 3: m = 601…5000, all n with 2m + 2 ≤ n ≤ 6m (the large-m
  strip, deep m) — 49,284,400 pairs.

**Result: zero failures (no margin of 0) under Form A, under
Form B, and under their disjunction, in every tier.** Margin behaviour (disjunction reading,
sample m):

| m | band n/m ∈ (2,3] | (3,6] | (6,20] | (20,100] | > 100 |
|---|---|---|---|---|---|
| 41 | min 1, mean 7.7 | min 13 | min 23 | min 40 | min 75, mean 1846 |
| 150 | min 1, mean 20.2 | min 36 | min 72 | min 130 | min 282 |
| 600 | min 1, mean 60.5 | min 110 | min 239 | min 467 | min 1012 |

Margin 1 occurs only at the forced boundary n = 2m + 2 (all forms) —
exactly as §2 predicts. Outside the (2, 3] band, no instance in the
probe has margin ≤ 5, and minima grow roughly linearly in both m and
n/m. Method and reproducibility: see [VERIFICATION.md](VERIFICATION.md).

## Source

Working record: `sun60/FEASIBILITY_316_324.md` (§Conjecture 3.16) in
the program archive, 2026-11-27. Provenance: Bucephalus agent,
directed by Tanmay Patil — see the repository's
[ATTRIBUTION.md](../../ATTRIBUTION.md).
