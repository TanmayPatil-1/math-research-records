# Verification — sun-conj-3.24-bound-extension

**Labels backed:** EXACT COMPUTATION (§2–§3 of NOTE.md) +
HEURISTIC-NEGATIVE SCREEN (§4).

- **Method.** The sets S1 and S2 are constructed exactly for every
  k ≤ 500,000: for S1, the inverse of k modulo p_k is computed and
  tested for primality; for S2, k is tested for primitivity modulo
  p_k as follows. **Primitive-root certification:** p_k − 1 is
  factored completely by trial division with every prime < 3,000
  (each factor divided out fully); any leftover > 1 after that
  division is necessarily prime, because a composite leftover would
  be a product of two factors > 3,000 and hence exceed
  3,000² = 9×10⁶, while p_k − 1 ≤ 7,368,786. Primitivity is then
  decided by exact modular exponentiation: k is a primitive root
  mod p_k iff k^((p_k − 1)/ℓ) ≢ 1 (mod p_k) for every distinct prime
  factor ℓ of p_k − 1. (As implemented in `code/conj324_screen.py`;
  verified by reading the code.) Ordered representation counts for
  every n are then computed exactly by FFT convolution of the sets'
  indicator vectors with themselves (diagonal pairs (a, a) counted
  once). "Zero failures" means the count is positive for every n in
  the stated range — an exhaustive statement, not a sample.
- **External validation.** Unordered counts (a ≤ b) reproduce Sun's
  OEIS values exactly at the six comparison points used (A242753:
  a(11) = a(36) = a(46) = 1; A242748: a(6) = a(7) = a(15) = 1),
  confirming the set constructions match Sun's definitions before
  any new range is trusted.
- **Independent re-derivation.** The margins quoted in NOTE.md were
  re-derived from `results/conj324_sets.npz` during the publication
  gate review: |S1| = 36,713; |S2| = 186,815; part (i) zero failures
  on [4, 500,000], minimum 592 over [100,000, 500,000] at
  n = 102,548, single-representation cases exactly n = 4, 26, 36;
  part (ii) zero failures on [2, 500,000], minimum 41,298 over
  [300,001, 500,000] at n = 300,030.
- **Obstruction screen.** `results/conj324_screen_results.json`
  records, for every M = 2..64, the residue classes hit by S1 and S2
  (all of them) and sumset coverage (complete) — the raw output behind
  NOTE.md §4, whose conclusion is the bounded negative statement
  quoted there. The screen used the k ≤ 200,000 prefixes of the two
  sets (`S1[:200_001]`, `S2[:200_001]` in the code) — subsets of the
  full k ≤ 500,000 sets; since residue and sumset coverage are
  monotone under supersets, the full coverage found for the prefixes
  holds a fortiori for the full sets.
- **FFT rounding check.** `rep_counts` in the code converts the
  float64 FFT convolution to counts by unconditional nearest-integer
  rounding (`np.rint`). This was validated two ways. (i) Recomputing
  the convolution from the saved sets, the raw convolution values
  deviate from the nearest integer by at most 1.9×10⁻¹² (S1) and
  3.3×10⁻¹¹ (S2) over the whole output range n ≤ 10⁶ — eleven orders
  of magnitude inside the rounding threshold, so the rounding is
  unambiguous. (ii) Direct ordered pair counts, computed by explicit
  enumeration from the set elements, were compared with the
  convolution counts at every n ≤ 2,000 and at 200 pseudo-random
  n in [2001, 500,000] (seed 20261128) for each part: exact
  agreement at all 2,201 sampled values per part, zero mismatches.
- **Files in this folder.**
  - `code/conj324_screen.py` — set construction, convolution margins,
    and the modular screen.
  - `results/conj324_screen_results.json` — margins summary and the
    per-modulus screen.
  - `results/conj324_sets.npz` — the exact sets S1, S2 as computed.
- **The `density` field in the raw JSON.** The field is
  |S|/(K + 1), not |S|/K: the boolean set arrays have length
  K + 1 = 500,001 (indices 0…K, with index 0 unused), so the JSON
  records 36,713/500,001 = 0.07342585… for S1 and
  186,815/500,001 = 0.37362925… for S2, whereas NOTE.md quotes the
  count fractions over K = 500,000 (0.0734 and 0.3736). Both are
  correct as stated; the difference is only the denominator. The
  JSON is included as-is, as raw output.
- **Provenance.** Bucephalus agent, 2026-11-27, directed by Tanmay
  Patil. Source document: `sun60/FEASIBILITY_316_324.md`.
