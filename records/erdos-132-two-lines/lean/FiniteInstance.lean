/-
  FiniteInstance.lean — Erdős #132 two-lines candidate, unit L7 (the finite
  212-point instance), per lean/FEASIBILITY.md (U14) and lean/LEMMA_GRAPH.md (L7).

  THE CONFIGURATION. Two aligned rows of 106 points each:
  `(i, 0)` and `(i, √105)` for `i ∈ {0, …, 105}` — 212 points in all.
  All work is over SQUARED distances, which are integers here:
    * within-row pairs: squared distance `(i - j)^2`;
    * cross pairs:      squared distance `(i - j)^2 + 105`.
  Squaring is injective on `[0, ∞)`, so counts of realized lengths, shared
  lengths and rare lengths over squared values equal those over lengths.

  THE MULTIPLICITY MODEL. The pairs partition into two channels:
    * horizontal (within-row): for each `1 ≤ j ≤ 105`, the squared length
      `j^2` is realized by `106 - j` pairs in each row, `2 * (106 - j)` in all;
    * cross: for each offset `0 ≤ s ≤ 105`, the squared length `s^2 + 105`
      is realized by `106` pairs if `s = 0`, else `2 * (106 - s)` pairs
      (offsets `+s` and `-s`).
  `mult v` below is exactly this channel sum; `D` is the realized
  squared-length set `H ∪ C`. This is the pair count of the configuration,
  stated by channels — no pair enumeration is needed or performed.

  GROUND TRUTH (verified twice independently before this file was written):
  distinct squared lengths 207; shared lengths exactly {11, 13, 19, 53}
  (squared: 121, 169, 361, 2809) with multiplicities 394 / 382 / 354 / 214,
  all > 212 (heavy); max non-shared multiplicity 210; rare count
  (multiplicity ≤ 212) exactly 203. See compute/REPORT.md, task (a).

  CHECKING STRATEGY. Every headline fact is a decidable proposition about
  concrete `Finset ℕ` data and is closed by kernel `decide` — no
  `native_decide`, no sorries. The largest reductions are the two filters
  over `D` (207 values, each `mult` evaluation a pair of ≤ 106-term sums).
  `#print axioms` at the end must show only the standard three
  (propext, Classical.choice, Quot.sound) — in particular no `sorryAx`.

  STATUS: compile verdict pending the queue-master (wrapper
  throughput/compile-queue/scripts/lean-l7-finite-instance.sh, filed in
  throughput/ops/QUEUE_REPAIR_REQUESTS.md under key L7-FINITE-INSTANCE:*).
-/

import Mathlib

namespace TwoLinesFiniteInstance

/-- Squared horizontal lengths: `j^2` for `1 ≤ j ≤ 105`. -/
def H : Finset ℕ := (Finset.Icc 1 105).image fun j => j * j

/-- Squared cross lengths: `s^2 + 105` for `0 ≤ s ≤ 105`. -/
def C : Finset ℕ := (Finset.Icc 0 105).image fun s => s * s + 105

/-- All realized squared lengths of the configuration. -/
def D : Finset ℕ := H ∪ C

/-- The four shared squared lengths: `11^2, 13^2, 19^2, 53^2`. -/
def shared : Finset ℕ := {121, 169, 361, 2809}

/-- Multiplicity of the squared length `v`: the horizontal channel sum plus
    the cross channel sum, as described in the header. -/
def mult (v : ℕ) : ℕ :=
  (∑ j ∈ Finset.Icc 1 105, if j * j = v then 2 * (106 - j) else 0) +
  (∑ s ∈ Finset.Icc 0 105, if s * s + 105 = v then
      (if s = 0 then 106 else 2 * (106 - s)) else 0)

/-- The rare count: realized squared lengths whose multiplicity is `≤ 212`
    (212 = number of points; rare means multiplicity at most `n`). -/
def R : ℕ := (D.filter fun v => mult v ≤ 212).card

/-- The horizontal list has exactly 105 values. -/
theorem card_H : H.card = 105 := by decide

/-- The cross list has exactly 106 values. -/
theorem card_C : C.card = 106 := by decide

/-- The shared squared lengths are exactly `11^2, 13^2, 19^2, 53^2`. -/
theorem inter_eq : H ∩ C = shared := by decide

/-- Four shared values. -/
theorem card_shared : shared.card = 4 := by decide

/-- Distinct squared lengths: `105 + 106 - 4 = 207`. -/
theorem card_D : D.card = 207 := by decide

/-- The arithmetic heart: `(d, s)` with `0 ≤ s < d ≤ 105` and `d^2 - s^2 = 105`
    are exactly the four factor-pair solutions of `(d - s)(d + s) = 105`. -/
theorem factor_pairs :
    ((Finset.Icc 0 105) ×ˢ (Finset.Icc 0 105)).filter
        (fun p => p.2 < p.1 ∧ p.1 * p.1 - p.2 * p.2 = 105)
      = {(53, 52), (19, 16), (13, 8), (11, 4)} := by decide

/-- Multiplicity of the shared length `11` (squared 121): `2·95 + 2·102`. -/
theorem mult_121 : mult 121 = 394 := by decide

/-- Multiplicity of the shared length `13` (squared 169): `2·93 + 2·98`. -/
theorem mult_169 : mult 169 = 382 := by decide

/-- Multiplicity of the shared length `19` (squared 361): `2·87 + 2·90`. -/
theorem mult_361 : mult 361 = 354 := by decide

/-- Multiplicity of the shared length `53` (squared 2809): `2·53 + 2·54`.
    The closest call in the instance: 214 against the heavy bar of 212. -/
theorem mult_2809 : mult 2809 = 214 := by decide

/-- The `s = 0` cross value 105 has multiplicity 106 (rare). -/
theorem mult_105 : mult 105 = 106 := by decide

/-- The heavy squared lengths (multiplicity `> 212`) are exactly the shared
    ones — every non-shared realized length is rare. -/
theorem heavy_filter : D.filter (fun v => 212 < mult v) = shared := by decide

/-- Sharper: the squared lengths of multiplicity `> 210` are also exactly the
    shared ones — so 210 is the maximum non-shared multiplicity. -/
theorem heavy_filter_210 : D.filter (fun v => 210 < mult v) = shared := by decide

/-- The bound 210 is attained, by the horizontal length `1`. -/
theorem mult_one : mult 1 = 210 := by decide

/-- The length `1` is realized. -/
theorem one_mem_D : (1 : ℕ) ∈ D := by decide

/-- The length `1` is not shared. -/
theorem one_not_shared : (1 : ℕ) ∉ shared := by decide

/-- The shared lengths are realized. -/
theorem shared_subset_D : shared ⊆ D := by
  rw [← inter_eq]
  exact Finset.inter_subset_right.trans Finset.subset_union_right

/-- Every shared length is heavy. -/
theorem mult_gt_212_of_shared {v : ℕ} (hv : v ∈ shared) : 212 < mult v := by
  have h : v ∈ D.filter (fun v => 212 < mult v) := by
    rw [heavy_filter]
    exact hv
  exact (Finset.mem_filter.mp h).2

/-- Every realized non-shared length has multiplicity at most 210. -/
theorem mult_le_210_of_not_shared {v : ℕ} (hv : v ∈ D) (hvs : v ∉ shared) :
    mult v ≤ 210 := by
  by_contra h
  push_neg at h
  have hmem : v ∈ D.filter (fun v => 210 < mult v) :=
    Finset.mem_filter.mpr ⟨hv, h⟩
  rw [heavy_filter_210] at hmem
  exact hvs hmem

/-- HEADLINE: the rare count of the 212-point instance is exactly 203. -/
theorem R_eq : R = 203 := by decide

end TwoLinesFiniteInstance

#print axioms TwoLinesFiniteInstance.R_eq
