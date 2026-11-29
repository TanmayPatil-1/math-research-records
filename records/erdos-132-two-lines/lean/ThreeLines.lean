/-
  L8 — THREE-LINES FORMULA: FORMALIZATION DRAFT (Team W7, 2026-11-29).

  STATUS: text-level draft. NOT compiled, NO compile request filed
  (per this round's instructions). Proof scripts are genuine attempts
  written to standard Mathlib v4.36.0 patterns; lemma names and
  tactic details are subject to compiler arbitration at production.
  The draft is placeholder-free: every component is either proved
  in draft or isolated below as a named lemma. See L8_NOTES.md for
  the per-component status map and the finish estimate.

  Theorem (verified mathematically by the audit team and brute-forced
  for m = 2..40 by the compute team): for three aligned rows
  {0..m-1} at heights 0, 2m, 4m (squared heights 0, 4m^2, 16m^2),
  n = 3m points, the number of rare squared distances (multiplicity
  ≤ 3m) is exactly  3m - ⌈m/4⌉  for every m ≥ 2.

  Framework (per FEASIBILITY.md design): squared distances over ℤ.
  Points are (row, x) with row ∈ {0,1,2}; the squared distance uses
  the row-gap unit 4m^2, so row gap g contributes g^2 * 4m^2:
  g = 1 ↦ 4m^2 (height 2m), g = 2 ↦ 16m^2 (height 4m). No `Real.sqrt`
  appears anywhere. The ceiling is pinned as (m + 3) / 4 in Nat
  division; `ceil_four_eq` below identifies it with ⌈m/4⌉₊.
-/

import Mathlib

namespace ThreeLinesL8

open Finset

/-! ## Framework -/

/-- The point set: `(row, x)` with `row ∈ {0, 1, 2}` and `x ∈ [0, m)`. -/
def pts (m : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range 3 ×ˢ Finset.range m

/-- Squared distance: horizontal part `(x₁ - x₂)²` plus row-gap part
`(r₁ - r₂)² · 4m²`. Rows at heights `0, 2m, 4m`. -/
def sqDist (m : ℕ) (p q : ℕ × ℕ) : ℤ :=
  ((p.2 : ℤ) - (q.2 : ℤ)) ^ 2 + ((p.1 : ℤ) - (q.1 : ℤ)) ^ 2 * (4 * (m : ℤ) ^ 2)

/-- Unordered pairs of distinct points, each represented once by the
explicit lex predicate on `(row, x)`: the first point has the smaller
row, or the same row and the smaller `x`. (No ambient product order
is used.) -/
def pairs (m : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (pts m ×ˢ pts m).filter
    (fun pq => pq.1.1 < pq.2.1 ∨ (pq.1.1 = pq.2.1 ∧ pq.1.2 < pq.2.2))

/-- Multiplicity of the squared distance `v`: number of unordered
pairs realizing it. -/
def mult (m : ℕ) (v : ℤ) : ℕ :=
  ((pairs m).filter (fun pq => sqDist m pq.1 pq.2 = v)).card

/-- The realized squared distances. -/
def D2 (m : ℕ) : Finset ℤ :=
  (pairs m).image (fun pq => sqDist m pq.1 pq.2)

/-- Number of rare realized squared distances. The threshold is
`n = 3m`, justified by `pts_card`. (Cards for squared distances equal
cards for distances, lengths being ≥ 0.) -/
def rareCount (m : ℕ) : ℕ :=
  ((D2 m).filter (fun v => mult m v ≤ 3 * m)).card

theorem pts_card (m : ℕ) : (pts m).card = 3 * m := by
  simp [pts, Finset.card_product]

/-- Membership in `pts`, unfolded. -/
theorem mem_pts {m : ℕ} {p : ℕ × ℕ} :
    p ∈ pts m ↔ p.1 < 3 ∧ p.2 < m := by
  simp [pts]

/-- Membership in `pairs`, unfolded. -/
theorem mem_pairs {m : ℕ} {pq : (ℕ × ℕ) × (ℕ × ℕ)} :
    pq ∈ pairs m ↔
      (pq.1.1 < 3 ∧ pq.1.2 < m) ∧ (pq.2.1 < 3 ∧ pq.2.2 < m) ∧
        (pq.1.1 < pq.2.1 ∨ (pq.1.1 = pq.2.1 ∧ pq.1.2 < pq.2.2)) := by
  simp [pairs, mem_pts, Finset.mem_product]

/-! ## Square helpers (version-robust: proved from `mul_pos`/`nlinarith`
rather than relying on the current name of the `pow` monotonicity API). -/

theorem sq_inj_nat {a b : ℕ} (h : (a : ℤ) ^ 2 = (b : ℤ) ^ 2) : a = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h1 | h1
  · exact_mod_cast h1
  · have ha : (0 : ℤ) ≤ a := Nat.cast_nonneg a
    have hb : (0 : ℤ) ≤ b := Nat.cast_nonneg b
    omega

theorem sq_lt_sq_of_lt {a b : ℤ} (ha : 0 ≤ a) (h : a < b) : a ^ 2 < b ^ 2 := by
  have h1 : (0 : ℤ) < (b - a) * (b + a) :=
    mul_pos (sub_pos.mpr h) (by linarith)
  nlinarith [h1]

theorem sq_le_sq_of_le {a b : ℤ} (ha : 0 ≤ a) (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have h1 : (0 : ℤ) ≤ (b - a) * (b + a) :=
    mul_nonneg (sub_nonneg.mpr h) (by linarith)
  nlinarith [h1]

theorem one_le_sq_of_one_le {a : ℤ} (h : 1 ≤ a) : 1 ≤ a ^ 2 := by
  have h1 : (0 : ℤ) ≤ (a - 1) * (a + 1) :=
    mul_nonneg (sub_nonneg.mpr h) (by linarith)
  nlinarith [h1]

/-- The square of an integer difference of naturals is the square of
a natural (the absolute difference), in one of the two orders. -/
theorem sq_nat_sub (a b : ℕ) :
    ∃ t : ℕ, ((a : ℤ) - (b : ℤ)) ^ 2 = (t : ℤ) ^ 2 ∧ (t = a - b ∨ t = b - a) := by
  rcases le_total a b with h | h
  · refine ⟨b - a, ?_, Or.inr rfl⟩
    rw [Nat.cast_sub h, ← neg_sub (b : ℤ) (a : ℤ), neg_sq]
  · refine ⟨a - b, ?_, Or.inl rfl⟩
    rw [Nat.cast_sub h, ← neg_sub (a : ℤ) (b : ℤ), neg_sq]

/-! ## The master form of a squared distance on a pair

For `pq ∈ pairs m`, writing `g = q.1 - p.1 ∈ {0, 1, 2}` for the row
gap and `t` for the absolute horizontal difference, the squared
distance is `t² + g² · 4m²`. Every bound and classification below
reads off this form. -/

theorem sqDist_form {m : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ pts m) (hq : q ∈ pts m) (hle : p.1 ≤ q.1) :
    ∃ t : ℕ, t < m ∧ ((p.2 : ℤ) - (q.2 : ℤ)) ^ 2 = (t : ℤ) ^ 2 ∧
      sqDist m p q = (t : ℤ) ^ 2 + ((q.1 - p.1 : ℕ) : ℤ) ^ 2 * (4 * (m : ℤ) ^ 2) := by
  obtain ⟨t, ht_sq, ht_cases⟩ := sq_nat_sub p.2 q.2
  have hp2 : p.2 < m := (mem_pts.mp hp).2
  have hq2 : q.2 < m := (mem_pts.mp hq).2
  have ht_lt : t < m := by
    rcases ht_cases with h | h <;> omega
  have hrow : ((p.1 : ℤ) - (q.1 : ℤ)) ^ 2 = ((q.1 - p.1 : ℕ) : ℤ) ^ 2 := by
    rw [Nat.cast_sub hle, ← neg_sub (q.1 : ℤ) (p.1 : ℤ), neg_sq]
  refine ⟨t, ht_lt, ht_sq, ?_⟩
  unfold sqDist
  rw [ht_sq, hrow]

/-! ## The three distance lists and their bands

Squared lengths split by row gap:
- `Hlist`: within-row, `s²` for `1 ≤ s < m`, lying in `[1, m²)`;
- `G1list`: adjacent rows, `s² + 4m²` for `0 ≤ s < m`, in `[4m², 5m²)`;
- `G2list`: outer rows, `s² + 16m²` for `0 ≤ s < m`, in `[16m², 17m²)`.
The bands are pairwise disjoint as integer ranges, so the lists are
pairwise disjoint — this is the disjointness the counting rests on. -/

def Hlist (m : ℕ) : Finset ℤ :=
  (Finset.Ico 1 m).image (fun s : ℕ => (s : ℤ) ^ 2)

def G1list (m : ℕ) : Finset ℤ :=
  (Finset.range m).image (fun s : ℕ => (s : ℤ) ^ 2 + 4 * (m : ℤ) ^ 2)

def G2list (m : ℕ) : Finset ℤ :=
  (Finset.range m).image (fun s : ℕ => (s : ℤ) ^ 2 + 16 * (m : ℤ) ^ 2)

theorem band_H {m : ℕ} (hm : 1 ≤ m) {v : ℤ} (hv : v ∈ Hlist m) :
    1 ≤ v ∧ v < (m : ℤ) ^ 2 := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
  rw [Finset.mem_Ico] at hs
  have hs2 : (1 : ℤ) ≤ (s : ℤ) ^ 2 :=
    one_le_sq_of_one_le (by exact_mod_cast hs.1)
  have hlt : (s : ℤ) ^ 2 < (m : ℤ) ^ 2 :=
    sq_lt_sq_of_lt (Nat.cast_nonneg s) (by exact_mod_cast hs.2)
  exact ⟨hs2, hlt⟩

theorem band_G1 {m : ℕ} (hm : 1 ≤ m) {v : ℤ} (hv : v ∈ G1list m) :
    4 * (m : ℤ) ^ 2 ≤ v ∧ v < 5 * (m : ℤ) ^ 2 := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
  rw [Finset.mem_range] at hs
  have hsq : (0 : ℤ) ≤ (s : ℤ) ^ 2 := sq_nonneg _
  have hlt : (s : ℤ) ^ 2 < (m : ℤ) ^ 2 :=
    sq_lt_sq_of_lt (Nat.cast_nonneg s) (by exact_mod_cast hs)
  constructor <;> linarith

theorem band_G2 {m : ℕ} (hm : 1 ≤ m) {v : ℤ} (hv : v ∈ G2list m) :
    16 * (m : ℤ) ^ 2 ≤ v ∧ v < 17 * (m : ℤ) ^ 2 := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
  rw [Finset.mem_range] at hs
  have hsq : (0 : ℤ) ≤ (s : ℤ) ^ 2 := sq_nonneg _
  have hlt : (s : ℤ) ^ 2 < (m : ℤ) ^ 2 :=
    sq_lt_sq_of_lt (Nat.cast_nonneg s) (by exact_mod_cast hs)
  constructor <;> linarith

theorem disjoint_H_G1 (m : ℕ) (hm : 1 ≤ m) :
    Disjoint (Hlist m) (G1list m) := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  have h1 := (band_H hm hv).2
  have h2 := (band_G1 hm hv').1
  have hm2 : (0 : ℤ) ≤ (m : ℤ) ^ 2 := sq_nonneg _
  linarith

theorem disjoint_H_G2 (m : ℕ) (hm : 1 ≤ m) :
    Disjoint (Hlist m) (G2list m) := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  have h1 := (band_H hm hv).2
  have h2 := (band_G2 hm hv').1
  have hm2 : (0 : ℤ) ≤ (m : ℤ) ^ 2 := sq_nonneg _
  linarith

theorem disjoint_G1_G2 (m : ℕ) (hm : 1 ≤ m) :
    Disjoint (G1list m) (G2list m) := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  have h1 := (band_G1 hm hv).2
  have h2 := (band_G2 hm hv').1
  have hm2 : (0 : ℤ) ≤ (m : ℤ) ^ 2 := sq_nonneg _
  linarith

theorem disjoint_HG1_G2 (m : ℕ) (hm : 1 ≤ m) :
    Disjoint (Hlist m ∪ G1list m) (G2list m) := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  rcases Finset.mem_union.mp hv with h | h
  · have h1 := (band_H hm h).2
    have h2 := (band_G2 hm hv').1
    have hm2 : (0 : ℤ) ≤ (m : ℤ) ^ 2 := sq_nonneg _
    linarith
  · have h1 := (band_G1 hm h).2
    have h2 := (band_G2 hm hv').1
    have hm2 : (0 : ℤ) ≤ (m : ℤ) ^ 2 := sq_nonneg _
    linarith

/-! ### Injectivity of the three lists (squaring is injective on
nonnegative integers; the gap constants cancel). -/

theorem injOn_sq_nat (S : Finset ℕ) :
    Set.InjOn (fun s : ℕ => (s : ℤ) ^ 2) S := by
  intro a _ b _ h
  exact sq_inj_nat h

theorem card_Hlist (m : ℕ) : (Hlist m).card = m - 1 := by
  unfold Hlist
  rw [Finset.card_image_of_injOn (injOn_sq_nat _), Nat.card_Ico]

theorem card_G1list (m : ℕ) : (G1list m).card = m := by
  have hinj : Set.InjOn (fun s : ℕ => (s : ℤ) ^ 2 + 4 * (m : ℤ) ^ 2) (Finset.range m) := by
    intro a _ b _ h
    change (a : ℤ) ^ 2 + 4 * (m : ℤ) ^ 2 = (b : ℤ) ^ 2 + 4 * (m : ℤ) ^ 2 at h
    have h2 : (a : ℤ) ^ 2 = (b : ℤ) ^ 2 := by linarith
    exact sq_inj_nat h2
  unfold G1list
  rw [Finset.card_image_of_injOn hinj, Finset.card_range]

theorem card_G2list (m : ℕ) : (G2list m).card = m := by
  have hinj : Set.InjOn (fun s : ℕ => (s : ℤ) ^ 2 + 16 * (m : ℤ) ^ 2) (Finset.range m) := by
    intro a _ b _ h
    change (a : ℤ) ^ 2 + 16 * (m : ℤ) ^ 2 = (b : ℤ) ^ 2 + 16 * (m : ℤ) ^ 2 at h
    have h2 : (a : ℤ) ^ 2 = (b : ℤ) ^ 2 := by linarith
    exact sq_inj_nat h2
  unfold G2list
  rw [Finset.card_image_of_injOn hinj, Finset.card_range]


/-! ### Classification: every realized squared distance lies in
exactly one list, and every list element is realized. -/

/-- Witness pairs are in `pairs m` (components are definitional, so
the unfolded `mem_pairs` form accepts the data directly). -/
theorem mem_pairs_witness {m r₁ r₂ x₁ x₂ : ℕ}
    (hr₁ : r₁ < 3) (hx₁ : x₁ < m) (hr₂ : r₂ < 3) (hx₂ : x₂ < m)
    (hlex : r₁ < r₂ ∨ (r₁ = r₂ ∧ x₁ < x₂)) :
    ((r₁, x₁), (r₂, x₂)) ∈ pairs m := by
  rw [mem_pairs]
  exact ⟨⟨hr₁, hx₁⟩, ⟨hr₂, hx₂⟩, hlex⟩

/-- Computation rule for squared distances from the origin point. -/
theorem sqDist_zero_left (m s r : ℕ) :
    sqDist m (0, 0) (r, s) = (s : ℤ) ^ 2 + (r : ℤ) ^ 2 * (4 * (m : ℤ) ^ 2) := by
  show ((0 : ℤ) - (s : ℤ)) ^ 2 + ((0 : ℤ) - (r : ℤ)) ^ 2 * (4 * (m : ℤ) ^ 2)
      = (s : ℤ) ^ 2 + (r : ℤ) ^ 2 * (4 * (m : ℤ) ^ 2)
  rw [zero_sub, zero_sub, neg_sq, neg_sq]

theorem sqDist_mem_lists {m : ℕ} (hm : 1 ≤ m) {pq : (ℕ × ℕ) × (ℕ × ℕ)}
    (hpq : pq ∈ pairs m) :
    sqDist m pq.1 pq.2 ∈ Hlist m ∪ G1list m ∪ G2list m := by
  rw [mem_pairs] at hpq
  obtain ⟨⟨hr1, hx1⟩, ⟨hr2, hx2⟩, hlex⟩ := hpq
  have hle : pq.1.1 ≤ pq.2.1 := by
    rcases hlex with h | ⟨h, -⟩ <;> omega
  obtain ⟨t, ht_lt, ht_sq, hform⟩ := sqDist_form (p := pq.1) (q := pq.2)
    (by rw [mem_pts]; exact ⟨hr1, hx1⟩)
    (by rw [mem_pts]; exact ⟨hr2, hx2⟩) hle
  have hg : pq.2.1 - pq.1.1 = 0 ∨ pq.2.1 - pq.1.1 = 1 ∨ pq.2.1 - pq.1.1 = 2 := by
    omega
  rcases hg with hgap | hgap | hgap
  · -- gap 0: same row, so x₁ < x₂ and t = x₂ - x₁ ∈ [1, m)
    have hxlt : pq.1.2 < pq.2.2 := by
      rcases hlex with h | ⟨-, h⟩
      · omega
      · exact h
    have ht_eq : t = pq.2.2 - pq.1.2 := by
      have h1 : ((pq.2.2 - pq.1.2 : ℕ) : ℤ) ^ 2 = (t : ℤ) ^ 2 := by
        rw [Nat.cast_sub (le_of_lt hxlt), ← neg_sub (pq.1.2 : ℤ) (pq.2.2 : ℤ),
          neg_sq]
        exact ht_sq
      exact (sq_inj_nat h1).symm
    have ht1 : 1 ≤ t := by omega
    have hterm : ((pq.2.1 - pq.1.1 : ℕ) : ℤ) ^ 2 * (4 * (m : ℤ) ^ 2) = 0 := by
      rw [hgap]
      push_cast
      ring
    apply Finset.mem_union.mpr
    apply Or.inl
    apply Finset.mem_union.mpr
    apply Or.inl
    rw [hform, hterm, add_zero]
    exact Finset.mem_image.mpr ⟨t, Finset.mem_Ico.mpr ⟨ht1, ht_lt⟩, rfl⟩
  · -- gap 1: adjacent rows
    have hterm : ((pq.2.1 - pq.1.1 : ℕ) : ℤ) ^ 2 * (4 * (m : ℤ) ^ 2)
        = 4 * (m : ℤ) ^ 2 := by
      rw [hgap]
      push_cast
      ring
    apply Finset.mem_union.mpr
    apply Or.inl
    apply Finset.mem_union.mpr
    apply Or.inr
    rw [hform, hterm]
    exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht_lt, rfl⟩
  · -- gap 2: outer rows
    have hterm : ((pq.2.1 - pq.1.1 : ℕ) : ℤ) ^ 2 * (4 * (m : ℤ) ^ 2)
        = 16 * (m : ℤ) ^ 2 := by
      rw [hgap]
      push_cast
      ring
    apply Finset.mem_union.mpr
    apply Or.inr
    rw [hform, hterm]
    exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht_lt, rfl⟩

theorem lists_subset_D2 {m : ℕ} (hm : 2 ≤ m) :
    Hlist m ∪ G1list m ∪ G2list m ⊆ D2 m := by
  intro v hv
  rcases Finset.mem_union.mp hv with h | h
  · rcases Finset.mem_union.mp h with hH | hG1
    · -- horizontal witness: ((0,0),(0,s))
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hH
      rw [Finset.mem_Ico] at hs
      apply Finset.mem_image.mpr
      refine ⟨((0, 0), (0, s)), mem_pairs_witness (by norm_num) (by omega)
        (by norm_num) hs.2 (Or.inr ⟨rfl, hs.1⟩), ?_⟩
      show sqDist m (0, 0) (0, s) = (s : ℤ) ^ 2
      rw [sqDist_zero_left]
      ring
    · -- adjacent-row witness: ((0,0),(1,s))
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hG1
      rw [Finset.mem_range] at hs
      apply Finset.mem_image.mpr
      refine ⟨((0, 0), (1, s)), mem_pairs_witness (by norm_num) (by omega)
        (by norm_num) hs (Or.inl (by norm_num)), ?_⟩
      show sqDist m (0, 0) (1, s) = (s : ℤ) ^ 2 + 4 * (m : ℤ) ^ 2
      rw [sqDist_zero_left]
      ring
  · -- outer-row witness: ((0,0),(2,s))
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_range] at hs
    apply Finset.mem_image.mpr
    refine ⟨((0, 0), (2, s)), mem_pairs_witness (by norm_num) (by omega)
      (by norm_num) hs (Or.inl (by norm_num)), ?_⟩
    show sqDist m (0, 0) (2, s) = (s : ℤ) ^ 2 + 16 * (m : ℤ) ^ 2
    rw [sqDist_zero_left]
    ring

theorem D2_eq {m : ℕ} (hm : 2 ≤ m) :
    D2 m = Hlist m ∪ G1list m ∪ G2list m := by
  apply Finset.Subset.antisymm _ (lists_subset_D2 hm)
  intro v hv
  obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hv
  exact sqDist_mem_lists (by omega) hpq

theorem card_D2 {m : ℕ} (hm : 2 ≤ m) : (D2 m).card = 3 * m - 1 := by
  rw [D2_eq hm, Finset.card_union_of_disjoint (disjoint_HG1_G2 m (by omega)),
    Finset.card_union_of_disjoint (disjoint_H_G1 m (by omega)),
    card_Hlist, card_G1list, card_G2list]
  omega

/-! ## The one-dimensional counting lemma

`absPairs m s` = pairs `(x, y) ∈ [0, m)²` with `|x - y| = s`.
Its card is `m` if `s = 0` (the diagonal) and `2 * (m - s)` if
`s ≥ 1` (the two diagonals `y = x + s` and `x = y + s`, each with
`m - s` points; truncated subtraction makes the formula correct
also for `s ≥ m`, where both sides are `0`). -/

def absPairs (m s : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range m ×ˢ Finset.range m).filter
    (fun xy => |(xy.1 : ℤ) - (xy.2 : ℤ)| = (s : ℤ))

theorem mem_absPairs {m s : ℕ} {xy : ℕ × ℕ} :
    xy ∈ absPairs m s ↔
      xy.1 < m ∧ xy.2 < m ∧ |(xy.1 : ℤ) - (xy.2 : ℤ)| = (s : ℤ) := by
  simp [absPairs, Finset.mem_product]

theorem card_absPairs (m s : ℕ) :
    (absPairs m s).card = if s = 0 then m else 2 * (m - s) := by
  by_cases hs0 : s = 0
  · subst hs0
    rw [if_pos rfl]
    trans (Finset.range m).card
    · apply Finset.card_bij (fun xy : ℕ × ℕ => xy.1)
      · intro xy hxy
        have hxy' : xy ∈ absPairs m 0 := hxy
        rw [mem_absPairs] at hxy'
        exact Finset.mem_range.mpr hxy'.1
      · intro a ha b hb hab
        have ha' : a ∈ absPairs m 0 := ha
        have hb' : b ∈ absPairs m 0 := hb
        rw [mem_absPairs] at ha' hb'
        have ha2 : a.1 = a.2 := by
          have h := ha'.2.2
          simp only [Nat.cast_zero] at h
          have h2 : (a.1 : ℤ) = (a.2 : ℤ) :=
            sub_eq_zero.mp (abs_eq_zero.mp h)
          exact_mod_cast h2
        have hb2 : b.1 = b.2 := by
          have h := hb'.2.2
          simp only [Nat.cast_zero] at h
          have h2 : (b.1 : ℤ) = (b.2 : ℤ) :=
            sub_eq_zero.mp (abs_eq_zero.mp h)
          exact_mod_cast h2
        have hab' : a.1 = b.1 := hab
        exact Prod.ext_iff.mpr ⟨hab', by omega⟩
      · intro x hx
        have hx' : x < m := Finset.mem_range.mp hx
        refine ⟨(x, x), ?_, rfl⟩
        have : (x, x) ∈ absPairs m 0 := by
          rw [mem_absPairs]
          exact ⟨hx', hx', by simp⟩
        exact this
    · rw [Finset.card_range]
  · simp only [hs0, if_false]
    set A : Finset (ℕ × ℕ) :=
      (Finset.range (m - s)).image (fun x => (x, x + s)) with hA
    set B : Finset (ℕ × ℕ) :=
      (Finset.range (m - s)).image (fun x => (x + s, x)) with hB
    have hunion : absPairs m s = A ∪ B := by
      ext xy
      constructor
      · intro hxy
        rw [mem_absPairs] at hxy
        obtain ⟨hx, hy, habs⟩ := hxy
        rcases (abs_eq (Nat.cast_nonneg s)).mp habs with h | h
        · -- (x:ℤ) - y = s, so x = y + s and xy ∈ B
          have hxy' : xy.1 = xy.2 + s := by
            have hcast : (xy.1 : ℤ) = (xy.2 : ℤ) + (s : ℤ) := by linarith
            exact_mod_cast hcast
          apply Finset.mem_union.mpr
          apply Or.inr
          rw [hB]
          apply Finset.mem_image.mpr
          refine ⟨xy.2, Finset.mem_range.mpr (by omega), ?_⟩
          show (xy.2 + s, xy.2) = xy
          exact Prod.ext_iff.mpr ⟨hxy'.symm, rfl⟩
        · -- (x:ℤ) - y = -s, so y = x + s and xy ∈ A
          have hxy' : xy.2 = xy.1 + s := by
            have hcast : (xy.2 : ℤ) = (xy.1 : ℤ) + (s : ℤ) := by linarith
            exact_mod_cast hcast
          apply Finset.mem_union.mpr
          apply Or.inl
          rw [hA]
          apply Finset.mem_image.mpr
          refine ⟨xy.1, Finset.mem_range.mpr (by omega), ?_⟩
          show (xy.1, xy.1 + s) = xy
          exact Prod.ext_iff.mpr ⟨rfl, hxy'⟩
      · intro hxy
        rw [Finset.mem_union] at hxy
        rw [mem_absPairs]
        rcases hxy with h | h
        · rw [hA] at h
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
          rw [Finset.mem_range] at hx
          dsimp only []
          refine ⟨by omega, by omega, ?_⟩
          have hcast : ((x : ℤ) - ((x + s : ℕ) : ℤ)) = -(s : ℤ) := by
            push_cast
            ring
          rw [hcast, abs_neg, abs_of_nonneg (Nat.cast_nonneg s)]
        · rw [hB] at h
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
          rw [Finset.mem_range] at hx
          dsimp only []
          refine ⟨by omega, by omega, ?_⟩
          have hcast : (((x + s : ℕ) : ℤ) - (x : ℤ)) = (s : ℤ) := by
            push_cast
            ring
          rw [hcast, abs_of_nonneg (Nat.cast_nonneg s)]
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro xy hxyA hxyB
      rw [hA] at hxyA
      rw [hB] at hxyB
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hxyA
      obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hxyB
      have h1 : y + s = x := congrArg Prod.fst hy
      have h2 : y = x + s := congrArg Prod.snd hy
      omega
    have hcardA : A.card = m - s := by
      rw [hA, Finset.card_image_of_injOn]
      · exact Finset.card_range
      · intro a _ b _ hab
        exact congrArg Prod.fst hab
    have hcardB : B.card = m - s := by
      rw [hB, Finset.card_image_of_injOn]
      · exact Finset.card_range
      · intro a _ b _ hab
        have h1 : a + s = b + s := congrArg Prod.fst hab
        omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcardA, hcardB]
    omega

/-! ## Fiber structure lemmas

Each says exactly what a pair in a given multiplicity fiber looks
like; the multiplicity computations are then bijections onto
explicit index sets. The row gap is forced by the value's band:
a gap ≥ 1 contributes ≥ 4m², gap 2 contributes ≥ 16m², gap 0
contributes < m². -/

theorem fiber_H_structure {m : ℕ} (hm : 2 ≤ m) {s : ℕ} (hs1 : 1 ≤ s)
    (hsm : s < m) {pq : (ℕ × ℕ) × (ℕ × ℕ)} (hpq : pq ∈ pairs m)
    (hval : sqDist m pq.1 pq.2 = (s : ℤ) ^ 2) :
    pq.2.1 = pq.1.1 ∧ pq.2.2 = pq.1.2 + s ∧ pq.1.2 + s < m := by
  rw [mem_pairs] at hpq
  obtain ⟨⟨hr1, hx1⟩, ⟨hr2, hx2⟩, hlex⟩ := hpq
  have hle : pq.1.1 ≤ pq.2.1 := by
    rcases hlex with h | ⟨h, -⟩ <;> omega
  obtain ⟨t, ht_lt, ht_sq, hform⟩ := sqDist_form (p := pq.1) (q := pq.2)
    (by rw [mem_pts]; exact ⟨hr1, hx1⟩)
    (by rw [mem_pts]; exact ⟨hr2, hx2⟩) hle
  have hs2 : (s : ℤ) ^ 2 < (m : ℤ) ^ 2 :=
    sq_lt_sq_of_lt (Nat.cast_nonneg s) (by exact_mod_cast hsm)
  have hgap0 : pq.2.1 - pq.1.1 = 0 := by
    by_contra hne
    have hg1 : (1 : ℤ) ≤ ((pq.2.1 - pq.1.1 : ℕ) : ℤ) ^ 2 := by
      apply one_le_sq_of_one_le
      have h1 : 1 ≤ pq.2.1 - pq.1.1 := by omega
      exact_mod_cast h1
    have hge : 4 * (m : ℤ) ^ 2 ≤ sqDist m pq.1 pq.2 := by
      rw [hform]
      have hsq : (0 : ℤ) ≤ (t : ℤ) ^ 2 := sq_nonneg _
      have hmul : (1 : ℤ) * (4 * (m : ℤ) ^ 2)
          ≤ ((pq.2.1 - pq.1.1 : ℕ) : ℤ) ^ 2 * (4 * (m : ℤ) ^ 2) :=
        mul_le_mul_of_nonneg_right hg1 (by positivity)
      linarith
    rw [hval] at hge
    linarith [hs2, hge, sq_nonneg (m : ℤ)]
  have hrows : pq.2.1 = pq.1.1 := by omega
  have hxlt : pq.1.2 < pq.2.2 := by
    rcases hlex with h | ⟨-, h⟩
    · omega
    · exact h
  have ht_eq : t = pq.2.2 - pq.1.2 := by
    have h1 : ((pq.2.2 - pq.1.2 : ℕ) : ℤ) ^ 2 = (t : ℤ) ^ 2 := by
      rw [Nat.cast_sub (le_of_lt hxlt), ← neg_sub (pq.1.2 : ℤ) (pq.2.2 : ℤ),
        neg_sq]
      exact ht_sq
    exact (sq_inj_nat h1).symm
  have hts : t = s := by
    have hterm : ((pq.2.1 - pq.1.1 : ℕ) : ℤ) ^ 2 * (4 * (m : ℤ) ^ 2) = 0 := by
      rw [hgap0]
      push_cast
      ring
    have h2 : (t : ℤ) ^ 2 = (s : ℤ) ^ 2 := by
      rw [hform, hterm, add_zero] at hval
      exact hval
    exact sq_inj_nat h2
  refine ⟨hrows, by omega, by omega⟩

theorem fiber_G1_structure {m : ℕ} (hm : 2 ≤ m) {s : ℕ} (hsm : s < m)
    {pq : (ℕ × ℕ) × (ℕ × ℕ)} (hpq : pq ∈ pairs m)
    (hval : sqDist m pq.1 pq.2 = (s : ℤ) ^ 2 + 4 * (m : ℤ) ^ 2) :
    pq.2.1 = pq.1.1 + 1 ∧ |(pq.1.2 : ℤ) - (pq.2.2 : ℤ)| = (s : ℤ) := by
  rw [mem_pairs] at hpq
  obtain ⟨⟨hr1, hx1⟩, ⟨hr2, hx2⟩, hlex⟩ := hpq
  have hle : pq.1.1 ≤ pq.2.1 := by
    rcases hlex with h | ⟨h, -⟩ <;> omega
  obtain ⟨t, ht_lt, ht_sq, hform⟩ := sqDist_form (p := pq.1) (q := pq.2)
    (by rw [mem_pts]; exact ⟨hr1, hx1⟩)
    (by rw [mem_pts]; exact ⟨hr2, hx2⟩) hle
  have hmZ : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hm4 : (4 : ℤ) ≤ (m : ℤ) ^ 2 := by
    have h := mul_nonneg (sub_nonneg.mpr hmZ)
      (show (0 : ℤ) ≤ (m : ℤ) + 2 by linarith)
    nlinarith [h]
  have ht2 : (t : ℤ) ^ 2 < (m : ℤ) ^ 2 :=
    sq_lt_sq_of_lt (Nat.cast_nonneg t) (by exact_mod_cast ht_lt)
  have hs2 : (s : ℤ) ^ 2 < (m : ℤ) ^ 2 :=
    sq_lt_sq_of_lt (Nat.cast_nonneg s) (by exact_mod_cast hsm)
  have hval_lo : 4 * (m : ℤ) ^ 2 ≤ sqDist m pq.1 pq.2 := by
    rw [hval]
    have hsq : (0 : ℤ) ≤ (s : ℤ) ^ 2 := sq_nonneg _
    linarith
  have hval_hi : sqDist m pq.1 pq.2 < 5 * (m : ℤ) ^ 2 := by
    rw [hval]
    linarith [hs2]
  have hgap : pq.2.1 - pq.1.1 = 1 := by
    rcases (by omega : pq.2.1 - pq.1.1 = 0 ∨ pq.2.1 - pq.1.1 = 1
        ∨ pq.2.1 - pq.1.1 = 2) with h | h | h
    · exfalso
      have hterm : ((pq.2.1 - pq.1.1 : ℕ) : ℤ) ^ 2 * (4 * (m : ℤ) ^ 2) = 0 := by
        rw [h]
        push_cast
        ring
      have hv : sqDist m pq.1 pq.2 = (t : ℤ) ^ 2 := by
        rw [hform, hterm, add_zero]
      linarith [ht2, hval_lo, hv, sq_nonneg (m : ℤ)]
    · exact h
    · exfalso
      have hterm : ((pq.2.1 - pq.1.1 : ℕ) : ℤ) ^ 2 * (4 * (m : ℤ) ^ 2)
          = 16 * (m : ℤ) ^ 2 := by
        rw [h]
        push_cast
        ring
      have hv : sqDist m pq.1 pq.2 = (t : ℤ) ^ 2 + 16 * (m : ℤ) ^ 2 := by
        rw [hform, hterm]
      have hsq : (0 : ℤ) ≤ (t : ℤ) ^ 2 := sq_nonneg _
      linarith [hval_hi, hv, hsq, hm4]
  have hterm : ((pq.2.1 - pq.1.1 : ℕ) : ℤ) ^ 2 * (4 * (m : ℤ) ^ 2)
      = 4 * (m : ℤ) ^ 2 := by
    rw [hgap]
    push_cast
    ring
  have hts : t = s := by
    have hv : sqDist m pq.1 pq.2 = (t : ℤ) ^ 2 + 4 * (m : ℤ) ^ 2 := by
      rw [hform, hterm]
    have h2 : (t : ℤ) ^ 2 = (s : ℤ) ^ 2 := by
      rw [hv] at hval
      linarith
    exact sq_inj_nat h2
  constructor
  · omega
  · have habs : |(pq.1.2 : ℤ) - (pq.2.2 : ℤ)| = (t : ℤ) := by
      have h1 : |(pq.1.2 : ℤ) - (pq.2.2 : ℤ)| = |(t : ℤ)| :=
        sq_eq_sq_iff_abs_eq_abs.mp ht_sq
      rwa [abs_of_nonneg (Nat.cast_nonneg t)] at h1
    rw [habs, hts]

theorem fiber_G2_structure {m : ℕ} (hm : 2 ≤ m) {s : ℕ} (hsm : s < m)
    {pq : (ℕ × ℕ) × (ℕ × ℕ)} (hpq : pq ∈ pairs m)
    (hval : sqDist m pq.1 pq.2 = (s : ℤ) ^ 2 + 16 * (m : ℤ) ^ 2) :
    pq.1.1 = 0 ∧ pq.2.1 = 2 ∧ |(pq.1.2 : ℤ) - (pq.2.2 : ℤ)| = (s : ℤ) := by
  rw [mem_pairs] at hpq
  obtain ⟨⟨hr1, hx1⟩, ⟨hr2, hx2⟩, hlex⟩ := hpq
  have hle : pq.1.1 ≤ pq.2.1 := by
    rcases hlex with h | ⟨h, -⟩ <;> omega
  obtain ⟨t, ht_lt, ht_sq, hform⟩ := sqDist_form (p := pq.1) (q := pq.2)
    (by rw [mem_pts]; exact ⟨hr1, hx1⟩)
    (by rw [mem_pts]; exact ⟨hr2, hx2⟩) hle
  have hmZ : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hm4 : (4 : ℤ) ≤ (m : ℤ) ^ 2 := by
    have h := mul_nonneg (sub_nonneg.mpr hmZ)
      (show (0 : ℤ) ≤ (m : ℤ) + 2 by linarith)
    nlinarith [h]
  have ht2 : (t : ℤ) ^ 2 < (m : ℤ) ^ 2 :=
    sq_lt_sq_of_lt (Nat.cast_nonneg t) (by exact_mod_cast ht_lt)
  have hs2 : (s : ℤ) ^ 2 < (m : ℤ) ^ 2 :=
    sq_lt_sq_of_lt (Nat.cast_nonneg s) (by exact_mod_cast hsm)
  have hval_lo : 16 * (m : ℤ) ^ 2 ≤ sqDist m pq.1 pq.2 := by
    rw [hval]
    have hsq : (0 : ℤ) ≤ (s : ℤ) ^ 2 := sq_nonneg _
    linarith
  have hval_hi : sqDist m pq.1 pq.2 < 17 * (m : ℤ) ^ 2 := by
    rw [hval]
    linarith [hs2]
  have hgap : pq.2.1 - pq.1.1 = 2 := by
    rcases (by omega : pq.2.1 - pq.1.1 = 0 ∨ pq.2.1 - pq.1.1 = 1
        ∨ pq.2.1 - pq.1.1 = 2) with h | h | h
    · exfalso
      have hterm : ((pq.2.1 - pq.1.1 : ℕ) : ℤ) ^ 2 * (4 * (m : ℤ) ^ 2) = 0 := by
        rw [h]
        push_cast
        ring
      have hv : sqDist m pq.1 pq.2 = (t : ℤ) ^ 2 := by
        rw [hform, hterm, add_zero]
      linarith [ht2, hval_lo, hv, sq_nonneg (m : ℤ)]
    · exfalso
      have hterm : ((pq.2.1 - pq.1.1 : ℕ) : ℤ) ^ 2 * (4 * (m : ℤ) ^ 2)
          = 4 * (m : ℤ) ^ 2 := by
        rw [h]
        push_cast
        ring
      have hv : sqDist m pq.1 pq.2 = (t : ℤ) ^ 2 + 4 * (m : ℤ) ^ 2 := by
        rw [hform, hterm]
      have hsq : (0 : ℤ) ≤ (t : ℤ) ^ 2 := sq_nonneg _
      linarith [hval_lo, hv, ht2, sq_nonneg (m : ℤ)]
    · exact h
  have hterm : ((pq.2.1 - pq.1.1 : ℕ) : ℤ) ^ 2 * (4 * (m : ℤ) ^ 2)
      = 16 * (m : ℤ) ^ 2 := by
    rw [hgap]
    push_cast
    ring
  have hts : t = s := by
    have hv : sqDist m pq.1 pq.2 = (t : ℤ) ^ 2 + 16 * (m : ℤ) ^ 2 := by
      rw [hform, hterm]
    have h2 : (t : ℤ) ^ 2 = (s : ℤ) ^ 2 := by
      rw [hv] at hval
      linarith
    exact sq_inj_nat h2
  refine ⟨by omega, by omega, ?_⟩
  have habs : |(pq.1.2 : ℤ) - (pq.2.2 : ℤ)| = (t : ℤ) := by
    have h1 : |(pq.1.2 : ℤ) - (pq.2.2 : ℤ)| = |(t : ℤ)| :=
      sq_eq_sq_iff_abs_eq_abs.mp ht_sq
    rwa [abs_of_nonneg (Nat.cast_nonneg t)] at h1
  rw [habs, hts]

/-! ## Multiplicity formulas

Each fiber is put in bijection with an explicit index set:
- `H`-fiber over `s²` (s ≥ 1): `(row, left endpoint)` ∈
  `range 3 ×ˢ range (m - s)` — card `3 * (m - s)`.
- `G1`-fiber over `s² + 4m²`: `(lower row, (x, y))` ∈
  `range 2 ×ˢ absPairs m s` — card `2 * card (absPairs m s)`.
- `G2`-fiber over `s² + 16m²`: `(x, y)` ∈ `absPairs m s`. -/

theorem mult_H {m : ℕ} (hm : 2 ≤ m) {s : ℕ} (hs1 : 1 ≤ s) (hsm : s < m) :
    mult m ((s : ℤ) ^ 2) = 3 * (m - s) := by
  unfold mult
  trans (Finset.range 3 ×ˢ Finset.range (m - s)).card
  · apply Finset.card_bij (fun pq : (ℕ × ℕ) × (ℕ × ℕ) => (pq.1.1, pq.1.2))
    · intro pq hpq
      have hpq' : pq ∈ (pairs m).filter
          (fun pq => sqDist m pq.1 pq.2 = (s : ℤ) ^ 2) := hpq
      rw [Finset.mem_filter] at hpq'
      obtain ⟨hpairs, hval⟩ := hpq'
      obtain ⟨hrows, hx2, hxm⟩ := fiber_H_structure hm hs1 hsm hpairs hval
      rw [mem_pairs] at hpairs
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hpairs.1.1, Finset.mem_range.mpr (by omega)⟩
    · intro a ha b hb hab
      have ha' : a ∈ (pairs m).filter
          (fun pq => sqDist m pq.1 pq.2 = (s : ℤ) ^ 2) := ha
      have hb' : b ∈ (pairs m).filter
          (fun pq => sqDist m pq.1 pq.2 = (s : ℤ) ^ 2) := hb
      rw [Finset.mem_filter] at ha' hb'
      obtain ⟨ha_rows, ha_x2, ha_xm⟩ := fiber_H_structure hm hs1 hsm ha'.1 ha'.2
      obtain ⟨hb_rows, hb_x2, hb_xm⟩ := fiber_H_structure hm hs1 hsm hb'.1 hb'.2
      have hab1 : a.1.1 = b.1.1 := congrArg Prod.fst hab
      have hab2 : a.1.2 = b.1.2 := congrArg Prod.snd hab
      refine Prod.ext_iff.mpr ⟨Prod.ext_iff.mpr ⟨hab1, hab2⟩,
        Prod.ext_iff.mpr ⟨by omega, by omega⟩⟩
    · intro rc hrc
      have hrc' : rc ∈ Finset.range 3 ×ˢ Finset.range (m - s) := hrc
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hrc'
      obtain ⟨hr, hx⟩ := hrc'
      refine ⟨((rc.1, rc.2), (rc.1, rc.2 + s)), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨mem_pairs_witness hr (by omega) hr (by omega)
          (Or.inr ⟨rfl, by omega⟩), ?_⟩
        show sqDist m (rc.1, rc.2) (rc.1, rc.2 + s) = (s : ℤ) ^ 2
        show ((rc.2 : ℤ) - ((rc.2 + s : ℕ) : ℤ)) ^ 2
            + ((rc.1 : ℤ) - (rc.1 : ℤ)) ^ 2 * (4 * (m : ℤ) ^ 2) = (s : ℤ) ^ 2
        have hcast : ((rc.2 : ℤ) - ((rc.2 + s : ℕ) : ℤ)) = -(s : ℤ) := by
          push_cast
          ring
        rw [hcast]
        simp [neg_sq]
      · rfl
  · rw [Finset.card_product, Finset.card_range, Finset.card_range]

theorem mult_G1 {m : ℕ} (hm : 2 ≤ m) {s : ℕ} (hsm : s < m) :
    mult m ((s : ℤ) ^ 2 + 4 * (m : ℤ) ^ 2)
      = if s = 0 then 2 * m else 4 * (m - s) := by
  have hcard : mult m ((s : ℤ) ^ 2 + 4 * (m : ℤ) ^ 2)
      = 2 * (absPairs m s).card := by
    unfold mult
    trans (Finset.range 2 ×ˢ absPairs m s).card
    · apply Finset.card_bij
        (fun pq : (ℕ × ℕ) × (ℕ × ℕ) => (pq.1.1, (pq.1.2, pq.2.2)))
      · intro pq hpq
        have hpq' : pq ∈ (pairs m).filter
            (fun pq => sqDist m pq.1 pq.2 = (s : ℤ) ^ 2 + 4 * (m : ℤ) ^ 2) := hpq
        rw [Finset.mem_filter] at hpq'
        obtain ⟨hpairs, hval⟩ := hpq'
        obtain ⟨hrow, habs⟩ := fiber_G1_structure hm hsm hpairs hval
        rw [mem_pairs] at hpairs
        obtain ⟨⟨hr1, hx1⟩, ⟨hr2, hx2⟩, -⟩ := hpairs
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          mem_absPairs.mpr ⟨hx1, hx2, habs⟩⟩
      · intro a ha b hb hab
        have ha' : a ∈ (pairs m).filter
            (fun pq => sqDist m pq.1 pq.2 = (s : ℤ) ^ 2 + 4 * (m : ℤ) ^ 2) := ha
        have hb' : b ∈ (pairs m).filter
            (fun pq => sqDist m pq.1 pq.2 = (s : ℤ) ^ 2 + 4 * (m : ℤ) ^ 2) := hb
        rw [Finset.mem_filter] at ha' hb'
        obtain ⟨ha_row, -⟩ := fiber_G1_structure hm hsm ha'.1 ha'.2
        obtain ⟨hb_row, -⟩ := fiber_G1_structure hm hsm hb'.1 hb'.2
        have hab1 : a.1.1 = b.1.1 := congrArg Prod.fst hab
        have hab2 : a.1.2 = b.1.2 := congrArg (fun z => z.2.1) hab
        have hab3 : a.2.2 = b.2.2 := congrArg (fun z => z.2.2) hab
        refine Prod.ext_iff.mpr ⟨Prod.ext_iff.mpr ⟨hab1, hab2⟩,
          Prod.ext_iff.mpr ⟨by omega, hab3⟩⟩
      · intro rc hrc
        have hrc' : rc ∈ Finset.range 2 ×ˢ absPairs m s := hrc
        rw [Finset.mem_product, Finset.mem_range] at hrc'
        obtain ⟨hr, hxy⟩ := hrc'
        rw [mem_absPairs] at hxy
        obtain ⟨hx, hy, habs⟩ := hxy
        refine ⟨((rc.1, rc.2.1), (rc.1 + 1, rc.2.2)), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨mem_pairs_witness (by omega) hx (by omega) hy
            (Or.inl (by omega)), ?_⟩
          show sqDist m (rc.1, rc.2.1) (rc.1 + 1, rc.2.2)
              = (s : ℤ) ^ 2 + 4 * (m : ℤ) ^ 2
          show ((rc.2.1 : ℤ) - (rc.2.2 : ℤ)) ^ 2
              + ((rc.1 : ℤ) - ((rc.1 + 1 : ℕ) : ℤ)) ^ 2 * (4 * (m : ℤ) ^ 2)
              = (s : ℤ) ^ 2 + 4 * (m : ℤ) ^ 2
          have hsq : ((rc.2.1 : ℤ) - (rc.2.2 : ℤ)) ^ 2 = (s : ℤ) ^ 2 := by
            have h := congrArg (fun z : ℤ => z ^ 2) habs
            simpa [sq_abs] using h
          have hr1 : ((rc.1 : ℤ) - ((rc.1 + 1 : ℕ) : ℤ)) = -1 := by
            push_cast
            ring
          rw [hsq, hr1]
          ring
        · rfl
    · rw [Finset.card_product, Finset.card_range]
  rw [hcard, card_absPairs]
  by_cases hs0 : s = 0
  · rw [if_pos hs0, if_pos hs0]
  · rw [if_neg hs0, if_neg hs0]
    omega

theorem mult_G2 {m : ℕ} (hm : 2 ≤ m) {s : ℕ} (hsm : s < m) :
    mult m ((s : ℤ) ^ 2 + 16 * (m : ℤ) ^ 2)
      = if s = 0 then m else 2 * (m - s) := by
  have hcard : mult m ((s : ℤ) ^ 2 + 16 * (m : ℤ) ^ 2)
      = (absPairs m s).card := by
    unfold mult
    apply Finset.card_bij (fun pq : (ℕ × ℕ) × (ℕ × ℕ) => (pq.1.2, pq.2.2))
    · intro pq hpq
      have hpq' : pq ∈ (pairs m).filter
          (fun pq => sqDist m pq.1 pq.2 = (s : ℤ) ^ 2 + 16 * (m : ℤ) ^ 2) := hpq
      rw [Finset.mem_filter] at hpq'
      obtain ⟨hpairs, hval⟩ := hpq'
      obtain ⟨-, -, habs⟩ := fiber_G2_structure hm hsm hpairs hval
      rw [mem_pairs] at hpairs
      obtain ⟨⟨hr1, hx1⟩, ⟨hr2, hx2⟩, -⟩ := hpairs
      exact mem_absPairs.mpr ⟨hx1, hx2, habs⟩
    · intro a ha b hb hab
      have ha' : a ∈ (pairs m).filter
          (fun pq => sqDist m pq.1 pq.2 = (s : ℤ) ^ 2 + 16 * (m : ℤ) ^ 2) := ha
      have hb' : b ∈ (pairs m).filter
          (fun pq => sqDist m pq.1 pq.2 = (s : ℤ) ^ 2 + 16 * (m : ℤ) ^ 2) := hb
      rw [Finset.mem_filter] at ha' hb'
      obtain ⟨ha_r1, ha_r2, -⟩ := fiber_G2_structure hm hsm ha'.1 ha'.2
      obtain ⟨hb_r1, hb_r2, -⟩ := fiber_G2_structure hm hsm hb'.1 hb'.2
      have hab1 : a.1.2 = b.1.2 := congrArg Prod.fst hab
      have hab2 : a.2.2 = b.2.2 := congrArg Prod.snd hab
      refine Prod.ext_iff.mpr ⟨Prod.ext_iff.mpr ⟨by omega, hab1⟩,
        Prod.ext_iff.mpr ⟨by omega, hab2⟩⟩
    · intro xy hxy
      have hxy' : xy ∈ absPairs m s := hxy
      rw [mem_absPairs] at hxy'
      obtain ⟨hx, hy, habs⟩ := hxy'
      refine ⟨((0, xy.1), (2, xy.2)), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨mem_pairs_witness (by norm_num) hx (by norm_num) hy
          (Or.inl (by norm_num)), ?_⟩
        show sqDist m (0, xy.1) (2, xy.2) = (s : ℤ) ^ 2 + 16 * (m : ℤ) ^ 2
        show ((xy.1 : ℤ) - (xy.2 : ℤ)) ^ 2
            + ((0 : ℤ) - (2 : ℤ)) ^ 2 * (4 * (m : ℤ) ^ 2)
            = (s : ℤ) ^ 2 + 16 * (m : ℤ) ^ 2
        have hsq : ((xy.1 : ℤ) - (xy.2 : ℤ)) ^ 2 = (s : ℤ) ^ 2 := by
          have h := congrArg (fun z : ℤ => z ^ 2) habs
          simpa [sq_abs] using h
        rw [hsq]
        ring
      · rfl
  rw [hcard, card_absPairs]

/-! ## Rarity classification

Horizontal and outer-gap values are always rare; an adjacent-gap
value `t² + 4m²` (with `t < m`) is heavy iff `1 ≤ t` and `4t < m`
(at `t = 0` its multiplicity is `2m ≤ 3m`; for `t ≥ 1` it is
`4(m - t) > 3m ⟺ 4t < m`). -/

theorem rare_of_H {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (ht1 : 1 ≤ t) (htm : t < m) :
    mult m ((t : ℤ) ^ 2) ≤ 3 * m := by
  rw [mult_H hm ht1 htm]
  omega

theorem rare_of_G2 {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (htm : t < m) :
    mult m ((t : ℤ) ^ 2 + 16 * (m : ℤ) ^ 2) ≤ 3 * m := by
  rw [mult_G2 hm htm]
  by_cases ht0 : t = 0
  · rw [if_pos ht0]
    omega
  · rw [if_neg ht0]
    omega

theorem heavy_G1_iff {m : ℕ} (hm : 2 ≤ m) {t : ℕ} (htm : t < m) :
    (¬ mult m ((t : ℤ) ^ 2 + 4 * (m : ℤ) ^ 2) ≤ 3 * m)
      ↔ 1 ≤ t ∧ 4 * t < m := by
  rw [mult_G1 hm htm]
  by_cases ht0 : t = 0
  · rw [if_pos ht0]
    constructor <;> intro h <;> omega
  · rw [if_neg ht0]
    constructor <;> intro h <;> omega

/-- The heavy values are exactly the adjacent-gap values
`t² + 4m²` with `1 ≤ t < m` and `4t < m`. -/
theorem heavy_eq {m : ℕ} (hm : 2 ≤ m) :
    (D2 m).filter (fun v => ¬ mult m v ≤ 3 * m)
      = ((Finset.Ico 1 m).filter (fun t : ℕ => 4 * t < m)).image
          (fun t : ℕ => (t : ℤ) ^ 2 + 4 * (m : ℤ) ^ 2) := by
  ext v
  constructor
  · intro hv
    rw [Finset.mem_filter] at hv
    obtain ⟨hvD, hvheavy⟩ := hv
    rw [D2_eq hm] at hvD
    rcases Finset.mem_union.mp hvD with h | h
    · rcases Finset.mem_union.mp h with hH | hG1
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hH
        rw [Finset.mem_Ico] at ht
        exfalso
        exact hvheavy (rare_of_H hm ht.1 ht.2)
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hG1
        rw [Finset.mem_range] at ht
        have hth : 1 ≤ t ∧ 4 * t < m := (heavy_G1_iff hm ht).mp hvheavy
        exact Finset.mem_image.mpr
          ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hth.1, ht⟩, hth.2⟩, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
      rw [Finset.mem_range] at ht
      exfalso
      exact hvheavy (rare_of_G2 hm ht)
  · intro hv
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_filter, Finset.mem_Ico] at ht
    obtain ⟨⟨ht1, htm⟩, ht4⟩ := ht
    rw [Finset.mem_filter]
    constructor
    · rw [D2_eq hm]
      apply Finset.mem_union.mpr
      apply Or.inl
      apply Finset.mem_union.mpr
      apply Or.inr
      exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr htm, rfl⟩
    · exact (heavy_G1_iff hm htm).mpr ⟨ht1, ht4⟩

/-- The heavy count: `#{(t) : 1 ≤ t ∧ 4t < m} = ⌈m/4⌉ - 1`, with the
ceiling pinned as `(m + 3) / 4`. The set identity is proved by
`omega` (it handles Nat division by a literal). -/
theorem heavy_card {m : ℕ} (hm : 2 ≤ m) :
    ((D2 m).filter (fun v => ¬ mult m v ≤ 3 * m)).card
      = (m + 3) / 4 - 1 := by
  rw [heavy_eq hm]
  have hinj : Set.InjOn (fun t : ℕ => (t : ℤ) ^ 2 + 4 * (m : ℤ) ^ 2)
      ((Finset.Ico 1 m).filter (fun t : ℕ => 4 * t < m)) := by
    intro a _ b _ h
    change (a : ℤ) ^ 2 + 4 * (m : ℤ) ^ 2 = (b : ℤ) ^ 2 + 4 * (m : ℤ) ^ 2 at h
    have h2 : (a : ℤ) ^ 2 = (b : ℤ) ^ 2 := by linarith
    exact sq_inj_nat h2
  rw [Finset.card_image_of_injOn hinj]
  have hset : (Finset.Ico 1 m).filter (fun t : ℕ => 4 * t < m)
      = Finset.Ico 1 ((m + 3) / 4) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [hset, Nat.card_Ico]

/-- `(m + 3) / 4` in Nat division is `⌈m/4⌉₊`. -/
theorem ceil_four_eq (m : ℕ) : Nat.ceil ((m : ℚ) / 4) = (m + 3) / 4 := by
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℚ) < 4)]
    have h : m ≤ ((m + 3) / 4) * 4 := by omega
    exact_mod_cast h
  · have h1 : (m + 3) / 4 - 1 < Nat.ceil ((m : ℚ) / 4) := by
      rw [Nat.lt_ceil, lt_div_iff₀ (by norm_num : (0 : ℚ) < 4)]
      have h : ((m + 3) / 4 - 1) * 4 < m := by omega
      exact_mod_cast h
    omega

/-! ## Main theorems -/

/-- **Three-lines formula** (L8): for three aligned rows of `m`
points at heights `0, 2m, 4m` (`n = 3m` points), the number of rare
squared distances is `3m - (m + 3) / 4`, for every `m ≥ 2`. -/
theorem three_lines_formula (m : ℕ) (hm : 2 ≤ m) :
    rareCount m = 3 * m - (m + 3) / 4 := by
  have hsum := Finset.filter_card_add_filter_neg_card_eq_card
    (p := fun v => mult m v ≤ 3 * m) (s := D2 m)
  change ((D2 m).filter (fun v => mult m v ≤ 3 * m)).card
      + ((D2 m).filter (fun v => ¬ mult m v ≤ 3 * m)).card = (D2 m).card at hsum
  rw [card_D2 hm, heavy_card hm] at hsum
  unfold rareCount
  omega

/-- The formula in the ceiling form of LEMMA_GRAPH (L8):
`R = 3m - ⌈m/4⌉₊`. -/
theorem three_lines (m : ℕ) (hm : 2 ≤ m) :
    rareCount m = 3 * m - Nat.ceil ((m : ℚ) / 4) := by
  rw [ceil_four_eq, three_lines_formula m hm]

end ThreeLinesL8
