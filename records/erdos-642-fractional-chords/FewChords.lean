import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Walk.Chord
import Mathlib.Data.Fintype.Perm
-- SPDX-License-Identifier: Apache-2.0
/-!
# Few chords on cycles with arbitrarily large average degree and girth

Tanmay Patil with OpenAI Codex, 20 December 2026.

This is a shorter proof of a known disproof, with an arbitrarily small
chord fraction. Shubham Milind Phal and Gemini proved the original
disproof first. See https://github.com/lefttosolve2/open-math-agents/pull/200886
and the Apache-2.0 source acknowledged below. Their matching lemma,
distance coloring and local sparsity estimates are adapted here.

For the fixed-fraction extension see Cinna Davis with OpenAI Codex,
https://itsdavis.com/solved-conjectures/results/linear-chord-fraction/proof/
and the related manuscript https://doi.org/10.5281/zenodo.25123338 .
Xiaolin Wang's https://arxiv.org/abs/2612.28629 gives quantitative bounds.

After the matching estimates the new argument tracks arbitrary bounded
degree witnesses F inside each vertex set W. A vertex of F with fewer
than two neighbors in W incurs a cost depending on its side. In a small
set each used attachment consumes either a large ball or such a vertex.
In a large set, vertices of the new right part need internal edges unless
they pay the larger cost. The new left part bounds the number of those
edges. This gives ThinTwo in one step. The choice of a uniform size
threshold for a full distance-coloring round is proved in many_cells.
-/
/-
Adapted from Shubham Milind Phal and Gemini, Erdos642.lean,
https://github.com/shubhamphal/erdos-642/blob/c5de51e822b34a7128a7620ee8d7655c32449dd3/Erdos642.lean
under Apache-2.0 (see LICENSE). The opening section retains the random matching, component
counting, distance coloring and sparsity transport arguments. The module,
imports, visibility and namespace have changed for reuse with Lean 4.33.1.
The rest of this file contains new proofs and applications.
Modifications by Tanmay Patil with OpenAI Codex, 20 December 2026.
-/

namespace Light
def IsSumBipartite {A B : Type*} (G : SimpleGraph (A ⊕ B)) : Prop :=
  (∀ a₁ a₂ : A, ¬ G.Adj (Sum.inl a₁) (Sum.inl a₂)) ∧
    (∀ b₁ b₂ : B, ¬ G.Adj (Sum.inr b₁) (Sum.inr b₂))

def sumFinset {A B : Type*} [DecidableEq A] [DecidableEq B]
    (S₀ : Finset A) (B₀ : Finset B) : Finset (A ⊕ B) :=
  S₀.map Function.Embedding.inl ∪ B₀.map Function.Embedding.inr

open scoped Classical in
noncomputable def bipEdgeCount {A B : Type*} (G : SimpleGraph (A ⊕ B))
    (S₀ : Finset A) (B₀ : Finset B) : ℕ :=
  ((S₀ ×ˢ B₀).filter fun ab => G.Adj (Sum.inl ab.1) (Sum.inr ab.2)).card

open scoped Classical in
noncomputable def inducedEdgeCount {V : Type*} (G : SimpleGraph V) (W : Finset V) : ℕ :=
  (G.induce (W : Set V)).edgeFinset.card

open scoped Classical in
def IsTreeSparse {V : Type*} (G : SimpleGraph V) (τ ε : ℚ) : Prop :=
  ∀ W : Finset V, W.Nonempty → (W.card : ℚ) ≤ τ →
    (G.induce (W : Set V)).Connected →
    inducedEdgeCount G W ≤ W.card - 1 + Nat.floor (ε * (W.card : ℚ))

theorem one_sub_mul_le_pow {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ L : ℕ, 1 - (L : ℚ) * x ≤ (1 - x) ^ L
  | 0 => by simp
  | L + 1 => by
      have h2 := mul_le_mul_of_nonneg_right (one_sub_mul_le_pow hx0 hx1 L) (sub_nonneg.mpr hx1)
      have h3 : 0 ≤ (L : ℚ) * (x * x) := mul_nonneg (Nat.cast_nonneg L) (mul_self_nonneg x)
      have _ := hx0; rw [pow_succ]; push_cast; linarith

section

open Finset SimpleGraph

lemma p642_fac2 : ∀ j : ℕ, 2 ^ (j - 1) ≤ j.factorial
  | 0 | 1 => by simp
  | j + 2 => by
      change 2 ^ (j + 1) ≤ (j + 2) * (j + 1).factorial; rw [pow_succ']
      exact Nat.mul_le_mul (by omega) (p642_fac2 (j + 1))

lemma p642_half : ∀ m : ℕ, ∑ k ∈ range m, ((1 / 2 : ℚ)) ^ k ≤ 2
  | 0 => by simp
  | m + 1 => by
      have ih := p642_half m
      have h : ∑ k ∈ range (m + 1), ((1 / 2 : ℚ)) ^ k =
          1 + (1 / 2) * ∑ k ∈ range m, ((1 / 2 : ℚ)) ^ k := by
        rw [sum_range_succ', pow_zero, mul_sum, add_comm]
        exact congrArg (1 + ·) (sum_congr rfl fun _ _ => pow_succ' _ _)
      linarith

lemma p642_gtail {a b n : ℕ} (han : n ≤ a) (hn : ((1 / 2 : ℚ)) ^ n * 2 < 1 / 8) :
    ∑ v ∈ Icc a b, ((1 / 2 : ℚ)) ^ v < 1 / 8 := by
  rcases lt_or_ge b a with _ | _
  · rw [Icc_eq_empty (by omega)]; norm_num
  · refine lt_of_le_of_lt ?_ hn
    have hbj : ∑ v ∈ Icc a b, ((1 / 2 : ℚ)) ^ v =
        ((1 / 2 : ℚ)) ^ a * ∑ k ∈ range (b - a + 1), ((1 / 2 : ℚ)) ^ k := by
      rw [mul_sum]; refine sum_bij (fun v _ => v - a)
        (fun v hv => mem_range.mpr (by have := mem_Icc.mp hv; omega))
        (fun _ hu _ hw _ => by have := mem_Icc.mp hu; have := mem_Icc.mp hw; omega)
        (fun k hk => ⟨a + k, mem_Icc.mpr (by have := mem_range.mp hk; omega), by omega⟩)
        (fun v hv => by rw [← pow_add, Nat.add_sub_of_le (mem_Icc.mp hv).1])
    rw [hbj]; exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) han)
      (p642_half _) (sum_nonneg fun _ _ => by positivity) (by positivity)

lemma p642_spow {s : ℕ} (hs : 1 ≤ s) : (s + 1) ^ s ≤ 3 * s ^ s := by
  have _ := hs
  suffices hq : ((s : ℚ) + 1) ^ s ≤ 3 * (s : ℚ) ^ s by exact_mod_cast hq
  have hbn : ((s : ℚ) + 1) ^ s = ∑ j ∈ range (s + 1), (s.choose j : ℚ) * (s : ℚ) ^ (s - j) := by
    rw [add_comm, add_pow]; exact sum_congr rfl fun _ _ => by simp [mul_comm]
  rw [hbn, sum_range_succ']; simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  have hsm' : ∑ k ∈ range s, (s.choose (k + 1) : ℚ) * (s : ℚ) ^ (s - (k + 1)) ≤
      (s : ℚ) ^ s * 2 := by
    refine (sum_le_sum fun k hk => ?_).trans (by
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (p642_half s) (by positivity))
    have hks : k + 1 ≤ s := Nat.succ_le_of_lt (mem_range.mp hk)
    have h1 : s.choose (k + 1) * 2 ^ k ≤ s ^ (k + 1) :=
      (Nat.mul_le_mul_left _ (p642_fac2 (k + 1))).trans
        (by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.descFactorial_le_pow s (k + 1))
    have h2 : s.choose (k + 1) * s ^ (s - (k + 1)) * 2 ^ k ≤ s ^ s :=
      calc s.choose (k + 1) * s ^ (s - (k + 1)) * 2 ^ k
          = s.choose (k + 1) * 2 ^ k * s ^ (s - (k + 1)) := by ring
        _ ≤ s ^ (k + 1) * s ^ (s - (k + 1)) := Nat.mul_le_mul_right _ h1
        _ = s ^ s := by rw [← pow_add, Nat.add_sub_of_le hks]
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact_mod_cast h2
  linarith

lemma p642_pfac : ∀ s : ℕ, 1 ≤ s → s ^ s ≤ 3 ^ s * s.factorial
  | 0, h => absurd h (by omega)
  | 1, _ => by norm_num
  | s + 2, _ => calc (s + 2) ^ (s + 2) = (s + 2) * (s + 2) ^ (s + 1) := pow_succ' _ _
      _ ≤ (s + 2) * (3 * (3 ^ (s + 1) * (s + 1).factorial)) := Nat.mul_le_mul_left _ <|
          (p642_spow (by omega)).trans <| Nat.mul_le_mul_left _
            (p642_pfac (s + 1) (by omega))
      _ = 3 ^ (s + 2) * (s + 2).factorial := by
          rw [pow_succ' 3 (s + 1), Nat.factorial_succ (s + 1)]; ring

lemma p642_chdiv (n s : ℕ) (hs : 1 ≤ s) :
    (n.choose s : ℚ) ≤ (3 * (n : ℚ) / (s : ℚ)) ^ s := by
  have hnt : n.choose s * s ^ s ≤ (3 * n) ^ s :=
    calc n.choose s * s ^ s ≤ n.choose s * (3 ^ s * s.factorial) :=
          Nat.mul_le_mul_left _ (p642_pfac s hs)
      _ = 3 ^ s * n.descFactorial s := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
      _ ≤ (3 * n) ^ s := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n s)
  rw [div_pow, le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (by omega)) s)]; exact_mod_cast hnt

lemma p642_div4 {c v : ℕ} (hc : 1 ≤ c) (hcv : c ≤ v) :
    ((v : ℚ) / (c : ℚ)) ^ c ≤ (4 : ℚ) ^ v := by
  have hds : ∏ j ∈ range c, (v + j) = c.factorial * (v + c - 1).choose c := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    exact prod_bij (fun j _ => c - 1 - j)
      (fun _ hj => mem_range.mpr (by have := mem_range.mp hj; omega))
      (fun _ ha _ hb _ => by have := mem_range.mp ha; have := mem_range.mp hb; omega)
      (fun k hk => by
        have := mem_range.mp hk; exact ⟨c - 1 - k, mem_range.mpr (by omega), by omega⟩)
      (fun _ hj => by have := mem_range.mp hj; omega)
  have hpd : v ^ c * c.factorial ≤ (v + c - 1).choose c * c ^ c * c.factorial := by
    rw [show v ^ c * c.factorial = ∏ j ∈ range c, (v * (j + 1)) by
        rw [prod_mul_distrib, prod_const, card_range, prod_range_add_one_eq_factorial],
      show (v + c - 1).choose c * c ^ c * c.factorial = ∏ j ∈ range c, (c * (v + j)) by
        rw [prod_mul_distrib, prod_const, card_range, hds]; ring]
    exact prod_le_prod' fun _ hj => by have := mem_range.mp hj; nlinarith
  have hch : (v + c - 1).choose c ≤ 4 ^ v := (Nat.choose_le_two_pow _ _).trans <|
    (Nat.pow_le_pow_right (by omega) (by omega : v + c - 1 ≤ 2 * v)).trans
      (by rw [pow_mul]; norm_num)
  rw [div_pow, div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (by omega)) c)]
  exact_mod_cast (Nat.le_of_mul_le_mul_right hpd c.factorial_pos).trans
    (Nat.mul_le_mul_right _ hch)

lemma rat_pow_le {x z : ℚ} {m d v : ℕ} (hx0 : 0 < x) (hxz : x ≤ z ^ m)
    (hz0 : 0 < z) (hz1 : z < 1) (hm : 1 ≤ m) (hmd : v ≤ m * d) : x ^ d ≤ z ^ v := by
  have hpm : (x ^ d) ^ m ≤ (z ^ v) ^ m :=
    calc (x ^ d) ^ m = x ^ (m * d) := by rw [← pow_mul, mul_comm]
      _ ≤ x ^ v := pow_le_pow_of_le_one hx0.le (hxz.trans (pow_le_one₀ hz0.le hz1.le)) hmd
      _ ≤ (z ^ v) ^ m := by
          rw [← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_left₀ hx0.le hxz v
  by_contra hlt
  exact not_lt_of_ge hpm (pow_lt_pow_left₀ (lt_of_not_ge hlt) (pow_nonneg hz0.le v) (by omega))

lemma p642_chmul : ∀ n₁ n₂ c₁ c₂ : ℕ,
    n₁.choose c₁ * n₂.choose c₂ ≤ (n₁ + n₂).choose (c₁ + c₂)
  | 0, _, 0, _ | 0, _, _ + 1, _ => by simp
  | n₁ + 1, n₂, 0, c₂ => by
      have h := p642_chmul n₁ n₂ 0 c₂; rw [Nat.choose_zero_right, one_mul, zero_add] at h ⊢
      exact h.trans (by rw [add_right_comm n₁ 1 n₂]; exact Nat.choose_le_succ (n₁ + n₂) c₂)
  | n₁ + 1, n₂, c₁ + 1, c₂ => by
      have h1 := p642_chmul n₁ n₂ c₁ c₂; have h2 := p642_chmul n₁ n₂ (c₁ + 1) c₂
      rw [show c₁ + 1 + c₂ = c₁ + c₂ + 1 by omega] at h2 ⊢
      rw [Nat.choose_succ_succ, add_mul, add_right_comm n₁ 1 n₂, Nat.choose_succ_succ]
      exact Nat.add_le_add h1 h2

lemma p642_sch (c : ℕ) :
    ∀ m : ℕ, ∑ j ∈ range m, j.choose c = m.choose (c + 1)
  | 0 => by simp
  | m + 1 => by rw [sum_range_succ, p642_sch c m, Nat.choose_succ_succ, add_comm]

lemma p642_fsub {N t : ℕ} (ht : 2 * t ≤ N) :
    (N - t).factorial * N ^ t ≤ 2 ^ t * N.factorial := by
  induction t with
  | zero => simp
  | succ k ih =>
      have hf : (N - k).factorial = (N - (k + 1) + 1) * (N - (k + 1)).factorial := by
        rw [show N - k = N - (k + 1) + 1 by omega, Nat.factorial_succ]
      calc (N - (k + 1)).factorial * N ^ (k + 1)
          ≤ (N - (k + 1)).factorial * (2 * (N - (k + 1) + 1)) * N ^ k := by
            rw [pow_succ', ← mul_assoc]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = 2 * ((N - k).factorial * N ^ k) := by rw [hf]; ring
        _ ≤ 2 ^ (k + 1) * N.factorial := by
            rw [pow_succ', mul_assoc]; exact Nat.mul_le_mul_left _ (ih (by omega))

lemma p642_efac {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {n : ℕ} (hα : Fintype.card α = n) (hβ : Fintype.card β = n) :
    Fintype.card (α ≃ β) = n.factorial := by
  rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivFinOfCardEq hα)
    (Fintype.equivFinOfCardEq hβ)), Fintype.card_perm, Fintype.card_fin]

lemma p642_eext {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {N t : ℕ} (hα : Fintype.card α = N) (hβ : Fintype.card β = N)
    (S : Finset α) (T : Finset β) (hS : S.card = t) (hT : T.card = t) (τ : S ≃ T) :
    (univ.filter fun π : α ≃ β => ∀ x : S, π x.1 = (τ x).1).card = (N - t).factorial := by
  let e : {π : α ≃ β // ∀ x : S, π x.1 = (τ x).1} ≃ ({x : α // x ∉ S} ≃ {y : β // y ∉ T}) :=
    { toFun := fun ⟨π, hπ⟩ =>
        { toFun := fun ⟨x, hx⟩ => ⟨π x, fun hy => hx <| by
            let x' := τ.symm ⟨π x, hy⟩
            exact π.injective ((hπ x').trans (congrArg Subtype.val (τ.apply_symm_apply _))) ▸ x'.2⟩
          invFun := fun ⟨y, hy⟩ => ⟨π.symm y, fun hx => hy <|
            (show y = (τ ⟨π.symm y, hx⟩).1 by simpa using hπ ⟨π.symm y, hx⟩) ▸ (τ _).2⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (π.symm_apply_apply x)
          right_inv := fun ⟨y, _⟩ => Subtype.ext (π.apply_symm_apply y) }
      invFun := fun ρ =>
        ⟨{ toFun := fun x => if hx : x ∈ S then (τ ⟨x, hx⟩).1 else (ρ ⟨x, hx⟩).1
           invFun := fun y => if hy : y ∈ T then (τ.symm ⟨y, hy⟩).1 else (ρ.symm ⟨y, hy⟩).1
           left_inv := fun x => by by_cases hx : x ∈ S <;> simp [hx, fun h => (ρ ⟨x, h⟩).2]
           right_inv := fun y => by by_cases hy : y ∈ T <;> simp [hy, fun h => (ρ.symm ⟨y, h⟩).2] },
         fun ⟨x, hx⟩ => by simp [hx]⟩
      left_inv := fun ⟨π, hπ⟩ => Subtype.ext <| Equiv.ext fun x => by
        by_cases hx : x ∈ S
        · change (if h : x ∈ S then (τ ⟨x, h⟩).1 else _) = π x
          rw [dif_pos hx]; exact (hπ ⟨x, hx⟩).symm
        · simp [hx]
      right_inv := fun _ => Equiv.ext fun ⟨x, hx⟩ => Subtype.ext <| by simp [hx] }
  rw [← Fintype.card_subtype, Fintype.card_congr e]
  exact p642_efac (by simp [Fintype.card_subtype_compl, hα, Fintype.card_coe, hS])
    (by simp [Fintype.card_subtype_compl, hβ, Fintype.card_coe, hT])

lemma p642_ehit {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {N t : ℕ} (hα : Fintype.card α = N) (hβ : Fintype.card β = N)
    (ht : 2 * t ≤ N) (U : Finset α) (W : Finset β) :
    (univ.filter fun π : α ≃ β => t ≤ (U.filter fun x => π x ∈ W).card).card * N ^ t ≤
      U.card.choose t * (W.card.choose t * t.factorial) * (2 ^ t * N.factorial) := by
  let _ : ∀ (S : Finset α) (T : Finset β), DecidableEq (S ≃ T) := fun _ _ a b =>
    decidable_of_iff (∀ x, a x = b x) Equiv.ext_iff.symm
  let _ : DecidableEq (α ≃ β) := fun a b => decidable_of_iff (∀ x, a x = b x) Equiv.ext_iff.symm
  have hsb : (univ.filter fun π : α ≃ β => t ≤ (U.filter fun x => π x ∈ W).card) ⊆
      (U.powersetCard t).biUnion fun S => (W.powersetCard t).biUnion fun T =>
        (univ : Finset (S ≃ T)).biUnion fun τ => univ.filter fun π => ∀ x : S, π x.1 = (τ x).1 := by
    intro π hπ
    obtain ⟨S, hSU, hSc⟩ := exists_subset_card_eq (mem_filter.mp hπ).2
    let T := S.image π
    let τ : S ≃ T :=
      { toFun := fun x => ⟨π x.1, mem_image_of_mem π x.2⟩
        invFun := fun y => ⟨π.symm y.1, by obtain ⟨_, hx, he⟩ := mem_image.mp y.2; simpa [← he]⟩
        left_inv := fun x => Subtype.ext (π.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (π.apply_symm_apply y.1) }
    exact mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨fun _ h => (mem_filter.mp (hSU h)).1, hSc⟩,
      mem_biUnion.mpr ⟨T, mem_powersetCard.mpr ⟨fun _ hy => by
          obtain ⟨_, hx, rfl⟩ := mem_image.mp hy; exact (mem_filter.mp (hSU hx)).2,
        (card_image_of_injective S π.injective).trans hSc⟩,
      mem_biUnion.mpr ⟨τ, mem_univ τ, mem_filter.mpr ⟨mem_univ π, fun _ => rfl⟩⟩⟩⟩
  have hcd : (univ.filter fun π : α ≃ β => t ≤ (U.filter fun x => π x ∈ W).card).card ≤
      U.card.choose t * (W.card.choose t * (t.factorial * (N - t).factorial)) := by
    refine (card_le_card hsb).trans (card_biUnion_le.trans ?_)
    refine (sum_le_sum (g := fun _ => W.card.choose t * (t.factorial * (N - t).factorial))
      fun S hS => card_biUnion_le.trans ?_).trans
      (by rw [sum_const, card_powersetCard, smul_eq_mul])
    refine (sum_le_sum (g := fun _ => t.factorial * (N - t).factorial)
      fun T hT => card_biUnion_le.trans ?_).trans
      (by rw [sum_const, card_powersetCard, smul_eq_mul])
    have hSc := (mem_powersetCard.mp hS).2; have hTc := (mem_powersetCard.mp hT).2
    rw [sum_congr rfl fun τ _ => p642_eext hα hβ S T hSc hTc τ, sum_const, card_univ,
      p642_efac (n := t) (by simp [hSc]) (by simp [hTc]), smul_eq_mul]
  calc _ ≤ U.card.choose t * (W.card.choose t * (t.factorial * (N - t).factorial)) * N ^ t :=
        Nat.mul_le_mul_right _ hcd
    _ = U.card.choose t * (W.card.choose t * t.factorial) * ((N - t).factorial * N ^ t) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (p642_fsub ht)

lemma p642_samp {Ω : Type*} [Fintype Ω] [Nonempty Ω] (cnt : Ω → ℕ)
    (E₁ E₂ : Ω → Prop) [DecidablePred E₁] [DecidablePred E₂] (μ : ℕ) (hμ : 1 ≤ μ)
    (h0 : (∑ ω : Ω, cnt ω : ℚ) ≤ μ * Fintype.card Ω)
    (h1 : ((univ.filter E₁).card : ℚ) < (1 / 8) * Fintype.card Ω)
    (h2 : ((univ.filter E₂).card : ℚ) < (1 / 8) * Fintype.card Ω) :
    ∃ ω : Ω, cnt ω ≤ 4 * μ ∧ ¬ E₁ ω ∧ ¬ E₂ ω := by
  classical
  let B₀ := (univ : Finset Ω).filter fun ω => 4 * μ < cnt ω
  have hm : B₀.card * (4 * μ) ≤ ∑ ω : Ω, cnt ω :=
    (by simp : B₀.card * (4 * μ) = ∑ _ ∈ B₀, 4 * μ).trans_le <|
      (sum_le_sum fun _ h => (mem_filter.mp h).2.le).trans
        (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  have hmq : (B₀.card : ℚ) * (4 * μ) ≤ μ * Fintype.card Ω := le_trans (by exact_mod_cast hm) h0
  have hμp : (0 : ℚ) < μ := Nat.cast_pos.mpr hμ
  have hB₀ : (B₀.card : ℚ) ≤ (1 / 4) * Fintype.card Ω := by nlinarith
  have hF : (0 : ℚ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  let bad := B₀ ∪ univ.filter E₁ ∪ univ.filter E₂
  have hcu : (bad.card : ℚ) ≤ B₀.card + (univ.filter E₁).card + (univ.filter E₂).card := by
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  obtain ⟨ω, -, hω⟩ := exists_mem_notMem_of_card_lt_card
    (show bad.card < Fintype.card Ω by
      exact_mod_cast (by linarith : (bad.card : ℚ) < Fintype.card Ω))
  exact ⟨ω, by by_contra hc; exact hω (mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨mem_univ ω, by omega⟩))),
    fun he => hω (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ ω, he⟩))),
    fun he => hω (mem_union_right _ (mem_filter.mpr ⟨mem_univ ω, he⟩))⟩

lemma p642_rtail {k K V N v d : ℕ} {γ : ℚ} (hK : 1 ≤ K) (hV : 1 ≤ V) (hN : 1 ≤ N)
    (hv : 1 ≤ v) (hγp : γ ≤ ((2 * (2 ^ k : ℚ) * K) ^ V)⁻¹) (hvγ : (v : ℚ) ≤ γ * N)
    (hmd : v ≤ V * d) : (v : ℚ) ^ k * K ^ v * ((v : ℚ) / N) ^ d ≤ ((1 / 2 : ℚ)) ^ v := by
  have hNp : (0 : ℚ) < N := Nat.cast_pos.mpr hN
  have hxz : (v : ℚ) / N ≤ ((2 * (2 ^ k : ℚ) * K)⁻¹) ^ V := by
    rw [inv_pow, div_le_iff₀ hNp]; exact hvγ.trans (mul_le_mul_of_nonneg_right hγp hNp.le)
  have hz1 : (2 * (2 ^ k : ℚ) * K)⁻¹ < 1 := inv_lt_one_of_one_lt₀ <| by
    have : (1 : ℚ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have : (1 : ℚ) ≤ K := by exact_mod_cast hK
    nlinarith
  have hpow := rat_pow_le (div_pos (Nat.cast_pos.mpr hv) hNp) hxz (by positivity) hz1 hV hmd
  have hvk : (v : ℚ) ^ k ≤ ((2 ^ k : ℚ)) ^ v := by
    have : v ^ k ≤ (2 ^ k) ^ v := (Nat.pow_le_pow_left v.lt_two_pow_self.le k).trans_eq
      (by rw [← pow_mul, mul_comm, pow_mul])
    exact_mod_cast this
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hvk (by positivity)) hpow
    (by positivity) (by positivity)).trans_eq ?_
  rw [← mul_pow, ← mul_pow]; congr 1
  have hne : (2 : ℚ) * (2 ^ k : ℚ) * K ≠ 0 := by positivity
  rw [mul_inv_eq_iff_eq_mul₀ hne]; ring

lemma p642_rmk {Ω α : Type*} [Fintype Ω] (f : ℕ → Ω → Finset α) (S : Finset ℕ)
    (dE : DecidablePred fun ω : Ω => ∃ v ∈ S, ∃ p, p ∈ f v ω) :
    ((@filter Ω _ dE univ).card : ℚ) ≤ ∑ v ∈ S, (∑ ω : Ω, (f v ω).card : ℚ) := by
  suffices (@filter Ω _ dE univ).card ≤ ∑ v ∈ S, ∑ ω : Ω, (f v ω).card by
    exact (Nat.cast_le.mpr this).trans_eq (by simp only [Nat.cast_sum])
  rw [sum_comm, card_filter]; refine sum_le_sum fun ω _ => ?_
  split_ifs with he
  · obtain ⟨v, hv, p, hp⟩ := he
    exact (Nat.succ_le_of_lt (card_pos.mpr ⟨p, hp⟩)).trans
      (single_le_sum (f := fun v => (f v ω).card) (fun _ _ => Nat.zero_le _) hv)
  · exact Nat.zero_le _

lemma p642_r01 {Ω α : Type*} [Fintype Ω] (row : ℕ → ℕ → Ω → Finset α)
    {k K V N : ℕ} {γ : ℚ} (hN : 1 ≤ N) (hΩ : 0 < Fintype.card Ω)
    (hbg : 8 * ∑ v ∈ Ico 2 V, (v : ℚ) ^ (k + 1) * K ^ v < N)
    (hrw : ∀ v d : ℕ, 2 ≤ v → (v : ℚ) ≤ γ * N → d ≤ v →
      (∑ ω : Ω, (row v d ω).card : ℚ) ≤ (v : ℚ) ^ k * K ^ v * ((v : ℚ) / N) ^ d * Fintype.card Ω) :
    (∑ ω : Ω, ∑ v ∈ (Ico 2 V).filter (fun v : ℕ => (v : ℚ) ≤ γ * N), (row v 0 ω).card : ℚ) ≤
        (∑ v ∈ Ico 2 V, v ^ k * K ^ v : ℕ) * Fintype.card Ω ∧
      ∑ v ∈ (Ico 2 V).filter (fun v : ℕ => (v : ℚ) ≤ γ * N), (∑ ω : Ω, (row v 1 ω).card : ℚ) <
        (1 / 8) * Fintype.card Ω := by
  have hNp : (0 : ℚ) < N := Nat.cast_pos.mpr hN
  have hΩp : (0 : ℚ) < Fintype.card Ω := Nat.cast_pos.mpr hΩ
  have hsub := filter_subset (fun v : ℕ => (v : ℚ) ≤ γ * N) (Ico 2 V)
  refine ⟨?_, ?_⟩
  · rw [sum_comm]; simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, sum_mul]
    refine (sum_le_sum fun v hv => ?_).trans
      (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
    have hf := mem_filter.mp hv
    have h0 := hrw v 0 (mem_Ico.mp hf.1).1 hf.2 (Nat.zero_le _)
    rwa [pow_zero, mul_one] at h0
  · refine lt_of_le_of_lt ((sum_le_sum (g := fun v : ℕ =>
        (v : ℚ) ^ (k + 1) * K ^ v / N * Fintype.card Ω) fun v hv => ?_).trans
      (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)) ?_
    · have hf := mem_filter.mp hv; have hv2 := (mem_Ico.mp hf.1).1
      exact (hrw v 1 hv2 hf.2 (by omega)).trans_eq (by rw [pow_one, pow_succ]; ring)
    · simp only [div_eq_mul_inv, ← sum_mul]
      exact mul_lt_mul_of_pos_right
        (by rw [← div_eq_mul_inv, div_lt_iff₀ hNp]; linarith) hΩp

lemma p642_rpick {Ω α : Type*} [Fintype Ω] [Nonempty Ω]
    (row : ℕ → ℕ → Ω → Finset α) (dof : ℕ → ℕ) {k K V N : ℕ} {γ : ℚ}
    (hK : 1 ≤ K) (hV : 5 ≤ V) (hN : 1 ≤ N) (hγ0 : 0 < γ)
    (hγp : γ ≤ ((2 * (2 ^ k : ℚ) * K) ^ V)⁻¹)
    (hbg : 8 * ∑ v ∈ Ico 2 V, (v : ℚ) ^ (k + 1) * K ^ v < N)
    (hrw : ∀ v d : ℕ, 2 ≤ v → (v : ℚ) ≤ γ * N → d ≤ v →
      (∑ ω : Ω, (row v d ω).card : ℚ) ≤ (v : ℚ) ^ k * K ^ v * ((v : ℚ) / N) ^ d * Fintype.card Ω)
    (hdf : ∀ v, V ≤ v → v ≤ V * dof v ∧ dof v ≤ v) :
    ∃ ω : Ω, (∑ v ∈ (Ico 2 V).filter (fun v : ℕ => (v : ℚ) ≤ γ * N), (row v 0 ω).card) ≤
        4 * ∑ v ∈ Ico 2 V, v ^ k * K ^ v ∧
      (∀ v ∈ (Ico 2 V).filter (fun v : ℕ => (v : ℚ) ≤ γ * N), ∀ p, p ∉ row v 1 ω) ∧
      (∀ v ∈ Icc V (Nat.floor (γ * N)), ∀ p, p ∉ row v (dof v) ω) := by
  have h01 := p642_r01 row hN Fintype.card_pos hbg hrw
  have hμ : 1 ≤ ∑ v ∈ Ico 2 V, v ^ k * K ^ v :=
    le_trans (show 1 ≤ 2 ^ k * K ^ 2 from Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hK))
      (single_le_sum (f := fun v => v ^ k * K ^ v) (fun _ _ => Nat.zero_le _)
        (mem_Ico.mpr ⟨le_rfl, by omega⟩))
  have hNp : (0 : ℚ) < N := Nat.cast_pos.mpr hN
  have hΩp : (0 : ℚ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have h2 : ∑ v ∈ Icc V (Nat.floor (γ * N)), (∑ ω : Ω, (row v (dof v) ω).card : ℚ) <
      (1 / 8) * Fintype.card Ω := by
    refine lt_of_le_of_lt (sum_le_sum (g := fun v => ((1 / 2 : ℚ)) ^ v * Fintype.card Ω)
      fun v hv => ?_) ?_
    · have hvI := mem_Icc.mp hv
      have hvγ := (Nat.le_floor_iff (mul_nonneg hγ0.le hNp.le)).mp hvI.2
      obtain ⟨hmd, hdv⟩ := hdf v hvI.1
      exact (hrw v (dof v) (by omega) hvγ hdv).trans (mul_le_mul_of_nonneg_right
        (p642_rtail hK (by omega) hN (by omega) hγp hvγ hmd) hΩp.le)
    · rw [← sum_mul]; exact mul_lt_mul_of_pos_right (p642_gtail hV (by norm_num)) hΩp
  obtain ⟨ω, h0, h1, h2'⟩ := @p642_samp Ω _ _
    (fun ω => ∑ v ∈ (Ico 2 V).filter (fun v : ℕ => (v : ℚ) ≤ γ * N), (row v 0 ω).card)
    (fun ω => ∃ v ∈ (Ico 2 V).filter (fun v : ℕ => (v : ℚ) ≤ γ * N), ∃ p, p ∈ row v 1 ω)
    (fun ω => ∃ v ∈ Icc V (Nat.floor (γ * N)), ∃ p, p ∈ row v (dof v) ω)
    (Classical.decPred _) (Classical.decPred _) _ hμ (by simpa only [Nat.cast_sum] using h01.1)
    (lt_of_le_of_lt (p642_rmk (fun v => row v 1) _ (Classical.decPred _)) h01.2)
    (lt_of_le_of_lt (p642_rmk (fun v => row v (dof v)) _ (Classical.decPred _)) h2)
  exact ⟨ω, h0, fun v hv p hp => h1 ⟨v, hv, p, hp⟩, fun v hv p hp => h2' ⟨v, hv, p, hp⟩⟩

def dfsDec {V : Type*} [DecidableEq V] {Δ : ℕ} (nbr : V → Fin Δ → V) :
    List Bool → List (Fin Δ) → List V → Finset V → Finset V
  | [], _, _, acc => acc
  | true :: bs, i :: is, cur :: stk, acc =>
      dfsDec nbr bs is (nbr cur i :: cur :: stk) (insert (nbr cur i) acc)
  | false :: bs, is, _ :: stk, acc => dfsDec nbr bs is stk acc
  | _, _, _, acc => acc

open scoped Classical in
noncomputable def cSet {V : Type*} (F : SimpleGraph V) (U : Finset V) :
    Finset (F.induce (U : Set V)).ConnectedComponent :=
  U.attach.image (F.induce (U : Set V)).connectedComponentMk

open scoped Classical in
lemma mem_cS {V : Type*} (F : SimpleGraph V) (U : Finset V)
    (C : (F.induce (U : Set V)).ConnectedComponent) : C ∈ cSet F U := by
  obtain ⟨x, rfl⟩ := C.exists_rep; exact mem_image_of_mem _ (mem_attach U x)

open scoped Classical in
noncomputable def cCnt {V : Type*} (F : SimpleGraph V) (U : Finset V) : ℕ := (cSet F U).card

open scoped Classical in
lemma cCnt_pos {V : Type*} (F : SimpleGraph V) {U : Finset V} (h : U.Nonempty) :
    1 ≤ cCnt F U := by
  obtain ⟨x, hx⟩ := h
  exact card_pos.mpr ⟨_, mem_cS F U ((F.induce (U : Set V)).connectedComponentMk ⟨x, hx⟩)⟩

open scoped Classical in
lemma cCnt_le {V : Type*} (F : SimpleGraph V) (U : Finset V) :
    cCnt F U ≤ U.card := card_image_le.trans card_attach.le

open scoped Classical in
noncomputable def cV {V : Type*} (F : SimpleGraph V) (U : Finset V)
    (C : (F.induce (U : Set V)).ConnectedComponent) : Finset V :=
  (U.attach.filter fun x => (F.induce (U : Set V)).connectedComponentMk x = C).map
    ⟨Subtype.val, Subtype.val_injective⟩

open scoped Classical in
lemma mem_cV {V : Type*} (F : SimpleGraph V) (U : Finset V)
    (C : (F.induce (U : Set V)).ConnectedComponent) (x : V) :
    x ∈ cV F U C ↔
      ∃ hx : x ∈ U, (F.induce (U : Set V)).connectedComponentMk ⟨x, hx⟩ = C := by
  simp [cV]

open scoped Classical in
lemma cV_dj {V : Type*} (F : SimpleGraph V) (U : Finset V)
    {C₁ C₂ : (F.induce (U : Set V)).ConnectedComponent} (h : C₁ ≠ C₂) :
    Disjoint (cV F U C₁) (cV F U C₂) :=
  disjoint_left.mpr fun x h1 h2 =>
    h (((mem_cV F U C₁ x).mp h1).2.symm.trans ((mem_cV F U C₂ x).mp h2).2)

open scoped Classical in
lemma biU_cV {V : Type*} (F : SimpleGraph V) (U : Finset V) :
    (cSet F U).biUnion (cV F U) = U := by
  ext x; simp only [mem_biUnion, mem_cV]
  exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨_, mem_cS F U _, hx, rfl⟩⟩

lemma p642_reach {V : Type*} (F : SimpleGraph V) {U W : Finset V}
    (P : U → Prop) (hPW : ∀ z : U, P z → z.1 ∈ W)
    (hst : ∀ {a b : U}, (F.induce (U : Set V)).Adj a b → P a → P b) :
    ∀ {p q : U}, (F.induce (U : Set V)).Walk p q → P p →
      ∀ (hp : p.1 ∈ W) (hq : q.1 ∈ W), (F.induce (W : Set V)).Reachable ⟨p.1, hp⟩ ⟨q.1, hq⟩
  | _, _, .nil, _, hp, _ => Reachable.refl (⟨_, hp⟩ : W)
  | _, _, .cons hadj rest, hP, hp, hq =>
      have hPs := hst hadj hP
      ((show (F.induce (W : Set V)).Adj ⟨_, hp⟩ ⟨_, hPW _ hPs⟩ from hadj).reachable).trans
        (p642_reach F P hPW hst rest hPs (hPW _ hPs) hq)

open scoped Classical in
lemma cV_cn {V : Type*} (F : SimpleGraph V) (U : Finset V)
    (C : (F.induce (U : Set V)).ConnectedComponent) :
    (cV F U C).Nonempty ∧ (F.induce (cV F U C : Set V)).Connected := by
  obtain ⟨⟨x₀, hx₀⟩, rfl⟩ := C.exists_rep
  let C₀ := (F.induce (U : Set V)).connectedComponentMk ⟨x₀, hx₀⟩
  have hm : x₀ ∈ cV F U C₀ := (mem_cV F U C₀ x₀).mpr ⟨hx₀, rfl⟩
  refine ⟨⟨x₀, hm⟩, { nonempty := ⟨⟨x₀, hm⟩⟩, preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_ }⟩
  obtain ⟨haU, haC⟩ := (mem_cV F U C₀ a).mp ha
  obtain ⟨hbU, hbC⟩ := (mem_cV F U C₀ b).mp hb
  obtain ⟨w⟩ := ConnectedComponent.exact (haC.trans hbC.symm)
  exact p642_reach F (fun z => (F.induce (U : Set V)).connectedComponentMk z = C₀)
    (fun z hz => (mem_cV F U C₀ z.1).mpr ⟨z.2, hz⟩)
    (fun hadj h => (ConnectedComponent.sound ⟨.cons hadj .nil⟩).symm.trans h)
    w haC ha hb

open scoped Classical in
lemma p642_cconn {V : Type*} [Fintype V] (F : SimpleGraph V) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hdg : ∀ x : V, F.degree x ≤ Δ) (v₀ : V) (u : ℕ) (hu : 1 ≤ u) :
    (univ.filter fun U : Finset V =>
      U.card = u ∧ v₀ ∈ U ∧ (F.induce (U : Set V)).Connected).card ≤ (4 * Δ) ^ u := by
  have hnbr : ∀ x : V, ∃ f : Fin Δ → V, ∀ y : V, F.Adj x y → ∃ i : Fin Δ, f i = y := fun x => by
    have hc : (F.neighborFinset x).card ≤ Δ := by
      simpa [card_neighborFinset_eq_degree] using hdg x
    let e := Fintype.equivFinOfCardEq (Fintype.card_coe (F.neighborFinset x))
    refine ⟨fun i => if h : i.1 < (F.neighborFinset x).card then (e.symm ⟨i.1, h⟩).1 else x,
      fun y hy => ?_⟩
    let ys : F.neighborFinset x := ⟨y, (F.mem_neighborFinset x y).mpr hy⟩
    exact ⟨⟨(e ys).1, (e ys).2.trans_le hc⟩, by
      simp only [(e ys).2, ↓reduceDIte]; exact congrArg Subtype.val (e.symm_apply_apply ys)⟩
  choose nbr hnS using hnbr
  have enc : ∀ (n : ℕ) (U : Finset V) (r : V), U.card = n → r ∈ U →
      (F.induce (U : Set V)).Connected → ∃ (bs : List Bool) (is : List (Fin Δ)),
        bs.length = 2 * (n - 1) ∧ is.length = n - 1 ∧ ∀ bs' is' stk acc, r ∈ acc →
          dfsDec nbr (bs ++ bs') (is ++ is') (r :: stk) acc =
            dfsDec nbr bs' is' (r :: stk) (acc ∪ U) := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro U r hUc hrU hcn
        rcases le_or_gt n 1 with hn1 | _
        · have hU : U = {r} := eq_singleton_iff_unique_mem.mpr
            ⟨hrU, fun _ hx => card_le_one_iff.mp (hUc ▸ hn1) hx hrU⟩
          exact ⟨[], [], by simp; omega, by simp; omega, fun _ _ _ acc hr => by
            rw [hU, union_eq_left.mpr (singleton_subset_iff.mpr hr)]; rfl⟩
        · let U' := U.erase r
          have hst : ∀ C : (F.induce (U' : Set V)).ConnectedComponent,
              ∃ (bs : List Bool) (is : List (Fin Δ)),
                bs.length = 2 * (cV F U' C).card ∧ is.length = (cV F U' C).card ∧
                ∀ bs' is' stk acc, dfsDec nbr (bs ++ bs') (is ++ is') (r :: stk) acc =
                  dfsDec nbr bs' is' (r :: stk) (acc ∪ cV F U' C) := fun C => by
            obtain ⟨⟨y, hyC⟩, hCc⟩ := cV_cn F U' C
            obtain ⟨w⟩ := hcn.preconnected ⟨r, hrU⟩
              ⟨y, mem_of_mem_erase ((mem_cV F U' C y).mp hyC).1⟩
            have wAdj : ∀ {p q : U}, (F.induce (U : Set V)).Walk p q →
                p.1 ∉ cV F U' C → q.1 ∈ cV F U' C →
                ∃ z ∈ cV F U' C, F.Adj r z := by
              intro p q rw; induction rw with
              | nil => exact fun hn hq => absurd hq hn
              | @cons p s _ ha _ ihw =>
                  intro hn hq; by_cases hs : s.1 ∈ cV F U' C
                  · by_cases hpr : p.1 = r
                    · exact ⟨s.1, hs, hpr ▸ ha⟩
                    · obtain ⟨hsU, hsE⟩ := (mem_cV F U' C s.1).mp hs
                      have ha' : (F.induce (U' : Set V)).Adj
                        ⟨p.1, mem_erase.mpr ⟨hpr, p.2⟩⟩ ⟨s.1, hsU⟩ := ha
                      exact absurd ((mem_cV F U' C p.1).mpr ⟨_,
                        (ConnectedComponent.sound ⟨.cons ha' .nil⟩).trans hsE⟩) hn
                  · exact ihw hs hq
            obtain ⟨z, hzC, hrz⟩ := wAdj w
              (fun h => notMem_erase r U ((mem_cV F U' C r).mp h).1) hyC
            obtain ⟨idx, hidx⟩ := hnS r z hrz
            have hlt : (cV F U' C).card < n := (card_le_card fun _ h =>
              ((mem_cV F U' C _).mp h).1).trans_lt
                (by rw [card_erase_of_mem hrU, hUc]; omega)
            have hpos := card_pos.mpr ⟨z, hzC⟩
            obtain ⟨b₀, i₀, hb₀, hi₀, hd₀⟩ := ih _ hlt _ z rfl hzC hCc
            refine ⟨true :: (b₀ ++ [false]), idx :: i₀, by simp [hb₀]; omega,
              by simp [hi₀]; omega, fun bs' is' stk acc => ?_⟩
            rw [show (true :: (b₀ ++ [false])) ++ bs' = true :: (b₀ ++ (false :: bs')) by simp,
              List.cons_append, dfsDec, hidx,
              hd₀ (false :: bs') is' (r :: stk) (insert z acc) (mem_insert_self z acc), dfsDec,
              insert_eq, union_assoc, union_left_comm {z},
              union_eq_right.mpr (singleton_subset_iff.mpr hzC)]
          choose cbs cis hcbs hcis hcdec using hst
          have fC : ∀ L : List (F.induce (U' : Set V)).ConnectedComponent,
              ∃ bs is, bs.length = 2 * (L.map fun C => (cV F U' C).card).sum ∧
                is.length = (L.map fun C => (cV F U' C).card).sum ∧ ∀ bs' is' stk acc,
                  dfsDec nbr (bs ++ bs') (is ++ is') (r :: stk) acc =
                    dfsDec nbr bs' is' (r :: stk) (acc ∪ L.toFinset.biUnion (cV F U')) := by
            intro L; induction L with
            | nil => exact ⟨[], [], by simp, by simp, fun _ _ _ _ => by simp⟩
            | cons C L ihL =>
                obtain ⟨bL, iL, hbL, hiL, hdL⟩ := ihL
                refine ⟨cbs C ++ bL, cis C ++ iL, by simp [hcbs C, hbL, Nat.mul_add],
                  by simp [hcis C, hiL], fun bs' is' stk acc => ?_⟩
                simp only [List.append_assoc, hcdec C, hdL, List.toFinset_cons, biUnion_insert,
                  union_assoc]
          let cs := (cSet F U').toList
          obtain ⟨bs, is, hbs, his, hdec⟩ := fC cs
          have hsm' : (cs.map fun C => (cV F U' C).card).sum = n - 1 := by
            have hm : (cs.map fun C => (cV F U' C).card).sum =
                ∑ C ∈ cSet F U', (cV F U' C).card := by
              rw [← Multiset.sum_coe, ← Multiset.map_coe, coe_toList]; rfl
            rw [hm, ← card_biUnion fun _ _ _ _ h => cV_dj F U' h,
              biU_cV, card_erase_of_mem hrU, hUc]
          refine ⟨bs, is, hbs.trans (by rw [hsm']), his.trans (by rw [hsm']),
            fun bs' is' stk acc hr => ?_⟩
          rw [hdec, show cs.toFinset = cSet F U' by ext; simp [cs], biU_cV]
          exact congrArg (dfsDec nbr bs' is' (r :: stk))
            (by ext x; by_cases hx : x = r <;> simp [U', hx, hr])
  let Cd := (Fin (2 * (u - 1)) → Bool) × (Fin (u - 1) → Fin Δ)
  have hsb : (univ.filter fun U : Finset V =>
      U.card = u ∧ v₀ ∈ U ∧ (F.induce (U : Set V)).Connected) ⊆
      (univ : Finset Cd).image fun p => dfsDec nbr (.ofFn p.1) (.ofFn p.2) [v₀] {v₀} := by
    intro U hU; obtain ⟨hUc, hv₀, hcn⟩ := (mem_filter.mp hU).2
    obtain ⟨bs, is, hbs, his, hdec⟩ := enc u U v₀ hUc hv₀ hcn
    let p : Cd := (fun i => bs.get (i.cast hbs.symm), fun i => is.get (i.cast his.symm))
    have hp1 : List.ofFn p.1 = bs := List.ext_getElem (by simp [hbs]) fun _ _ _ => by simp [p]
    have hp2 : List.ofFn p.2 = is := List.ext_getElem (by simp [his]) fun _ _ _ => by simp [p]
    have h0 := hdec [] [] [] {v₀} (mem_singleton_self v₀)
    simp only [List.append_nil, dfsDec] at h0
    exact mem_image.mpr ⟨p, mem_univ p, by
      simp [hp1, hp2, h0, union_eq_right.mpr (singleton_subset_iff.mpr hv₀)]⟩
  have _ := hΔ; have _ := hu
  refine (card_le_card hsb).trans (card_image_le.trans ?_)
  calc (univ : Finset Cd).card = 2 ^ (2 * (u - 1)) * Δ ^ (u - 1) := by simp [Cd]
    _ = (4 * Δ) ^ (u - 1) := by rw [pow_mul, ← mul_pow]; norm_num
    _ ≤ (4 * Δ) ^ u := Nat.pow_le_pow_right (by omega) (by omega)

open scoped Classical in
lemma cC_sd {V : Type*} (F : SimpleGraph V) (W : Finset V)
    (C₀ : (F.induce (W : Set V)).ConnectedComponent) :
    cCnt F (W \ cV F W C₀) + 1 = cCnt F W := by
  let W' := W \ cV F W C₀
  let inc : F.induce (W' : Set V) →g F.induce (W : Set V) :=
    ⟨fun z => ⟨z.1, (mem_sdiff.mp z.2).1⟩, id⟩
  have hbj : (cSet F W').card = ((cSet F W).erase C₀).card :=
    card_bij (fun c _ => c.lift (fun x => (F.induce (W : Set V)).connectedComponentMk (inc x))
        fun _ _ w _ => ConnectedComponent.sound ⟨w.map inc⟩)
      (fun c _ => by
        obtain ⟨x, rfl⟩ := c.exists_rep
        exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp x.2).2
          ((mem_cV F W C₀ x.1).mpr ⟨(inc x).2, h⟩), mem_cS F W _⟩)
      (fun c₁ _ c₂ _ he => by
        obtain ⟨x, rfl⟩ := c₁.exists_rep; obtain ⟨y, rfl⟩ := c₂.exists_rep
        obtain ⟨w⟩ := ConnectedComponent.exact he
        exact ConnectedComponent.sound <| p642_reach F
          (fun z => (F.induce (W : Set V)).connectedComponentMk z ≠ C₀)
          (fun z hz => mem_sdiff.mpr ⟨z.2, fun h => hz ((mem_cV F W C₀ z.1).mp h).2⟩)
          (fun ha hp hs => hp ((ConnectedComponent.sound ⟨.cons ha .nil⟩).trans hs))
          w (fun h => (mem_sdiff.mp x.2).2 ((mem_cV F W C₀ x.1).mpr ⟨(inc x).2, h⟩)) x.2 y.2)
      (fun C hC => by
        obtain ⟨⟨x, hxW⟩, rfl⟩ := C.exists_rep
        exact ⟨(F.induce (W' : Set V)).connectedComponentMk ⟨x, mem_sdiff.mpr ⟨hxW, fun h =>
          (mem_erase.mp hC).1 ((mem_cV F W C₀ x).mp h).2⟩⟩, mem_cS F W' _, rfl⟩)
  change (cSet F W').card + 1 = (cSet F W).card
  rw [hbj, card_erase_add_one (mem_cS F W C₀)]

open scoped Classical in
lemma p642_ccomp {V : Type*} [Fintype V] (F : SimpleGraph V) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hdg : ∀ x : V, F.degree x ≤ Δ) {c v : ℕ} (hc : 1 ≤ c) (hcv : c ≤ v) :
    (univ.filter fun W : Finset V => W.card = v ∧ cCnt F W = c).card ≤
      (Fintype.card V).choose c * (8 * Δ) ^ v := by
  let N := Fintype.card V; let idx := Fintype.equivFin V
  have h2s : ∀ m : ℕ, ∑ j ∈ range m, 2 ^ j ≤ 2 ^ m := fun m => by
    induction m with | zero => simp | succ m ih => rw [sum_range_succ, pow_succ]; omega
  have hmn : ∀ c', 1 ≤ c' → ∀ v' k, c' ≤ v' → k ≤ N →
      (univ.filter fun W : Finset V =>
        W.card = v' ∧ cCnt F W = c' ∧ ∀ x ∈ W, k ≤ (idx x).1).card ≤
        (N - k).choose c' * (2 ^ (v' - 1) * (4 * Δ) ^ v') := by
    intro c' hc'; induction c' with
    | zero => exact absurd hc' (by omega)
    | succ c₀ ih =>
        intro v' k hcv' hkN
        rcases eq_or_ne c₀ 0 with rfl | hc₀
        · refine (card_le_card (t := (Ico k N).biUnion fun r => univ.filter fun W : Finset V =>
              ∃ hr : r < N, W.card = v' ∧ idx.symm ⟨r, hr⟩ ∈ W ∧ (F.induce (W : Set V)).Connected)
            fun W hW => ?_).trans (card_biUnion_le.trans ?_)
          · obtain ⟨hWc, hWcc, hWk⟩ := (mem_filter.mp hW).2
            obtain ⟨x, hxW⟩ := card_pos.mp (by omega : 0 < W.card)
            exact mem_biUnion.mpr ⟨(idx x).1, mem_Ico.mpr ⟨hWk x hxW, (idx x).2⟩,
              mem_filter.mpr ⟨mem_univ W, (idx x).2, hWc, by simpa using hxW,
                { nonempty := ⟨⟨x, hxW⟩⟩, preconnected := fun _ _ =>
                    ConnectedComponent.exact (card_le_one_iff.mp hWcc.le
                      (mem_cS F W _) (mem_cS F W _)) }⟩⟩
          · refine (sum_le_sum (g := fun _ => (4 * Δ) ^ v') fun r hr => ?_).trans ?_
            · have hrN := (mem_Ico.mp hr).2
              simpa [hrN] using p642_cconn F hΔ hdg (idx.symm ⟨r, hrN⟩) v'
                (by omega)
            · rw [sum_const, Nat.card_Ico, smul_eq_mul,
                show (N - k).choose (0 + 1) = N - k from Nat.choose_one_right _]
              exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
        · refine (card_le_card (t := (Ico k N).biUnion fun r => (Icc 1 (v' - c₀)).biUnion fun u =>
              ((univ.filter fun U : Finset V =>
                  ∃ hr : r < N, U.card = u ∧ idx.symm ⟨r, hr⟩ ∈ U ∧
                    (F.induce (U : Set V)).Connected) ×ˢ
                (univ.filter fun W' : Finset V => W'.card = v' - u ∧ cCnt F W' = c₀ ∧
                  ∀ x ∈ W', r + 1 ≤ (idx x).1)).image fun p => p.1 ∪ p.2) fun W hW => ?_).trans
            (card_biUnion_le.trans ?_)
          · obtain ⟨hWc, hWcc, hWk⟩ := (mem_filter.mp hW).2
            have hne := (card_pos.mp (by omega : 0 < W.card)).image idx
            let rf := (W.image idx).min' hne
            have hrW : idx.symm rf ∈ W := by
              obtain ⟨x, hx, he⟩ := mem_image.mp (min'_mem _ hne)
              change idx.symm ((W.image idx).min' hne) ∈ W; rwa [← he, idx.symm_apply_apply]
            let C₀ := (F.induce (W : Set V)).connectedComponentMk ⟨idx.symm rf, hrW⟩
            let U := cV F W C₀; let W' := W \ U
            have hUW : U ⊆ W := fun _ h => ((mem_cV F W C₀ _).mp h).1
            have hrU : idx.symm rf ∈ U := (mem_cV F W C₀ _).mpr ⟨hrW, rfl⟩
            have hW'cc : cCnt F W' = c₀ := by
              have := cC_sd F W C₀; dsimp only [W', U]; omega
            have hW'c : W'.card = v' - U.card := by rw [card_sdiff_of_subset hUW, hWc]
            have := hW'cc ▸ cCnt_le F W'
            exact mem_biUnion.mpr ⟨rf.1, mem_Ico.mpr ⟨by simpa using hWk _ hrW, rf.2⟩,
              mem_biUnion.mpr ⟨U.card, mem_Icc.mpr ⟨card_pos.mpr ⟨_, hrU⟩, by omega⟩,
                mem_image.mpr ⟨(U, W'), mem_product.mpr
                  ⟨mem_filter.mpr ⟨mem_univ U, rf.2, rfl, hrU, (cV_cn F W C₀).2⟩,
                   mem_filter.mpr ⟨mem_univ W', hW'c, hW'cc, fun x hx => Nat.succ_le_of_lt <|
                     lt_of_le_of_ne (min'_le _ _ (mem_image_of_mem idx (mem_sdiff.mp hx).1))
                       (Fin.val_ne_of_ne fun he => (mem_sdiff.mp hx).2 <|
                         (show x = idx.symm rf by rw [he]; simp) ▸ hrU)⟩⟩,
                  union_sdiff_of_subset hUW⟩⟩⟩
          · have htp : ∑ u ∈ Icc 1 (v' - c₀), 2 ^ (v' - u - 1) ≤ 2 ^ (v' - 1) := by
              have hi : Set.InjOn (fun u => v' - u - 1) (Icc 1 (v' - c₀)) := fun _ ha _ hb h => by
                dsimp only at h; have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega
              rw [← sum_image hi]
              exact (sum_le_sum_of_subset fun _ hj => by
                obtain ⟨_, hu, rfl⟩ := mem_image.mp hj; have := mem_Icc.mp hu
                exact mem_range.mpr (by omega)).trans (h2s _)
            have hcs : ∑ r ∈ Ico k N, (N - (r + 1)).choose c₀ = (N - k).choose (c₀ + 1) := by
              rw [← p642_sch c₀ (N - k)]
              exact sum_bij (fun r _ => N - (r + 1))
                (fun _ hr => mem_range.mpr (by have := mem_Ico.mp hr; omega))
                (fun _ ha _ hb _ => by have := mem_Ico.mp ha; have := mem_Ico.mp hb; omega)
                (fun j hj => by
                  have := mem_range.mp hj; exact ⟨N - 1 - j, mem_Ico.mpr (by omega), by omega⟩)
                (fun _ _ => rfl)
            refine (sum_le_sum (g := fun r => (N - (r + 1)).choose c₀ *
                (2 ^ (v' - 1) * (4 * Δ) ^ v')) fun r hr => card_biUnion_le.trans ?_).trans
              (by rw [← sum_mul, hcs])
            have hrN := (mem_Ico.mp hr).2
            calc _ ≤ ∑ u ∈ Icc 1 (v' - c₀), (4 * Δ) ^ u *
                  ((N - (r + 1)).choose c₀ * (2 ^ (v' - u - 1) * (4 * Δ) ^ (v' - u))) :=
                  sum_le_sum fun u hu => card_image_le.trans <| by
                    rw [card_product]; refine Nat.mul_le_mul ?_
                      (ih (by omega) (v' - u) (r + 1) (by have := mem_Icc.mp hu; omega) (by omega))
                    simpa [hrN] using p642_cconn F hΔ hdg (idx.symm ⟨r, hrN⟩) u
                      (mem_Icc.mp hu).1
              _ = (N - (r + 1)).choose c₀ * (4 * Δ) ^ v' *
                    ∑ u ∈ Icc 1 (v' - c₀), 2 ^ (v' - u - 1) := by
                  rw [mul_sum]; refine sum_congr rfl fun u hu => ?_
                  have hp : (4 * Δ) ^ u * (4 * Δ) ^ (v' - u) = (4 * Δ) ^ v' := by
                    rw [← pow_add, Nat.add_sub_of_le (by have := mem_Icc.mp hu; omega)]
                  rw [← hp]; ring
              _ ≤ (N - (r + 1)).choose c₀ * (4 * Δ) ^ v' * 2 ^ (v' - 1) := Nat.mul_le_mul_left _ htp
              _ = _ := by ring
  have h0 := hmn c hc v 0 hcv (Nat.zero_le N)
  simp only [Nat.zero_le, implies_true, and_true, Nat.sub_zero] at h0
  exact h0.trans <| Nat.mul_le_mul_left _ <|
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.sub_le v 1))).trans
      (by rw [← mul_pow, show 2 * (4 * Δ) = 8 * Δ by ring])

open scoped Classical in
lemma p642_esp {V : Type*} {F : SimpleGraph V} {τ ε : ℚ}
    (hsp : IsTreeSparse F τ ε) (hε : 0 ≤ ε) (W : Finset V) (hW : (W.card : ℚ) ≤ τ) :
    inducedEdgeCount F W ≤ W.card - cCnt F W + Nat.floor (ε * W.card) := by
  have hcd : ∑ C ∈ cSet F W, (cV F W C).card = W.card := by
    rw [← card_biUnion fun _ _ _ _ h => cV_dj F W h, biU_cV]
  have hsb : (F.induce (W : Set V)).edgeFinset ⊆ (cSet F W).biUnion fun C =>
      (F.induce (cV F W C : Set V)).edgeFinset.image
        (Sym2.map fun x => ⟨x.1, ((mem_cV F W C x.1).mp x.2).1⟩) := fun e he => by
    induction e using Sym2.ind with
    | _ a b =>
        have ha : (F.induce (W : Set V)).Adj a b := mem_edgeFinset.mp he
        let C := (F.induce (W : Set V)).connectedComponentMk a
        exact mem_biUnion.mpr ⟨C, mem_cS F W C, mem_image.mpr
          ⟨s(⟨a.1, (mem_cV F W C a.1).mpr ⟨a.2, rfl⟩⟩, ⟨b.1, (mem_cV F W C b.1).mpr
            ⟨b.2, (ConnectedComponent.sound ⟨.cons ha .nil⟩).symm⟩⟩), mem_edgeFinset.mpr ha, rfl⟩⟩
  have h1 : ∑ C ∈ cSet F W, ((cV F W C).card - 1) + cCnt F W = W.card := by
    rw [show cCnt F W = ∑ _ ∈ cSet F W, 1 by simp [cCnt], ← sum_add_distrib,
      sum_congr rfl fun C _ => Nat.sub_add_cancel (card_pos.mpr (cV_cn F W C).1), hcd]
  have hfl : ∑ C ∈ cSet F W, Nat.floor (ε * (cV F W C).card) ≤ Nat.floor (ε * W.card) :=
    Nat.le_floor <| by
      rw [Nat.cast_sum, ← hcd, Nat.cast_sum, mul_sum]
      exact sum_le_sum fun _ _ => Nat.floor_le (mul_nonneg hε (Nat.cast_nonneg _))
  have hle := (card_le_card hsb).trans <| card_biUnion_le.trans <|
    sum_le_sum (g := fun C => (cV F W C).card - 1 + Nat.floor (ε * (cV F W C).card))
      fun C _ => card_image_le.trans <| by
        obtain ⟨hne, hcn⟩ := cV_cn F W C
        exact hsp _ hne (le_trans (by exact_mod_cast card_le_card fun _ h =>
          ((mem_cV F W C _).mp h).1) hW) hcn
  rw [sum_add_distrib] at hle; change (F.induce (W : Set V)).edgeFinset.card ≤ _; omega

end

def attachGraph {V₁ V₂ : Type*} (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    (Z₀ : Finset V₁) {B₀ : Finset V₂} (π : Z₀ ≃ B₀) : SimpleGraph (V₁ ⊕ V₂) where
  Adj u v :=
    match u, v with
    | Sum.inl x₁, Sum.inl x₂ => H₁.Adj x₁ x₂
    | Sum.inr y₁, Sum.inr y₂ => H₂.Adj y₁ y₂
    | Sum.inl x, Sum.inr y => ∃ hx : x ∈ Z₀, (π ⟨x, hx⟩ : V₂) = y
    | Sum.inr y, Sum.inl x => ∃ hx : x ∈ Z₀, (π ⟨x, hx⟩ : V₂) = y
  symm := ⟨fun u v h =>
    match u, v with
    | Sum.inl _, Sum.inl _ => (H₁.adj_comm _ _).mp h
    | Sum.inr _, Sum.inr _ => (H₂.adj_comm _ _).mp h
    | Sum.inl _, Sum.inr _ => h
    | Sum.inr _, Sum.inl _ => h⟩
  loopless := ⟨fun u h =>
    match u with
    | Sum.inl _ => H₁.loopless.irrefl _ h
    | Sum.inr _ => H₂.loopless.irrefl _ h⟩

section

open Finset SimpleGraph

open scoped Classical in
lemma p642_eemp {V : Type*} (F : SimpleGraph V) :
    inducedEdgeCount F ∅ = 0 := by
  rw [inducedEdgeCount, card_eq_zero, eq_empty_iff_forall_notMem]
  exact fun e _ => Sym2.ind (fun x _ => notMem_empty x.1 x.2) e

open scoped Classical in
lemma p642_eatt {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (Z₀ : Finset V₁) {B₀ : Finset V₂} (π : Z₀ ≃ B₀)
    (W₁ : Finset V₁) (W₂ : Finset V₂) :
    inducedEdgeCount (attachGraph H₁ H₂ Z₀ π) (sumFinset W₁ W₂) ≤
      inducedEdgeCount H₁ W₁ + inducedEdgeCount H₂ W₂ +
        ((Z₀.attach.filter fun z => z.1 ∈ W₁).filter fun z => (π z).1 ∈ W₂).card := by
  let W := sumFinset W₁ W₂
  have inL : ∀ {x}, x ∈ W₁ → Sum.inl x ∈ W := fun h => mem_union_left _ (mem_map.mpr ⟨_, h, rfl⟩)
  have inR : ∀ {y}, y ∈ W₂ → Sum.inr y ∈ W := fun h => mem_union_right _ (mem_map.mpr ⟨_, h, rfl⟩)
  let E₁ := (H₁.induce (W₁ : Set V₁)).edgeFinset.image (Sym2.map fun x : W₁ => (⟨_, inL x.2⟩ : W))
  let E₂ := (H₂.induce (W₂ : Set V₂)).edgeFinset.image (Sym2.map fun y : W₂ => (⟨_, inR y.2⟩ : W))
  let Mf := (Z₀.attach.filter fun z => z.1 ∈ W₁).filter fun z => (π z).1 ∈ W₂
  let E₃ := Mf.attach.image fun ⟨z, hz⟩ =>
    s((⟨_, inL (mem_filter.mp (mem_filter.mp hz).1).2⟩ : W), ⟨_, inR (mem_filter.mp hz).2⟩)
  have hsb : ((attachGraph H₁ H₂ Z₀ π).induce (W : Set _)).edgeFinset ⊆ E₁ ∪ E₂ ∪ E₃ := by
    intro e he; induction e using Sym2.ind with
    | _ u v =>
        have ha : (attachGraph H₁ H₂ Z₀ π).Adj u.1 v.1 := mem_edgeFinset.mp he
        obtain ⟨u, hu⟩ := u; obtain ⟨v, hv⟩ := v
        cases u <;> cases v
        · exact mem_union_left _ (mem_union_left _ (mem_image.mpr
            ⟨s(⟨_, by simpa [W, sumFinset] using hu⟩, ⟨_, by simpa [W, sumFinset] using hv⟩),
             mem_edgeFinset.mpr ha, rfl⟩))
        · obtain ⟨hz, hπ⟩ := ha
          exact mem_union_right _ (mem_image.mpr ⟨⟨⟨_, hz⟩, by
            simp [Mf, hπ, show _ ∈ W₁ by simpa [W, sumFinset] using hu,
              show _ ∈ W₂ by simpa [W, sumFinset] using hv]⟩, mem_attach _ _, by simp [hπ]⟩)
        · obtain ⟨hz, hπ⟩ := ha
          exact mem_union_right _ (mem_image.mpr ⟨⟨⟨_, hz⟩, by
            simp [Mf, hπ, show _ ∈ W₁ by simpa [W, sumFinset] using hv,
              show _ ∈ W₂ by simpa [W, sumFinset] using hu]⟩, mem_attach _ _,
            by rw [Sym2.eq_swap]; simp [hπ]⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
            ⟨s(⟨_, by simpa [W, sumFinset] using hu⟩, ⟨_, by simpa [W, sumFinset] using hv⟩),
             mem_edgeFinset.mpr ha, rfl⟩))
  exact ((card_le_card hsb).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))).trans
    (Nat.add_le_add (Nat.add_le_add card_image_le card_image_le)
      (card_image_le.trans card_attach.le))

lemma p642_ceil {k : ℕ} {q : ℚ} (h : (k : ℚ) ≤ q) : k ≤ Nat.ceil q := by
  exact_mod_cast h.trans (Nat.le_ceil q)

open scoped Classical in
lemma p642_mrow {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {Δ A M₀ v d : ℕ} (hΔ : 2 ≤ Δ) (hA : 1 ≤ A)
    (hM₀ : 1 ≤ M₀) (hv2 : 2 ≤ v) (hvM : 2 * v ≤ M₀) (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    (Z₀ : Finset V₁) (B₀ : Finset V₂) (hZ₀ : Z₀.card = M₀) (hB₀ : B₀.card = M₀)
    (hV : Fintype.card V₁ + Fintype.card V₂ ≤ A * M₀)
    (hd₁ : ∀ x, H₁.degree x ≤ Δ) (hd₂ : ∀ y, H₂.degree y ≤ Δ) :
    (∑ π : Z₀ ≃ B₀, ((univ : Finset (Finset V₁ × Finset V₂)).filter fun p =>
      p.1.card + p.2.card = v ∧ 1 ≤ p.1.card ∧ 1 ≤ p.2.card ∧
      cCnt H₁ p.1 + cCnt H₂ p.2 + d ≤
        ((Z₀.attach.filter fun z => z.1 ∈ p.1).filter fun z => (π z).1 ∈ p.2).card ∧
      ((Z₀.attach.filter fun z => z.1 ∈ p.1).filter fun z => (π z).1 ∈ p.2).card ≤
        min p.1.card p.2.card).card : ℚ) ≤
    (v : ℚ) ^ 4 * ((384 * A * Δ : ℕ) : ℚ) ^ v * (v / M₀) ^ d * Fintype.card (Z₀ ≃ B₀) := by
  rw [p642_efac (n := M₀) (by simp [hZ₀]) (by simp [hB₀])]
  let cr (π : Z₀ ≃ B₀) (W₁ : Finset V₁) (W₂ : Finset V₂) :=
    ((Z₀.attach.filter fun z => z.1 ∈ W₁).filter fun z => (π z).1 ∈ W₂).card
  let Ps (tr : ℕ × ℕ × ℕ) :=
    (univ.filter fun W₁ : Finset V₁ => W₁.card = tr.1 ∧ cCnt H₁ W₁ = tr.2.1) ×ˢ
    (univ.filter fun W₂ : Finset V₂ => W₂.card = v - tr.1 ∧ cCnt H₂ W₂ = tr.2.2)
  let Ts := (Ico 1 v ×ˢ (Ico 1 v ×ˢ Ico 1 v)).filter fun tr =>
    tr.2.1 ≤ tr.1 ∧ tr.2.2 ≤ v - tr.1 ∧ tr.2.1 + tr.2.2 + d ≤ min tr.1 (v - tr.1)
  have hfx : ∀ tr ∈ Ts, (∑ p ∈ Ps tr, (univ.filter fun π : Z₀ ≃ B₀ =>
      tr.2.1 + tr.2.2 + d ≤ cr π p.1 p.2).card : ℚ) ≤
      ((384 * A * Δ : ℕ) : ℚ) ^ v * (v / M₀) ^ d * M₀.factorial := by
    intro ⟨v₁, c₁, c₂⟩ htr
    simp only [Ts, Ps, mem_filter, mem_product, mem_Ico] at htr ⊢
    obtain ⟨⟨⟨_, hv₁v⟩, ⟨hc₁1, _⟩, ⟨hc₂1, _⟩⟩, hc₁v, hc₂v, htmin⟩ := htr
    let c := c₁ + c₂; let t := c + d
    have hpr : ∀ p : Finset V₁ × Finset V₂, p.1.card = v₁ → p.2.card = v - v₁ →
        ((univ.filter fun π : Z₀ ≃ B₀ => t ≤ cr π p.1 p.2).card : ℚ) ≤
          4 ^ v * (v / M₀) ^ t * M₀.factorial := fun ⟨W₁, W₂⟩ hW₁ hW₂ => by
      let U := Z₀.attach.filter fun z => z.1 ∈ W₁; let W := B₀.attach.filter fun b => b.1 ∈ W₂
      have hUc : U.card ≤ v₁ := hW₁ ▸ card_le_card_of_injOn Subtype.val
        (fun _ h => (mem_filter.mp h).2) fun _ _ _ _ => Subtype.ext
      have hWc : W.card ≤ v - v₁ := hW₂ ▸ card_le_card_of_injOn Subtype.val
        (fun _ h => (mem_filter.mp h).2) fun _ _ _ _ => Subtype.ext
      have hh := p642_ehit (N := M₀) (t := t) (by simp [hZ₀]) (by simp [hB₀])
        (by omega) U W
      have hce : ∀ π : Z₀ ≃ B₀, cr π W₁ W₂ = (U.filter fun z => π z ∈ W).card :=
        fun _ => congrArg card (by ext; simp [U, W])
      simp only [← hce] at hh
      have hp2 : U.card.choose t * W.card.choose t * 2 ^ t ≤ 4 ^ v :=
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.choose_le_two_pow _ _)
          (Nat.choose_le_two_pow _ _))).trans <| by
            rw [← pow_add, ← pow_add, show (4 : ℕ) ^ v = 2 ^ (2 * v) by rw [pow_mul]; norm_num]
            exact Nat.pow_le_pow_right (by omega) (by omega)
      have hnt : (univ.filter fun π : Z₀ ≃ B₀ => t ≤ cr π W₁ W₂).card * M₀ ^ t ≤
          4 ^ v * v ^ t * M₀.factorial :=
        calc _ ≤ U.card.choose t * (W.card.choose t * t.factorial) * (2 ^ t * M₀.factorial) := hh
          _ = U.card.choose t * W.card.choose t * 2 ^ t * t.factorial * M₀.factorial := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hp2
              (t.factorial_le_pow.trans (Nat.pow_le_pow_left (by omega) t)))
      rw [show (4 : ℚ) ^ v * (v / M₀) ^ t * M₀.factorial =
          (4 ^ v * (v : ℚ) ^ t * M₀.factorial) / M₀ ^ t by rw [div_pow]; ring,
        le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hM₀) t)]
      exact_mod_cast hnt
    have hcnt := Nat.mul_le_mul (p642_ccomp H₁ (by omega) hd₁ hc₁1 hc₁v)
      (p642_ccomp H₂ (by omega) hd₂ hc₂1 hc₂v)
    have hA1 : (1 : ℚ) ≤ A := by exact_mod_cast hA
    have hpq : (((Fintype.card V₁).choose c₁ * (Fintype.card V₂).choose c₂ : ℕ) : ℚ) ≤
        (3 * (A : ℚ)) ^ v * (M₀ / c) ^ c :=
      (show _ ≤ ((A * M₀).choose c : ℚ) by
          exact_mod_cast (p642_chmul ..).trans (Nat.choose_le_choose c hV)).trans <|
        (p642_chdiv (A * M₀) c (by omega)).trans <| by
          rw [Nat.cast_mul, ← mul_assoc, mul_div_assoc, mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega))
            (by positivity)
    have hMne : (M₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsp : ((M₀ : ℚ) / c) ^ c * (v / M₀) ^ t = ((v : ℚ) / c) ^ c * (v / M₀) ^ d := by
      rw [show ((v : ℚ) / M₀) ^ t = (v / M₀) ^ c * (v / M₀) ^ d from pow_add _ c d,
        ← mul_assoc, ← mul_pow, show (M₀ : ℚ) / c * (v / M₀) = v / c by field_simp [hMne, hcne]]
    refine (sum_le_sum fun p hp => hpr p (mem_filter.mp (mem_product.mp hp).1).2.1
      (mem_filter.mp (mem_product.mp hp).2).2.1).trans ?_
    simp only [sum_const, card_product, nsmul_eq_mul]
    have hpr : (((Fintype.card V₁).choose c₁ * (8 * Δ) ^ v₁ *
        ((Fintype.card V₂).choose c₂ * (8 * Δ) ^ (v - v₁)) : ℕ) : ℚ) ≤
        (3 * (A : ℚ)) ^ v * (M₀ / c) ^ c * (8 * (Δ : ℚ)) ^ v := by
      rw [show (((Fintype.card V₁).choose c₁ * (8 * Δ) ^ v₁ *
          ((Fintype.card V₂).choose c₂ * (8 * Δ) ^ (v - v₁)) : ℕ) : ℚ) =
          (((Fintype.card V₁).choose c₁ * (Fintype.card V₂).choose c₂ : ℕ) : ℚ) *
            (8 * (Δ : ℚ)) ^ v by
        push_cast; rw [← (by rw [← pow_add, Nat.add_sub_of_le hv₁v.le] :
          (8 * (Δ : ℚ)) ^ v₁ * (8 * Δ) ^ (v - v₁) = (8 * Δ) ^ v)]; ring]
      exact mul_le_mul_of_nonneg_right hpq (by positivity)
    calc _ ≤ (3 * (A : ℚ)) ^ v * (M₀ / c) ^ c * (8 * (Δ : ℚ)) ^ v *
            (4 ^ v * (v / M₀) ^ t * M₀.factorial) := mul_le_mul_of_nonneg_right
            (le_trans (by exact_mod_cast hcnt) hpr) (by positivity)
      _ = (3 * (A : ℚ)) ^ v * (8 * (Δ : ℚ)) ^ v * 4 ^ v * ((v : ℚ) / c) ^ c *
            (v / M₀) ^ d * M₀.factorial :=
          (by ring : _ = (3 * (A : ℚ)) ^ v * (8 * Δ) ^ v * 4 ^ v *
            (((M₀ : ℚ) / c) ^ c * (v / M₀) ^ t) * M₀.factorial).trans (by rw [hsp]; ring)
      _ ≤ (3 * (A : ℚ)) ^ v * (8 * (Δ : ℚ)) ^ v * 4 ^ v * 4 ^ v *
            (v / M₀) ^ d * M₀.factorial := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (p642_div4 (by omega) (by omega))
              (by positivity)) (by positivity)) (by positivity)
      _ = _ := by
          rw [show ((384 * A * Δ : ℕ) : ℚ) = 3 * A * (8 * Δ) * 4 * 4 by push_cast; ring]
          simp only [mul_pow]
  have hdj : (Ts : Set (ℕ × ℕ × ℕ)).PairwiseDisjoint Ps := fun _ _ _ _ hne =>
    disjoint_left.mpr fun _ ha hb => hne <| by
      simp only [Ps, mem_product, mem_filter, mem_univ, true_and] at ha hb
      exact Prod.ext (ha.1.1.symm.trans hb.1.1)
        (Prod.ext (ha.1.2.symm.trans hb.1.2) (ha.2.2.symm.trans hb.2.2))
  have hsw : ∑ π : Z₀ ≃ B₀, ((univ : Finset (Finset V₁ × Finset V₂)).filter fun p =>
      p.1.card + p.2.card = v ∧ 1 ≤ p.1.card ∧ 1 ≤ p.2.card ∧
      cCnt H₁ p.1 + cCnt H₂ p.2 + d ≤ cr π p.1 p.2 ∧
      cr π p.1 p.2 ≤ min p.1.card p.2.card).card ≤
      ∑ tr ∈ Ts, ∑ p ∈ Ps tr,
        (univ.filter fun π : Z₀ ≃ B₀ => tr.2.1 + tr.2.2 + d ≤ cr π p.1 p.2).card := by
    simp_rw [card_filter]; rw [sum_comm]; simp_rw [← card_filter]
    rw [← sum_subset (subset_univ (Ts.biUnion Ps)) fun p _ hp => by
      rw [card_eq_zero, filter_eq_empty_iff]; intro _ _ ⟨hv, h1, h2, hlo, hhi⟩
      have hc1 := cCnt_pos H₁ (card_pos.mp h1); have hc2 := cCnt_pos H₂ (card_pos.mp h2)
      have hl1 := cCnt_le H₁ p.1; have hl2 := cCnt_le H₂ p.2; have := hlo.trans hhi
      exact hp (mem_biUnion.mpr ⟨(p.1.card, cCnt H₁ p.1, cCnt H₂ p.2),
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨h1, by omega⟩, mem_product.mpr
          ⟨mem_Ico.mpr ⟨hc1, show cCnt H₁ p.1 < v by omega⟩,
           mem_Ico.mpr ⟨hc2, show cCnt H₂ p.2 < v by omega⟩⟩⟩,
          hl1, show cCnt H₂ p.2 ≤ v - p.1.card by omega,
          show cCnt H₁ p.1 + cCnt H₂ p.2 + d ≤ min p.1.card (v - p.1.card) by omega⟩,
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩,
          mem_filter.mpr ⟨mem_univ _, show p.2.card = v - p.1.card by omega, rfl⟩⟩⟩),
      sum_biUnion hdj]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ hp => card_le_card fun π hπ => by
      have := (mem_filter.mp (mem_product.mp hp).1).2.2
      have := (mem_filter.mp (mem_product.mp hp).2).2.2
      have := (mem_filter.mp hπ).2.2.2.2.1
      exact mem_filter.mpr ⟨mem_univ π, by omega⟩
  have htc : Ts.card ≤ v ^ 4 := (card_filter_le _ _).trans <| by
    simp only [card_product, Nat.card_Ico]
    refine (Nat.mul_le_mul (Nat.sub_le v 1)
      (Nat.mul_le_mul (Nat.sub_le v 1) (Nat.sub_le v 1))).trans ?_
    rw [show v ^ 4 = v * (v * (v * v)) by ring]; exact Nat.le_mul_of_pos_left _ (by omega)
  rw [← Nat.cast_sum]
  refine ((Nat.cast_le.mpr hsw).trans (by
    push_cast; exact sum_le_sum hfx)).trans ?_
  simp only [sum_const, nsmul_eq_mul]
  rw [mul_assoc ((v : ℚ) ^ 4), mul_assoc ((v : ℚ) ^ 4)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast htc) (by positivity)

open scoped Classical in
theorem random_matching_params {Δ₁ Δ₂ A₁ A₂ : ℕ} {γ₁ γ₂ ε₁ ε₂ ε : ℚ}
    (hΔ₁ : 2 ≤ Δ₁) (hΔ₂ : 2 ≤ Δ₂) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂)
    (hγ₁0 : 0 < γ₁) (hγ₁1 : γ₁ ≤ 1 / 2) (hγ₂0 : 0 < γ₂) (hγ₂1 : γ₂ ≤ 1 / 2)
    (hε₁0 : 0 ≤ ε₁) (hε₁ : ε₁ < ε) (hε₂0 : 0 ≤ ε₂) (hε₂ : ε₂ < ε) (hε : ε ≤ 1 / 32) :
    ∃ (D_cap M_star : ℕ) (γ_out : ℚ),
      1 ≤ M_star ∧ 0 < γ_out ∧ γ_out ≤ 1 / 2 ∧ γ_out ≤ γ₁ ∧ γ_out ≤ γ₂ ∧
      ∀ M₀ ≥ M_star,
        ∀ (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
          (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (Z₀ : Finset V₁) (B₀ : Finset V₂),
          Z₀.card = M₀ → B₀.card = M₀ →
          Fintype.card V₁ ≤ A₁ * M₀ → Fintype.card V₂ ≤ A₂ * M₀ →
          (∀ v, H₁.degree v ≤ Δ₁) → (∀ v, H₂.degree v ≤ Δ₂) →
          IsTreeSparse H₁ (γ₁ * (M₀ : ℚ)) ε₁ → IsTreeSparse H₂ (γ₂ * (M₀ : ℚ)) ε₂ →
          ∃ (π : Z₀ ≃ B₀) (D₀ : Finset V₂),
            D₀ ⊆ B₀ ∧ D₀.card ≤ D_cap ∧
            IsTreeSparse
              ((attachGraph H₁ H₂ Z₀ π).induce {u : V₁ ⊕ V₂ | ∀ y, u = Sum.inr y → y ∉ D₀})
              (γ_out * (M₀ : ℚ)) ε := by
  have _ := hΔ₂; have _ := hγ₁1; have _ := hγ₂1; have _ := hA₂
  let εb := max ε₁ ε₂; have hεb0 : 0 ≤ εb := le_max_of_le_left hε₁0
  let δ := ε - εb; have hδ0 : 0 < δ := sub_pos.mpr (max_lt hε₁ hε₂)
  let Δ := max Δ₁ Δ₂; let A := A₁ + A₂; let K₀ := 384 * A * Δ
  have hK₀ : 1 ≤ K₀ := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  let Vs := Nat.ceil (4 / δ)
  have hVs : 5 ≤ Vs := p642_ceil (by rw [le_div_iff₀ hδ0]; linarith : (5 : ℚ) ≤ 4 / δ)
  let γo : ℚ := min (min γ₁ γ₂) (min (1 / 2) (((32 * (K₀ : ℚ)) ^ Vs)⁻¹))
  have hK₀p : (0 : ℚ) < K₀ := Nat.cast_pos.mpr hK₀
  have hγp : 0 < γo := lt_min (lt_min hγ₁0 hγ₂0) (lt_min (by norm_num) (by positivity))
  let Ms := max (2 * Vs) (8 * ∑ v ∈ Ico 2 Vs, v ^ 5 * K₀ ^ v + 1)
  refine ⟨4 * ∑ v ∈ Ico 2 Vs, v ^ 4 * K₀ ^ v, Ms, γo, by omega, hγp,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),
    fun M₀ hM₀ V₁ V₂ _ _ _ _ H₁ H₂ Z₀ B₀ hZ₀ hB₀ hV₁ hV₂ hd₁ hd₂ hsp₁ hsp₂ => ?_⟩
  have : Nonempty (Z₀ ≃ B₀) := ⟨Fintype.equivOfCardEq (by simp [hZ₀, hB₀])⟩
  let cr (π : Z₀ ≃ B₀) (W₁ : Finset V₁) (W₂ : Finset V₂) :=
    ((Z₀.attach.filter fun z => z.1 ∈ W₁).filter fun z => (π z).1 ∈ W₂).card
  let dof (v : ℕ) := Nat.floor (ε * v) - Nat.floor (εb * v)
  let row (v d : ℕ) (π : Z₀ ≃ B₀) := (univ : Finset (Finset V₁ × Finset V₂)).filter fun p =>
    p.1.card + p.2.card = v ∧ 1 ≤ p.1.card ∧ 1 ≤ p.2.card ∧
    cCnt H₁ p.1 + cCnt H₂ p.2 + d ≤ cr π p.1 p.2 ∧ cr π p.1 p.2 ≤ min p.1.card p.2.card
  have hbg : 8 * ∑ v ∈ Ico 2 Vs, (v : ℚ) ^ 5 * K₀ ^ v < M₀ := by
    have hq : ((8 * ∑ v ∈ Ico 2 Vs, v ^ 5 * K₀ ^ v + 1 : ℕ) : ℚ) ≤ M₀ := by
      exact_mod_cast (le_max_right _ _).trans hM₀
    push_cast at hq; linarith
  have hγ32 : γo ≤ ((2 * (2 ^ 4 : ℚ) * K₀) ^ Vs)⁻¹ := by
    rw [show (2 : ℚ) * 2 ^ 4 * K₀ = 32 * K₀ by ring]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨π, hπ0, hπ1, hπ2⟩ := p642_rpick row dof (k := 4) (N := M₀) hK₀ hVs (by omega)
    hγp hγ32 hbg
    (fun v d hv2 hvγ _ => by
      have : (v : ℚ) ≤ (1 / 2) * M₀ := hvγ.trans (mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans (min_le_left _ _)) (Nat.cast_nonneg M₀))
      exact p642_mrow (le_max_of_le_left hΔ₁) (by omega) (by omega) hv2
        (show 2 * v ≤ M₀ by exact_mod_cast (by linarith : 2 * (v : ℚ) ≤ M₀)) H₁ H₂ Z₀ B₀ hZ₀ hB₀
        ((Nat.add_le_add hV₁ hV₂).trans_eq (add_mul A₁ A₂ M₀).symm)
        (fun x => (hd₁ x).trans (le_max_left _ _)) (fun y => (hd₂ y).trans (le_max_right _ _)))
    (fun v hv => by
      have hδV : (4 : ℚ) ≤ δ * Vs := by
        have := Nat.le_ceil (4 / δ); rwa [div_le_iff₀ hδ0, mul_comm] at this
      have hδv : (4 : ℚ) ≤ δ * v :=
        hδV.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hv) hδ0.le)
      have h1 := Nat.sub_one_lt_floor (ε * v)
      have h2 := Nat.floor_le (mul_nonneg hεb0 (Nat.cast_nonneg v))
      have hsb : (dof v : ℚ) = Nat.floor (ε * v) - Nat.floor (εb * v) := Nat.cast_sub
        (Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg v)))
      have hdq : (3 / 4 : ℚ) * δ * v < dof v := by
        have : ε * v - εb * v = δ * v := by ring
        linarith
      have ha : (3 : ℚ) * v ≤ (3 / 4) * (δ * Vs) * v :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg v)
      have hb := mul_lt_mul_of_pos_left hdq (Nat.cast_pos.mpr (by omega) : (0 : ℚ) < Vs)
      have hvp : (0 : ℚ) < v := Nat.cast_pos.mpr (by omega)
      exact ⟨by exact_mod_cast (by linarith : (v : ℚ) < Vs * dof v).le,
        (Nat.sub_le _ _).trans (Nat.floor_le_of_le (by nlinarith))⟩)
  let Vl := (Ico 2 Vs).filter fun v : ℕ => (v : ℚ) ≤ γo * M₀
  let S₀ := Vl.biUnion fun v => row v 0 π
  have hpk : ∀ p ∈ S₀, ∃ b ∈ B₀, b ∈ p.2 := fun p hp => by
    obtain ⟨_, -, hp'⟩ := mem_biUnion.mp hp
    obtain ⟨_, h1, _, hlo, _⟩ := (mem_filter.mp hp').2
    have := cCnt_pos H₁ (card_pos.mp h1)
    obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < cr π p.1 p.2)
    exact ⟨(π z).1, (π z).2, (mem_filter.mp hz).2⟩
  choose pk hpkB hpkW using hpk
  let D₀ := S₀.attach.image fun x => pk x.1 x.2
  refine ⟨π, D₀, fun b hb => by obtain ⟨x, -, rfl⟩ := mem_image.mp hb; exact hpkB x.1 x.2,
    card_image_le.trans (card_attach.le.trans (card_biUnion_le.trans hπ0)),
    fun W hWne hWle _ => ?_⟩
  let Sk : Set (V₁ ⊕ V₂) := {u | ∀ y, u = Sum.inr y → y ∉ D₀}
  let Wf : Finset (V₁ ⊕ V₂) := W.map ⟨Subtype.val, Subtype.val_injective⟩
  let W₁ : Finset V₁ := univ.filter fun x => Sum.inl x ∈ Wf
  let W₂ : Finset V₂ := univ.filter fun y => Sum.inr y ∈ Wf
  have hWeq : sumFinset W₁ W₂ = Wf := by ext u; cases u <;> simp [sumFinset, W₁, W₂]
  have hcW : W₁.card + W₂.card = W.card := by
    have : (sumFinset W₁ W₂).card = W₁.card + W₂.card := by
      rw [sumFinset, card_union_of_disjoint (disjoint_left.mpr (by simp)), card_map, card_map]
    rw [← this, hWeq, card_map]
  have hdj : ∀ y ∈ W₂, y ∉ D₀ := fun y hy => by
    obtain ⟨⟨u, hu⟩, -, he⟩ := mem_map.mp (mem_filter.mp hy).2
    exact hu y (he : u = Sum.inr y)
  have heqE : inducedEdgeCount ((attachGraph H₁ H₂ Z₀ π).induce Sk) W =
      inducedEdgeCount (attachGraph H₁ H₂ Z₀ π) (sumFinset W₁ W₂) := by
    rw [hWeq]
    let iso : (((attachGraph H₁ H₂ Z₀ π).induce Sk).induce (W : Set Sk)) ≃g
        ((attachGraph H₁ H₂ Z₀ π).induce (Wf : Set (V₁ ⊕ V₂))) :=
      { toFun := fun x => ⟨x.1.1, mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y =>
          let ys : Sk := ⟨y.1, fun z hz => hdj z (mem_filter.mpr ⟨by simp, hz ▸ y.2⟩)⟩
          ⟨ys, by obtain ⟨a, ha, he⟩ := mem_map.mp y.2
                  exact (Subtype.ext (he : a.1 = ys.1) : a = ys) ▸ ha⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
    unfold inducedEdgeCount
    simp only [SimpleGraph.edgeFinset, Set.toFinset_card]; exact Fintype.card_congr iso.mapEdgeSet
  rw [heqE]
  have hle₁ : (W₁.card : ℚ) ≤ γ₁ * M₀ := (by exact_mod_cast (by omega : W₁.card ≤ W.card) :
    (W₁.card : ℚ) ≤ W.card).trans <| hWle.trans (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (min_le_left _ _)) (Nat.cast_nonneg M₀))
  have hle₂ : (W₂.card : ℚ) ≤ γ₂ * M₀ := (by exact_mod_cast (by omega : W₂.card ≤ W.card) :
    (W₂.card : ℚ) ≤ W.card).trans <| hWle.trans (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (min_le_right _ _)) (Nat.cast_nonneg M₀))
  have he₁ := p642_esp hsp₁ hε₁0 W₁ hle₁
  have he₂ := p642_esp hsp₂ hε₂0 W₂ hle₂
  have hat := p642_eatt H₁ H₂ Z₀ π W₁ W₂
  by_cases h1 : W₁.Nonempty
  · by_cases h2 : W₂.Nonempty
    · by_contra hbad
      have := cCnt_le H₁ W₁; have := cCnt_le H₂ W₂
      have hfs : Nat.floor (ε₁ * W₁.card) + Nat.floor (ε₂ * W₂.card) ≤ Nat.floor (εb * W.card) :=
        (Nat.add_le_add
          (Nat.floor_mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))
          (Nat.floor_mono (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Nat.cast_nonneg _)))).trans <| Nat.le_floor <| by
          have := Nat.floor_le (mul_nonneg hεb0 (Nat.cast_nonneg W₁.card))
          have := Nat.floor_le (mul_nonneg hεb0 (Nat.cast_nonneg W₂.card))
          rw [← hcW]; push_cast; linarith
      have := Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith : εb ≤ ε)
        (Nat.cast_nonneg W.card))
      have hlo : cCnt H₁ W₁ + cCnt H₂ W₂ + dof W.card ≤ cr π W₁ W₂ := by
        dsimp only [dof, cr] at *; omega
      have hhi : cr π W₁ W₂ ≤ min W₁.card W₂.card := le_min
        ((card_filter_le _ _).trans <| card_le_card_of_injOn Subtype.val
          (fun _ h => (mem_filter.mp h).2) fun _ _ _ _ => Subtype.ext)
        (card_le_card_of_injOn (fun z => (π z).1)
          (fun _ h => (mem_filter.mp h).2) fun _ _ _ _ h => π.injective (Subtype.ext h))
      have hc1 := card_pos.mpr h1; have hc2 := card_pos.mpr h2
      rcases lt_or_ge W.card Vs with hlt | hge
      · have hvL : W.card ∈ Vl := mem_filter.mpr
          ⟨mem_Ico.mpr ⟨by omega, hlt⟩, hWle⟩
        rcases eq_or_lt_of_le ((Nat.le_add_right _ _).trans hlo) with heq | hgt
        · have hm : (W₁, W₂) ∈ S₀ := mem_biUnion.mpr ⟨W.card, hvL,
            mem_filter.mpr ⟨by simp, hcW, hc1, hc2, by dsimp only at *; omega, hhi⟩⟩
          exact hdj (pk _ hm) (hpkW _ hm)
            (mem_image.mpr ⟨⟨_, hm⟩, mem_attach _ _, rfl⟩)
        · exact hπ1 W.card hvL (W₁, W₂) (mem_filter.mpr ⟨by simp, hcW, hc1, hc2, hgt, hhi⟩)
      · exact hπ2 W.card (mem_Icc.mpr ⟨hge, Nat.le_floor hWle⟩) (W₁, W₂)
          (mem_filter.mpr ⟨by simp, hcW, hc1, hc2, hlo, hhi⟩)
    · have h2e := not_nonempty_iff_eq_empty.mp h2
      have hWc : W₁.card = W.card := by simpa [h2e] using hcW
      have := cCnt_pos H₁ h1
      have := Nat.floor_mono (mul_le_mul_of_nonneg_right hε₁.le (Nat.cast_nonneg W.card))
      have ha' : inducedEdgeCount (attachGraph H₁ H₂ Z₀ π) (sumFinset W₁ W₂) ≤
          inducedEdgeCount H₁ W₁ := hat.trans (by simp [h2e, p642_eemp])
      rw [hWc] at he₁; omega
  · have h1e := not_nonempty_iff_eq_empty.mp h1
    have hWc : W₂.card = W.card := by simpa [h1e] using hcW
    have := cCnt_pos H₂ (card_pos.mp (hWc.symm ▸ card_pos.mpr hWne))
    have := Nat.floor_mono (mul_le_mul_of_nonneg_right hε₂.le (Nat.cast_nonneg W.card))
    have ha' : inducedEdgeCount (attachGraph H₁ H₂ Z₀ π) (sumFinset W₁ W₂) ≤
        inducedEdgeCount H₂ W₂ := hat.trans (by simp [h1e, p642_eemp])
    rw [hWc] at he₂; omega

end

theorem twMF {α : Type*} {p : α → Prop} [DecidablePred p] {s : Finset α} {a : α} :
    a ∈ s.filter p ↔ a ∈ s ∧ p a := Finset.mem_filter

theorem twGeom {Δ g : ℕ} (hΔ : 2 ≤ Δ) : ∑ t ∈ Finset.Icc 1 g, Δ ^ t < Δ ^ (g + 1) := by
  have h : ∀ k, (Δ - 1) * ∑ t ∈ Finset.Icc 1 k, Δ ^ t + Δ = Δ ^ (k + 1) := fun k => by
    induction k with
    | zero => simp
    | succ m ih =>
      have hs : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.sum_insert (by simp), mul_add, add_assoc, ih, ← Nat.add_one_mul,
        Nat.sub_add_cancel (by omega), ← pow_succ']
  have := Nat.le_mul_of_pos_left (∑ t ∈ Finset.Icc 1 g, Δ ^ t) (show 0 < Δ - 1 by omega)
  linarith [h g]

open scoped Classical in
theorem twWCard {V : Type*} [Fintype V] (F : SimpleGraph V) (Δ : ℕ)
    (hdeg : ∀ v, F.degree v ≤ Δ) (z : V) :
    ∀ t, (Finset.univ.filter fun w : V => ∃ p : F.Walk z w, p.length = t).card ≤ Δ ^ t
  | 0 => (Finset.card_le_card fun w hw => by
      rcases (twMF.1 hw).2 with ⟨_ | _, hp⟩
      · exact Finset.mem_singleton_self z
      · simp at hp).trans (by simp)
  | t + 1 => by
    let prev := Finset.univ.filter fun u : V => ∃ q : F.Walk z u, q.length = t
    calc (Finset.univ.filter fun w : V => ∃ p : F.Walk z w, p.length = t + 1).card
        ≤ (prev.biUnion fun u => F.neighborFinset u).card := Finset.card_le_card fun w hw => by
          rcases (twMF.1 hw).2 with ⟨p, hp⟩
          have hr' : p.reverse.length = t + 1 := by simpa using hp
          cases hr : p.reverse with
          | nil => simp [hr] at hr'
          | cons ha q =>
            simp only [hr, SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at hr'
            exact Finset.mem_biUnion.2 ⟨_, twMF.2
              ⟨by simp, q.reverse, by simpa using hr'⟩, (F.mem_neighborFinset _ _).2 ha.symm⟩
      _ ≤ ∑ u ∈ prev, (F.neighborFinset u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ prev, Δ := Finset.sum_le_sum fun u _ => by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg u
      _ = prev.card * Δ := by simp
      _ ≤ Δ ^ t * Δ := Nat.mul_le_mul_right Δ (twWCard F Δ hdeg z t)
      _ = Δ ^ (t + 1) := pow_succ Δ t

open scoped Classical in
theorem exists_dist_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (Δ g : ℕ) (hΔ : 2 ≤ Δ) (hg : 1 ≤ g) (hdeg : ∀ v, F.degree v ≤ Δ)
    (S : Finset V) :
    ∃ col : Fin (Δ ^ (g + 1)) → Finset V,
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (col c₁) (col c₂)) ∧
      Finset.univ.biUnion col = S ∧
      ∀ c, ∀ x ∈ col c, ∀ y ∈ col c, x ≠ y → ∀ w : F.Walk x y, g < w.length := by
  let _ := hg
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, fun _ _ _ => Finset.disjoint_empty_left _,
      Finset.eq_empty_iff_forall_notMem.2 (by simp), fun _ _ h => nomatch h⟩
  | @insert z S hz ih =>
    rcases ih with ⟨col, hdisj, hunion, hdist⟩
    let ball := Finset.univ.filter fun w : V => w ≠ z ∧ ∃ p : F.Walk z w, p.length ≤ g
    have hblt : ball.card < Δ ^ (g + 1) :=
      calc ball.card ≤ ((Finset.Icc 1 g).biUnion fun t =>
              Finset.univ.filter fun w : V => ∃ p : F.Walk z w, p.length = t).card :=
            Finset.card_le_card fun w hw => by
              rcases (twMF.1 hw).2 with ⟨hne, p, hp⟩
              refine Finset.mem_biUnion.2 ⟨p.length, Finset.mem_Icc.2 ⟨?_, hp⟩,
                twMF.2 ⟨Finset.mem_univ _, p, rfl⟩⟩
              cases p with | nil => exact (hne rfl).elim | cons _ _ => simp
        _ ≤ ∑ t ∈ Finset.Icc 1 g, _ := Finset.card_biUnion_le
        _ ≤ ∑ t ∈ Finset.Icc 1 g, Δ ^ t := Finset.sum_le_sum fun t _ => twWCard F Δ hdeg z t
        _ < Δ ^ (g + 1) := twGeom hΔ
    let forb : Finset (Fin (Δ ^ (g + 1))) := Finset.univ.filter fun c => (col c ∩ ball).Nonempty
    have hflt : forb.card < (Finset.univ : Finset (Fin (Δ ^ (g + 1)))).card := by
      have hpw : (forb : Set _).PairwiseDisjoint (fun c => col c ∩ ball) := fun _ _ _ _ h =>
        (hdisj _ _ h).mono Finset.inter_subset_left Finset.inter_subset_left
      calc forb.card ≤ ∑ c ∈ forb, (col c ∩ ball).card := by
            simpa using Finset.sum_le_sum fun c hc =>
              show 1 ≤ (col c ∩ ball).card from (twMF.1 hc).2.card_pos
        _ = (forb.biUnion fun c => col c ∩ ball).card := (Finset.card_biUnion hpw).symm
        _ ≤ ball.card := Finset.card_le_card (Finset.biUnion_subset.2 fun _ _ =>
            Finset.inter_subset_right)
        _ < _ := by simpa using hblt
    obtain ⟨c₀, -, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hflt
    have hno : ∀ y ∈ col c₀, y ≠ z → ∀ w : F.Walk z y, g < w.length := fun y hy hne w => by
      by_contra hle; exact hc₀ (twMF.2 ⟨Finset.mem_univ _, y, Finset.mem_inter.2
        ⟨hy, twMF.2 ⟨Finset.mem_univ _, hne, w, Nat.le_of_not_lt hle⟩⟩⟩)
    have hzn : ∀ c, z ∉ col c := fun c h => hz (hunion ▸ Finset.mem_biUnion.2 ⟨c, by simp, h⟩)
    refine ⟨Function.update col c₀ (insert z (col c₀)), fun c₁ c₂ hne => ?_, ?_,
      fun c x hx y hy hne w => ?_⟩
    · by_cases h1 : c₁ = c₀ <;> by_cases h2 : c₂ = c₀
      · exact (hne (h1.trans h2.symm)).elim
      · subst h1; simp [Function.update, h2, hzn c₂, hdisj c₁ c₂ hne]
      · subst h2; simp [Function.update, h1, hzn c₁, hdisj c₁ c₂ hne]
      · simp [Function.update, h1, h2, hdisj c₁ c₂ hne]
    · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert]
      refine ⟨fun ⟨c, hx⟩ => ?_, ?_⟩
      · by_cases hc : c = c₀
        · subst hc; exact (Finset.mem_insert.1 (by simpa using hx)).imp_right fun h =>
            hunion ▸ Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, h⟩
        · rw [Function.update_of_ne hc] at hx
          exact .inr (hunion ▸ Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, hx⟩)
      · rintro (rfl | hx)
        · exact ⟨c₀, by simp⟩
        · obtain ⟨c, -, hxc⟩ := Finset.mem_biUnion.1 (hunion ▸ hx)
          by_cases hc : c = c₀
          · subst hc; exact ⟨c, by simp [hxc]⟩
          · exact ⟨c, by simp [Function.update_of_ne hc, hxc]⟩
    · by_cases hc : c = c₀
      · subst hc; simp only [Function.update_self, Finset.mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact (hne rfl).elim
        · exact hno y hy hne.symm w
        · simpa using hno x hx hne w.reverse
        · exact hdist c x hx y hy hne w
      · rw [Function.update_of_ne hc] at hx hy; exact hdist c x hx y hy hne w

theorem isTreeSparse_mono {V : Type*} {G : SimpleGraph V} {τ₁ τ₂ ε₁ ε₂ : ℚ}
    (hG : IsTreeSparse G τ₁ ε₁) (hτ : τ₂ ≤ τ₁) (hε : ε₁ ≤ ε₂) : IsTreeSparse G τ₂ ε₂ := by
  intro W hWne hWcard hWconn
  refine (hG W hWne (hWcard.trans hτ) hWconn).trans ?_
  exact Nat.add_le_add_left (Nat.floor_mono (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _))) _

theorem isTreeSparse_induce {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    {τ ε : ℚ} (hG : IsTreeSparse G τ ε) : IsTreeSparse (G.induce {v | P v}) τ ε := by
  classical
  intro W hWne hWcard hWconn
  let S : Set V := {v | P v}
  let emb : S ↪ V := Function.Embedding.subtype _
  let W' : Finset V := W.map emb
  have hcard : W'.card = W.card := Finset.card_map emb
  have hW'ne : W'.Nonempty := by rwa [← Finset.card_pos, hcard, Finset.card_pos]
  let iso : (G.induce S).induce (W : Set S) ≃g G.induce (W' : Set V) :=
    { toEquiv :=
        { toFun := fun x => ⟨x.1.1, Finset.mem_coe.2 (Finset.mem_map_of_mem emb x.2)⟩
          invFun := fun y =>
            ⟨⟨y.1, by
                rcases Finset.mem_map.1 y.2 with ⟨z, _, hzy⟩
                change z.1 = y.1 at hzy; rw [← hzy]; exact z.2⟩,
             by
              rcases Finset.mem_map.1 y.2 with ⟨z, hz, hzy⟩
              have hzeq : (⟨y.1, by
                  rcases Finset.mem_map.1 y.2 with ⟨z', _, hz'⟩
                  change z'.1 = y.1 at hz'; rw [← hz']; exact z'.2⟩ : S) = z :=
                Subtype.ext hzy.symm
              exact Finset.mem_coe.2 (hzeq.symm ▸ hz)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }
  have hconn' : (G.induce (W' : Set V)).Connected := iso.connected_iff.1 hWconn
  have hedge : inducedEdgeCount (G.induce {v | P v}) W = inducedEdgeCount G W' := by
    unfold inducedEdgeCount
    rw [← SimpleGraph.card_edgeSet, ← SimpleGraph.card_edgeSet]
    exact Fintype.card_congr iso.mapEdgeSet
  rw [hedge, ← hcard]
  exact hG W' hW'ne (by simpa only [hcard] using hWcard) hconn'

end Light

noncomputable section

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {V U : Type} {G F : SimpleGraph V} {W W' : Finset V} {L : ℕ}

/-- Degree in a prescribed set, without changing the vertex type. -/
def dn (G : SimpleGraph V) (W : Finset V) (v : V) : ℕ := #(W.filter (G.Adj v))

/-- Count the vertices of one part with fewer than two witnesses. -/
def bad (F : SimpleGraph V) (W : Finset V) (P : V → Prop) : ℕ :=
  #(W.filter fun v => P v ∧ dn F W v ≤ 1)

def Bounded (F : SimpleGraph V) (W : Finset V) (L : ℕ) : Prop :=
  ∀ v ∈ W, dn F W v ≤ L

def Parts (G : SimpleGraph V) (B : Finset V) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → (u ∈ B ↔ v ∉ B)

def ThinTwo (G : SimpleGraph V) (B : Finset V) (L : ℕ) (t l r : ℚ) : Prop :=
  ∀ (W : Finset V) (F : SimpleGraph V), F ≤ G → Bounded F W L →
    (inducedEdgeCount G W : ℚ) ≤ (1+t) * W.card +
      l * bad F W (· ∉ B) + r * bad F W (· ∈ B)

def Thin (G : SimpleGraph V) (L : ℕ) (t c : ℚ) : Prop :=
  ∀ (W : Finset V) (F : SimpleGraph V), F ≤ G → Bounded F W L →
    (inducedEdgeCount G W : ℚ) ≤ (1+t) * W.card + c * bad F W (fun _ => True)

def Short (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ W : Finset V, W.Nonempty → W.card ≤ g → inducedEdgeCount G W < W.card

theorem dn_mono (hs : W ⊆ W') (hf : F ≤ G) (x : V) : dn F W x ≤ dn G W' x :=
  card_le_card fun _ hy => (mem_filter.mpr ⟨hs (mem_filter.mp hy).1, hf (mem_filter.mp hy).2⟩)

theorem dn_eq_sum (G : SimpleGraph V) (W : Finset V) (v : V) :
    dn G W v = ∑ y ∈ W, if G.Adj v y then 1 else 0 := by
  simp [dn]

theorem dn_pair (G : SimpleGraph V) (X Y : Finset V) :
    ∑ x ∈ X, dn G Y x = ∑ y ∈ Y, dn G X y := by
  simp_rw [dn_eq_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [G.adj_comm]

theorem dn_full [Fintype V] (G : SimpleGraph V) (x : V) :
    dn G univ x = G.degree x := by
  rw [← card_neighborFinset_eq_degree]
  unfold dn
  congr 1
  ext y
  simp

theorem dn_embed (H : SimpleGraph U) (e : U ↪ V) (h : ∀ x y, G.Adj (e x) (e y) ↔ H.Adj x y)
    (S : Finset U) (x : U) : dn G (S.map e) (e x) = dn H S x := by
  simp only [dn_eq_sum, sum_map, h]

theorem dn_sum (G : SimpleGraph V) (W : Finset V) :
    ∑ x ∈ W, dn G W x = 2 * inducedEdgeCount G W := by
  let e : W ↪ V := Function.Embedding.subtype _
  let H := G.induce (W : Set V)
  have he : univ.map e = W := by ext; simp [e]
  unfold inducedEdgeCount
  rw [← sum_degrees_eq_twice_card_edges, ← sum_attach]
  change (∑ x ∈ (univ : Finset W), dn G W (e x)) = ∑ x : W, H.degree x
  refine sum_congr rfl fun x _ => ?_
  have hz := dn_embed (G := G) H e (fun _ _ => Iff.rfl) univ x
  rw [he] at hz
  exact hz.trans (dn_full H x)

theorem count_embed (H : SimpleGraph U) (e : U ↪ V) (h : ∀ x y, G.Adj (e x) (e y) ↔ H.Adj x y)
    (S : Finset U) : inducedEdgeCount G (S.map e) = inducedEdgeCount H S := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  rw [← dn_sum, ← dn_sum, sum_map]
  exact sum_congr rfl fun x _ => dn_embed H e h S x

theorem bad_sum (F : SimpleGraph V) (W : Finset V) (P : V → Prop) :
    bad F W P = ∑ x ∈ W, if P x ∧ dn F W x ≤ 1 then 1 else 0 := by
  simp [bad]

theorem bad_parts (F : SimpleGraph V) (W B : Finset V) :
    bad F W (· ∉ B) + bad F W (· ∈ B) = bad F W (fun _ => True) := by
  simp only [bad_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by by_cases h : x ∈ B <;> simp [h]

theorem ThinTwo.forget {B : Finset V} {t l r : ℚ} (h : ThinTwo G B L t l r) (hl : l ≤ r) :
    Thin G L t r := by
  intro S F hf hL
  have hi := h S F hf hL
  rw [← bad_parts F S B]
  push_cast
  linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℚ) (bad F S (· ∉ B)))]

theorem IsTreeSparse.small {a e : ℚ} (h : IsTreeSparse G a e) (he : 0 ≤ e)
    (W : Finset V) (hw : (W.card : ℚ) ≤ a) :
    (inducedEdgeCount G W : ℚ) ≤ (1+e)*W.card := by
  have hi : (inducedEdgeCount G W : ℚ) ≤ W.card + (Nat.floor (e * W.card) : ℚ) := by
    exact_mod_cast (p642_esp h he W hw).trans
      (Nat.add_le_add (Nat.sub_le _ _) le_rfl)
  linarith [Nat.floor_le (mul_nonneg he (Nat.cast_nonneg W.card))]

theorem IsTreeSparse.short {a e : ℚ} {g : ℕ} (h : IsTreeSparse G a e) (he : 0 ≤ e)
    (hsize : (g : ℚ) ≤ a) (ht : e*g < 1) : Short G g := by
  intro W hw hn
  have hl : (W.card : ℚ) ≤ g := by exact_mod_cast hn
  have hf : Nat.floor (e*W.card) = 0 :=
    Nat.floor_eq_zero.mpr ((mul_le_mul_of_nonneg_left hl he).trans_lt ht)
  have hp := p642_esp h he W (hl.trans hsize)
  rw [hf] at hp
  have := cCnt_pos G hw
  have := card_pos.mpr hw
  omega

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {V : Type} {G : SimpleGraph V} {W P : Finset V} {K : ℕ}

/-- On stopping before k vertices have been collected, the set is a component
in W. All distances are taken in the ambient graph. -/
def Nearby (G : SimpleGraph V) (W : Finset V) (x : V) (K : ℕ) (S : Finset V) : Prop :=
  S ⊆ W ∧ x ∈ S ∧
  (∀ y ∈ S, ∃ w : G.Walk x y, w.length ≤ K) ∧
  (S.card < K → ∀ y ∈ S, ∀ z ∈ W, G.Adj y z → z ∈ S)

theorem exists_nearby (G : SimpleGraph V) {x : V} (hx : x ∈ W) (K : ℕ) :
    ∃ S, Nearby G W x K S := by
  induction K with
  | zero =>
    exact ⟨{x}, singleton_subset_iff.mpr hx, mem_singleton_self _,
      by rintro y hy; rw [mem_singleton] at hy; subst y; exact ⟨.nil, by simp⟩,
      fun h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨S,hS,hs,hr,hc⟩ := ih
    have hn : ∀ y ∈ S, ∃ w : G.Walk x y, w.length ≤ k+1 := by
      intro y hy
      obtain ⟨w,hw⟩ := hr y hy
      exact ⟨w,by omega⟩
    by_cases hd : ∀ y ∈ S, ∀ z ∈ W, G.Adj y z → z ∈ S
    · exact ⟨S,hS,hs,hn,fun _ => hd⟩
    have hsize : k ≤ S.card := le_of_not_gt (fun h => hd (hc h))
    push Not at hd
    obtain ⟨y,hy,z,hz,he,hzs⟩ := hd
    refine ⟨insert z S, insert_subset hz hS, mem_insert_of_mem hs, ?_, ?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · obtain ⟨w,hw⟩ := hr y hy
        exact ⟨w.append (.cons he .nil), by simp; omega⟩
      · exact hn t ht
    · rw [card_insert_of_notMem hzs]
      intro h
      omega

def Separated (G : SimpleGraph V) (P : Finset V) (d : ℕ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ w : G.Walk x y, d < w.length

theorem nearby_disjoint (hs : Separated G P (2*K)) {x y : V} (hx : x ∈ P) (hy : y ∈ P)
    (hxy : x ≠ y) {X Y : Finset V} (ha : Nearby G W x K X) (hb : Nearby G W y K Y) :
    Disjoint X Y := by
  apply Finset.disjoint_left.mpr
  intro z hzx hzy
  obtain ⟨u,hu⟩ := ha.2.2.1 _ hzx
  obtain ⟨v,hv⟩ := hb.2.2.1 _ hzy
  have := hs _ hx _ hy hxy (u.append v.reverse)
  simp at this
  omega

theorem nearby_small (hs : Separated G P (2*K)) (hsz : Short G K) (D : Finset V)
    (hdeg : ∀ v ∈ W, v ∉ D → 2 ≤ dn G W v + if v ∈ P then 1 else 0)
    {x : V} (hx : x ∈ P) {X : Finset V} (ha : Nearby G W x K X) (hn : X.card < K) :
    (X ∩ D).Nonempty := by
  by_contra h
  have he := hsz X ⟨x,ha.2.1⟩ hn.le
  have hk : ∀ y ∈ X, 2 ≤ dn G X y + if y = x then 1 else 0 := by
    intro y hy
    have hf : dn G W y ≤ dn G X y := by
      apply card_le_card
      intro z hz
      exact mem_filter.mpr ⟨ha.2.2.2 hn y hy z (mem_filter.mp hz).1 (mem_filter.mp hz).2,
        (mem_filter.mp hz).2⟩
    specialize hdeg y (ha.1 hy) fun hyD => h ⟨y,mem_inter.mpr ⟨hy,hyD⟩⟩
    by_cases hxy : y = x
    · split_ifs at * <;> omega
    have hnp : y ∉ P := by
      intro hp
      obtain ⟨w,hw⟩ := ha.2.2.1 y hy
      have := hs x hx y hp (Ne.symm hxy) w
      omega
    rw [if_neg hnp] at hdeg
    rw [if_neg hxy]
    omega
  have hh := sum_le_sum hk
  rw [sum_const, smul_eq_mul, sum_add_distrib, dn_sum] at hh
  simp [ha.2.1] at hh
  omega

theorem separated_charge (hs : Separated G P (2*K)) (hsz : Short G K) (D : Finset V)
    (hdeg : ∀ v ∈ W, v ∉ D → 2 ≤ dn G W v + if v ∈ P then 1 else 0) :
    (P ∩ W).card * K ≤ W.card + D.card * K := by
  let T := P ∩ W
  choose! X hX using fun x (_ : x ∈ T) =>
    exists_nearby G (x := x) (W := W) (mem_inter.mp ‹x ∈ T›).2 K
  have hd : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (X x) (X y) := fun x hx y hy ne =>
    nearby_disjoint hs (mem_inter.mp hx).1 (mem_inter.mp hy).1 ne (hX x hx) (hX y hy)
  have h₁ : ∑ x ∈ T, (X x).card ≤ W.card := by
    rw [← card_biUnion (s := T) (t := X) (fun _ hx _ hy ne => hd _ hx _ hy ne)]
    exact card_le_card (biUnion_subset.mpr fun x hx => (hX x hx).1)
  have h₂ : ∑ x ∈ T, (X x ∩ D).card ≤ D.card := by
    rw [← card_biUnion (s := T) (t := fun x => X x ∩ D)
      (fun _ hx _ hy ne => (hd _ hx _ hy ne).mono (inter_subset_left) (inter_subset_left))]
    exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)
  have h₃ : ∀ x ∈ T, K ≤ (X x).card + (X x ∩ D).card * K := by
    intro x hx
    rcases le_or_gt K (X x).card with he | he
    · exact he.trans (Nat.le_add_right _ _)
    have hp := card_pos.mpr (nearby_small hs hsz D hdeg (mem_inter.mp hx).1 (hX x hx) he)
    exact (Nat.le_mul_of_pos_left _ hp).trans (Nat.le_add_left _ _)
  have hk := sum_le_sum h₃
  rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_mul] at hk
  exact hk.trans (Nat.add_le_add h₁ (Nat.mul_le_mul_right _ h₂))

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {V U : Type} {F H : SimpleGraph (V ⊕ U)} {X : Finset V} {Y : Finset U}
  {P B : Finset V} {D : Finset U} {L : ℕ}

def xdeg (H : SimpleGraph (V ⊕ U)) (Y : Finset U) (x : V) : ℕ :=
  dn H (Y.map .inr) (.inl x)

def ydeg (H : SimpleGraph (V ⊕ U)) (X : Finset V) (y : U) : ℕ :=
  dn H (X.map .inl) (.inr y)

def links (H : SimpleGraph (V ⊕ U)) (X : Finset V) (Y : Finset U) : ℕ :=
  ∑ x ∈ X, xdeg H Y x

theorem links_rev (H : SimpleGraph (V ⊕ U)) (X : Finset V) (Y : Finset U) :
    links H X Y = ∑ y ∈ Y, ydeg H X y := by
  have hi := dn_pair H (X.map .inl) (Y.map .inr)
  rw [sum_map, sum_map] at hi
  exact hi

theorem dn_l (H : SimpleGraph (V ⊕ U)) (X : Finset V) (Y : Finset U) (x : V) :
    dn H (X.disjSum Y) (.inl x) = dn (H.comap Sum.inl) X x + xdeg H Y x := by
  simp only [xdeg,dn_eq_sum,sum_disjSum,sum_map]
  rfl

theorem dn_r (H : SimpleGraph (V ⊕ U)) (X : Finset V) (Y : Finset U) (y : U) :
    dn H (X.disjSum Y) (.inr y) = dn (H.comap Sum.inr) Y y + ydeg H X y := by
  simp only [ydeg,dn_eq_sum,sum_disjSum,sum_map]
  rw [add_comm]
  rfl

theorem count_split (H : SimpleGraph (V ⊕ U)) (X : Finset V) (Y : Finset U) :
    inducedEdgeCount H (X.disjSum Y) =
      inducedEdgeCount (H.comap Sum.inl) X + inducedEdgeCount (H.comap Sum.inr) Y +
        links H X Y := by
  have h := dn_sum H (X.disjSum Y)
  rw [sum_disjSum] at h
  simp only [dn_l,dn_r,sum_add_distrib,dn_sum,← links_rev] at h
  unfold links at *
  omega

theorem Bounded.left (h : Bounded F (X.disjSum Y) L) : Bounded (F.comap Sum.inl) X L := by
  intro x hx
  have hi := h (.inl x) (inl_mem_disjSum.mpr hx)
  rw [dn_l] at hi
  omega

theorem Bounded.right (h : Bounded F (X.disjSum Y) L) : Bounded (F.comap Sum.inr) Y L := by
  intro y hy
  have hi := h (.inr y) (inr_mem_disjSum.mpr hy)
  rw [dn_r] at hi
  omega

def tally (X : Finset V) (d : V → ℕ) (p : V → Prop) : ℕ :=
  ∑ x ∈ X, if p x ∧ d x ≤ 1 then 1 else 0

theorem tally_split (X : Finset V) (d : V → ℕ) (B : Finset V) :
    tally X d (· ∉ B) + tally X d (· ∈ B) = tally X d (fun _ => True) := by
  unfold tally
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by by_cases h : x ∈ B <;> simp [h]

theorem tally_card (X : Finset V) (d : V → ℕ) :
    tally X d (fun _ => True) = #(X.filter fun x => d x ≤ 1) := by simp [tally]

theorem bad_split (F : SimpleGraph (V ⊕ U)) (X : Finset V) (Y : Finset U)
    (p : V ⊕ U → Prop) :
    bad F (X.disjSum Y) p =
      tally X (fun x => dn F (X.disjSum Y) (.inl x)) (fun x => p (.inl x)) +
      tally Y (fun y => dn F (X.disjSum Y) (.inr y)) (fun y => p (.inr y)) := by
  rw [bad_sum,sum_disjSum]
  rfl

theorem tally_local {G : SimpleGraph V} {d a : V → ℕ}
    (hd : ∀ x, d x ≤ dn G X x + a x) (p : V → Prop) :
    bad G X p ≤ tally X d p + ∑ x ∈ X, a x := by
  rw [bad_sum,tally,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have := hd x
  split_ifs with h h'
  · omega
  · have hn : ¬d x ≤ 1 := fun he => h' ⟨h.1,he⟩
    have := h.2
    omega
  · omega
  · omega

theorem tally_fixed {G : SimpleGraph V} {d : V → ℕ} {p : V → Prop}
    (hd : ∀ x, p x → d x ≤ dn G X x) :
    bad G X p ≤ tally X d p := by
  rw [bad_sum,tally]
  refine sum_le_sum fun x _ => ?_
  split_ifs with h h'
  · exact le_rfl
  · exact (h' ⟨h.1,(hd x h.1).trans h.2⟩).elim
  · omega
  · omega

theorem xdeg_le (A : SimpleGraph V) (C : SimpleGraph U) (π : P ≃ D)
    (Y : Finset U) (x : V) :
    xdeg (attachGraph A C P π) Y x ≤ if x ∈ P then 1 else 0 := by
  unfold xdeg dn
  by_cases hx : x ∈ P
  · rw [if_pos hx]
    apply card_le_one.mpr
    rintro a ha b hb
    obtain ⟨a,_,rfl⟩ := mem_map.mp (mem_filter.mp ha).1
    obtain ⟨b,_,rfl⟩ := mem_map.mp (mem_filter.mp hb).1
    obtain ⟨_,he⟩ := (mem_filter.mp ha).2
    obtain ⟨_,hf⟩ := (mem_filter.mp hb).2
    rw [← he,← hf]
  · rw [if_neg hx, Nat.le_zero,card_eq_zero,eq_empty_iff_forall_notMem]
    intro a ha
    obtain ⟨a,_,rfl⟩ := mem_map.mp (mem_filter.mp ha).1
    obtain ⟨hx',_⟩ := (mem_filter.mp ha).2
    exact hx hx'

theorem ydeg_le (A : SimpleGraph V) (C : SimpleGraph U) (π : P ≃ D)
    (X : Finset V) (y : U) :
    ydeg (attachGraph A C P π) X y ≤ if y ∈ D then 1 else 0 := by
  unfold ydeg dn
  by_cases hy : y ∈ D
  · rw [if_pos hy]
    apply card_le_one.mpr
    rintro a ha b hb
    obtain ⟨a,_,rfl⟩ := mem_map.mp (mem_filter.mp ha).1
    obtain ⟨b,_,rfl⟩ := mem_map.mp (mem_filter.mp hb).1
    obtain ⟨hx,he⟩ := (mem_filter.mp ha).2
    obtain ⟨hx',hf⟩ := (mem_filter.mp hb).2
    exact congrArg Function.Embedding.inl (congrArg Subtype.val
      (π.injective (show π ⟨a,hx⟩ = π ⟨b,hx'⟩ from Subtype.ext (he.trans hf.symm))))
  · rw [if_neg hy,Nat.le_zero,card_eq_zero,eq_empty_iff_forall_notMem]
    intro a ha
    obtain ⟨a,_,rfl⟩ := mem_map.mp (mem_filter.mp ha).1
    obtain ⟨hx,he⟩ := (mem_filter.mp ha).2
    exact hy (he ▸ (π ⟨a,hx⟩).2)

theorem ydeg_full [Fintype V] (A : SimpleGraph V) (C : SimpleGraph U) (π : P ≃ D)
    {y : U} (hy : y ∈ D) :
    ydeg (attachGraph A C P π) univ y = 1 := by
  refine le_antisymm ((ydeg_le A C π univ y).trans (by simp [hy])) (card_pos.mpr ?_)
  let z := π.symm ⟨y,hy⟩
  exact ⟨.inl z.1,mem_filter.mpr ⟨mem_map.mpr ⟨_,mem_univ z.1,rfl⟩,
    z.2,congrArg Subtype.val (π.apply_symm_apply ⟨y,hy⟩)⟩⟩

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {V : Type} {G F : SimpleGraph V} {B : Finset V} {W : Finset V} {r L : ℕ}

theorem Parts.mono (h : Parts G B) (hf : F ≤ G) : Parts F B :=
  fun _ _ e => h (hf e)

theorem Parts.right (h : Parts G B) (W : Finset V) {x : V} (hx : x ∈ B) :
    dn G W x = dn G (W \ B) x := by
  unfold dn
  congr 1
  ext y
  exact ⟨fun hm =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hm).1, (h (mem_filter.mp hm).2).mp hx⟩,
      (mem_filter.mp hm).2⟩,
    fun hm => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hm).1).1, (mem_filter.mp hm).2⟩⟩

theorem Parts.left (h : Parts G B) (W : Finset V) {x : V} (hx : x ∉ B) :
    dn G W x = dn G (W ∩ B) x := by
  unfold dn
  congr 1
  ext y
  exact ⟨fun hm =>
    mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp hm).1, (h (mem_filter.mp hm).2.symm).mpr hx⟩,
      (mem_filter.mp hm).2⟩,
    fun hm => mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hm).1).1, (mem_filter.mp hm).2⟩⟩

theorem Parts.pair (h : Parts G B) (W : Finset V) :
    ∑ y ∈ W ∩ B, dn G W y = ∑ x ∈ W \ B, dn G W x := by
  calc
    _ = ∑ y ∈ W ∩ B, dn G (W \ B) y := sum_congr rfl fun _ hy =>
      h.right W (mem_inter.mp hy).2
    _ = _ := (dn_pair _ _ _).trans (sum_congr rfl fun _ hx =>
      (h.left W (mem_sdiff.mp hx).2).symm)

theorem Parts.count (h : Parts G B) (W : Finset V) :
    inducedEdgeCount G W = ∑ y ∈ W ∩ B, dn G W y := by
  have hi := dn_sum G W
  rw [← sum_filter_add_sum_filter_not _ (fun x => x ∈ B),filter_mem_eq_inter,
    filter_notMem_eq_sdiff,← h.pair] at hi
  omega

theorem Parts.upper [Fintype V] (h : Parts G B) (W : Finset V)
    (hd : ∀ y ∈ B, dn G univ y ≤ r) : inducedEdgeCount G W ≤ r * #(W ∩ B) := by
  rw [h.count, mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun y hy => (dn_mono (subset_univ _) le_rfl y).trans (hd y (mem_inter.mp hy).2)

theorem Parts.capacity [Fintype V] (h : Parts F B) (hL : Bounded F W L)
    (d : V → ℕ) (hd : ∀ y, d y ≤ dn F W y + 1) :
    #(W ∩ B) ≤ #(W.filter fun y => y ∈ B ∧ d y ≤ 1) + L * #(univ \ B) := by
  have hc : ∑ y ∈ W ∩ B, dn F W y ≤ L * #(univ \ B) := by
    rw [h.pair]
    calc
      _ ≤ ∑ _x ∈ W \ B, L := sum_le_sum fun x hx => hL x (mem_sdiff.mp hx).1
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul,mul_comm]
        exact Nat.mul_le_mul_left L (card_le_card (sdiff_subset_sdiff (subset_univ W) Subset.rfl))
  have hs : ∀ y ∈ W ∩ B, 1 ≤ (if d y ≤ 1 then 1 else 0) + dn F W y := by
    intro y _
    have := hd y
    split <;> omega
  have hsum := sum_le_sum hs
  simp only [sum_const, smul_eq_mul, mul_one, sum_add_distrib, ← sum_filter] at hsum
  have he : (W ∩ B).filter (fun y => d y ≤ 1) = W.filter (fun y => y ∈ B ∧ d y ≤ 1) := by
    ext y
    simp [and_assoc]
  rw [he] at hsum
  exact hsum.trans (Nat.add_le_add_left hc _)

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {c σ τ : ℚ} {K u r L : ℕ}

def low (c : ℚ) : ℚ := 2*c+2
def high (c : ℚ) (r : ℕ) : ℚ := low c+r+1

theorem low_pos (hc : 0 ≤ c) : 0 < low c := by unfold low; positivity
theorem low_le_high (c : ℚ) (r : ℕ) : low c ≤ high c r := by unfold high; linarith

theorem small_cost (hc : 0 ≤ c) (ht : 0 < τ) (hs : 0 ≤ σ)
    (hk : (c+1) ≤ τ/4*K) (hk0 : 1 ≤ K)
    (x y f g m a b d e : ℕ)
    (hf : (f : ℚ) ≤ (1+τ/4)*x)
    (hg : (g : ℚ) ≤ (1+τ/4)*y + c * (d+e+m : ℕ))
    (hm : m*K ≤ x + (a+b)*K) :
    ((f+g+m : ℕ) : ℚ) ≤ (1+(τ+σ)/2)*((x+y : ℕ) : ℚ) +
      low c * ((a+d : ℕ) : ℚ) + high c r * ((b+e : ℕ) : ℚ) := by
  have hk' : 0 < (K : ℚ) := by exact_mod_cast hk0
  have hm' : (m : ℚ)*K ≤ x + ((a : ℚ)+b)*K := by exact_mod_cast hm
  have hpay : (c+1)*m ≤ τ/4*x + (c+1)*((a : ℚ)+b) := by
    apply le_of_mul_le_mul_right _ hk'
    linarith only [mul_le_mul_of_nonneg_left hm' (show 0 ≤ c+1 by linarith),
      mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℚ) x)]
  have hhigh : c+1 ≤ high c r := by unfold high low; linarith
  have hlow : c+1 ≤ low c := by unfold low; linarith
  push_cast at *
  linarith only [hf,hg,hpay,
    mul_le_mul_of_nonneg_right hlow (show (0 : ℚ) ≤ a + (d : ℚ) by positivity),
    mul_le_mul_of_nonneg_right hhigh (show (0 : ℚ) ≤ b + (e : ℚ) by positivity),
    show 0 ≤ σ*((x : ℚ)+y) by positivity, show 0 ≤ τ*(y : ℚ) by positivity,
    Nat.cast_nonneg (α := ℚ) d, Nat.cast_nonneg (α := ℚ) e]

theorem large_cost (hc : 0 ≤ c)
    (x y f g m a b d e t : ℕ)
    (hf : (f : ℚ) ≤ (1+σ)*x + low c*((a+m : ℕ) : ℚ) + high c r*b)
    (hg : g ≤ r*t) (hm : m ≤ t) (hy : t ≤ y)
    (ht : t ≤ e+L*u) (hu : (low c+r)*((L*u : ℕ) : ℚ) ≤ (τ-σ)/2*((x+y : ℕ) : ℚ))
    (hs0 : 0 ≤ σ) :
    ((f+g+m : ℕ) : ℚ) ≤ (1+(τ+σ)/2)*((x+y : ℕ) : ℚ) +
      low c * ((a+d : ℕ) : ℚ) + high c r * ((b+e : ℕ) : ℚ) := by
  have h0 := low_pos hc
  have hm' : (m : ℚ) ≤ t := by exact_mod_cast hm
  have hy' : (t : ℚ) ≤ y := by exact_mod_cast hy
  have ht' : (t : ℚ) ≤ e + (L : ℚ)*u := by exact_mod_cast ht
  have hg' : (g : ℚ) ≤ (r : ℚ)*t := by exact_mod_cast hg
  have ht0 := mul_le_mul_of_nonneg_left ht' (show 0 ≤ low c+r by positivity)
  unfold high at *
  push_cast at *
  linarith only [hf,hg',hm',hy',hu,ht0,mul_le_mul_of_nonneg_left hm' h0.le,
    show 0 ≤ low c*(d : ℚ) by positivity, show 0 ≤ σ*(y : ℚ) by positivity,
    Nat.cast_nonneg (α := ℚ) e]

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {V U : Type} {X : Finset V} {Y : Finset U} {G : SimpleGraph V} {H : SimpleGraph U}
  {B P : Finset V} {D : Finset U} {F : SimpleGraph (V ⊕ U)} {K r L : ℕ}
  {c σ τ a η : ℚ} {π : P ≃ D}

theorem left_le (hf : F ≤ attachGraph G H P π) :
    F.comap Sum.inl ≤ G := fun _ _ h => hf h

theorem right_le (hf : F ≤ attachGraph G H P π) :
    F.comap Sum.inr ≤ H := fun _ _ h => hf h

theorem bound_left (hf : F ≤ attachGraph G H P π) (X : Finset V) (Y : Finset U) (x : V) :
    dn F (X.disjSum Y) (.inl x) ≤
      dn (F.comap Sum.inl) X x + if x ∈ P then 1 else 0 := by
  rw [dn_l]
  exact Nat.add_le_add_left ((dn_mono Subset.rfl hf _).trans (xdeg_le G H π Y x)) _

theorem bound_right (hf : F ≤ attachGraph G H P π) (X : Finset V) (Y : Finset U) (y : U) :
    dn F (X.disjSum Y) (.inr y) ≤ dn (F.comap Sum.inr) Y y + 1 := by
  rw [dn_r]
  refine Nat.add_le_add_left ((dn_mono Subset.rfl hf _).trans ((ydeg_le G H π X y).trans ?_)) _
  split <;> omega

theorem links_left (G : SimpleGraph V) (H : SimpleGraph U) (π : P ≃ D)
    (X : Finset V) (Y : Finset U) : links (attachGraph G H P π) X Y ≤ #(P ∩ X) := by
  have hi := sum_le_sum (s := X) fun x _ => xdeg_le G H π Y x
  simpa [links,filter_mem_eq_inter,Finset.inter_comm] using hi

theorem links_right (G : SimpleGraph V) (H : SimpleGraph U) (π : P ≃ D)
    (X : Finset V) (Y : Finset U) : links (attachGraph G H P π) X Y ≤ #(Y ∩ D) := by
  rw [links_rev]
  have hi := sum_le_sum (s := Y) fun y _ => ydeg_le G H π X y
  simpa [filter_mem_eq_inter] using hi

theorem small_links (hf : F ≤ attachGraph G H P π)
    (hsep : Separated G P (2*K)) (hsz : Short G K)
    (X : Finset V) (Y : Finset U) (B : Finset V) :
    let d := fun x => dn F (X.disjSum Y) (.inl x)
    links (attachGraph G H P π) X Y * K ≤
      X.card + (tally X d (· ∉ B) + tally X d (· ∈ B)) * K := by
  intro d
  rw [tally_split,tally_card]
  apply (Nat.mul_le_mul_right _ (links_left G H π X Y)).trans
  apply separated_charge hsep hsz
  intro v hv he
  have hp : ¬d v ≤ 1 := fun h => he (mem_filter.mpr ⟨hv,h⟩)
  exact Nat.le_trans (Nat.lt_of_not_ge hp) ((bound_left hf X Y v).trans
    (Nat.add_le_add_right (dn_mono Subset.rfl (left_le hf) _) _))

theorem thin_local_right
    (hf : F ≤ attachGraph G H P π) (hl : Bounded F (X.disjSum Y) L)
    (hthin : Thin H L (τ/4) c) (hc : 0 ≤ c) :
    let d := fun y => dn F (X.disjSum Y) (.inr y)
    (inducedEdgeCount H Y : ℚ) ≤ (1+τ/4)*Y.card +
      c * ((tally Y d (· ∉ D) + tally Y d (· ∈ D) + links (attachGraph G H P π) X Y : ℕ) : ℚ) := by
  intro d
  apply (hthin Y _ (right_le hf) hl.right).trans
  refine add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) hc) _
  rw [tally_split, links_rev]
  apply tally_local
  intro y
  dsimp [d]
  rw [dn_r]
  exact Nat.add_le_add_left (dn_mono Subset.rfl hf _) _

theorem thin_local_left
    (hf : F ≤ attachGraph G H P π) (hl : Bounded F (X.disjSum Y) L)
    (hthin : ThinTwo G B L σ (low c) (high c r)) (hc : 0 ≤ c) (hp : Disjoint P B) :
    let d := fun x => dn F (X.disjSum Y) (.inl x)
    (inducedEdgeCount G X : ℚ) ≤ (1+σ)*X.card +
      low c * ((tally X d (· ∉ B) + links (attachGraph G H P π) X Y : ℕ) : ℚ) +
      high c r * tally X d (· ∈ B) := by
  intro d
  apply (hthin X _ (left_le hf) hl.left).trans
  refine add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_)
    (low_pos hc).le) _) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_)
    ((low_pos hc).le.trans (low_le_high _ _)))
  · apply tally_local
    intro x
    dsimp [d]
    rw [dn_l]
    exact Nat.add_le_add_left (dn_mono Subset.rfl hf _) _
  · apply tally_fixed
    intro x hx
    have hi := bound_left hf X Y x
    rw [if_neg (Finset.disjoint_left.mp hp.symm hx),add_zero] at hi
    exact hi

theorem attach_parts (hG : Parts G B) (hH : Parts H D) (hp : Disjoint P B) (π : P ≃ D) :
    Parts (attachGraph G H P π) (B.disjSum D) := by
  rintro (x|x) (y|y) h
  · simp only [inl_mem_disjSum]
    exact hG h
  · obtain ⟨hx,he⟩ := h
    have hy : y ∈ D := he ▸ (π ⟨x,hx⟩).2
    simp [Finset.disjoint_left.mp hp hx,hy]
  · obtain ⟨hy,he⟩ := h
    have hx : x ∈ D := he ▸ (π ⟨y,hy⟩).2
    simp [Finset.disjoint_left.mp hp hy,hx]
  · simp only [inr_mem_disjSum]
    exact hH h

/-- Joining a sparse prefix to a much smaller left side. Only the number
of *left* vertices of the added graph enters the size condition. -/
theorem thin_join [Fintype U] (hH : Parts H D) (hD : ∀ y ∈ D, dn H univ y ≤ r)
    (hp : Disjoint P B) (hsep : Separated G P (2*K))
    (he : η ≤ τ/4) (hsp : IsTreeSparse G a η) (hshort : Short G K)
    (hg : ThinTwo G B L σ (low c) (high c r)) (hh : Thin H L (τ/4) c)
    (hc : 0 ≤ c) (ht : 0 < τ) (hs : 0 ≤ σ) (hst : σ ≤ τ)
    (hk : (c+1) ≤ τ/4*K) (hk0 : 1 ≤ K)
    (hu : (low c+r)*((L * #(univ \ D) : ℕ) : ℚ) ≤ (τ-σ)/2*a)
    (π : P ≃ D) :
    ThinTwo (attachGraph G H P π) (B.disjSum D) L ((τ+σ)/2) (low c) (high c r) := by
  intro W
  obtain ⟨X,Y,rfl⟩ : ∃ (X : Finset V) (Y : Finset U), W = X.disjSum Y := ⟨_,_,toLeft_disjSum_toRight.symm⟩
  intro F hf hl
  let A := attachGraph G H P π
  let d := fun x => dn F (X.disjSum Y) (.inl x)
  let e := fun y => dn F (X.disjSum Y) (.inr y)
  have hlc : A.comap Sum.inl = G := by ext; rfl
  have hrc : A.comap Sum.inr = H := by ext; rfl
  change (inducedEdgeCount A _ : ℚ) ≤ _
  rw [count_split,hlc,hrc,card_disjSum,bad_split,bad_split]
  simp only [inl_mem_disjSum,inr_mem_disjSum]
  by_cases hw : (X.card : ℚ) ≤ a
  · exact small_cost hc ht hs hk hk0 X.card Y.card _ _ _
      (tally X d (· ∉ B)) (tally X d (· ∈ B)) (tally Y e (· ∉ D)) (tally Y e (· ∈ D))
      (IsTreeSparse.small (isTreeSparse_mono hsp le_rfl he) (by positivity) X hw)
      (thin_local_right hf hl hh hc) (small_links hf hsep hshort X Y B)
  · have hsize : a ≤ ((X.card + Y.card : ℕ) : ℚ) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℚ) Y.card]
    refine large_cost hc X.card Y.card _ _ _
      (tally X d (· ∉ B)) (tally X d (· ∈ B)) (tally Y e (· ∉ D)) (tally Y e (· ∈ D))
      #(Y ∩ D) (thin_local_left hf hl hg hc hp) (hH.upper Y hD) (links_right G H π X Y)
      (card_le_card inter_subset_left) ?_ (hu.trans
        (mul_le_mul_of_nonneg_left hsize (by linarith))) hs
    have hb := (hH.mono (right_le hf)).capacity hl.right e (bound_right hf X Y)
    have hr : tally Y e (· ∈ D) = #(Y.filter fun y => y ∈ D ∧ e y ≤ 1) := by
      have hy : ∀ p : U → Prop, tally Y e p = #(Y.filter fun y => p y ∧ e y ≤ 1) :=
        fun p => by simp [tally]
      rw [hy]
      congr 1
      ext y
      simp
    rw [hr]
    exact hb

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {V U : Type} {G : SimpleGraph V} {B : Finset V} {L r : ℕ} {σ l t : ℚ}

theorem ThinTwo.restrict (h : ThinTwo G B L σ l t) (f : U ↪ V)
    (D : Finset U) (hd : ∀ u, f u ∈ B ↔ u ∈ D) :
    ThinTwo (G.comap f) D L σ l t := by
  intro W F hf hl
  have hn := dn_embed (G := F.map f) F f (fun _ _ => map_adj_apply) W
  have hg := h (W.map f) (F.map f) ((map_le_iff_le_comap f F G).mpr hf) (by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
    rw [hn]
    exact hl u hu)
  rw [count_embed (G.comap f) f (fun _ _ => Iff.rfl), card_map] at hg
  have he : ∀ (p : V → Prop) (q : U → Prop), (∀ x, p (f x) ↔ q x) →
      bad (F.map f) (W.map f) p = bad F W q := by
    intro p q hq
    unfold bad
    rw [← card_map f (s := W.filter _)]
    congr 1
    ext y
    simp only [mem_map,mem_filter]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hpx,hv⟩
      rw [hn] at hv
      exact ⟨x,⟨hx,(hq x).mp hpx,hv⟩,rfl⟩
    · rintro ⟨x,⟨hx,hqx,hv⟩,rfl⟩
      rw [hn]
      exact ⟨⟨x,hx,rfl⟩,(hq x).mpr hqx,hv⟩
  rw [he _ (· ∉ D) (fun x => not_congr (hd x)),he _ (· ∈ D) hd] at hg
  exact hg

def MaxDeg [Fintype V] (G : SimpleGraph V) (Δ : ℕ) : Prop :=
  ∀ v, dn G univ v ≤ Δ

theorem MaxDeg.deg [Fintype V] [DecidableEq V] {Δ : ℕ} (h : MaxDeg G Δ) :
    ∀ v, G.degree v ≤ Δ := fun v => (dn_full G v).symm.le.trans (h v)

theorem MaxDeg.restrict [Fintype V] [Fintype U] {Δ : ℕ} (h : MaxDeg G Δ) (f : U ↪ V) :
    MaxDeg (G.comap f) Δ := by
  intro v
  rw [← dn_embed (G := G) (G.comap f) f (fun _ _ => Iff.rfl)]
  exact (dn_mono (subset_univ _) le_rfl _).trans (h _)

/-- A finite bipartite graph with distinguished regular side B. -/
structure Board (r : ℕ) where
  V : Type
  [fin : Fintype V]
  G : SimpleGraph V
  B : Finset V
  parts : Parts G B
  reg : ∀ y ∈ B, dn G univ y = r

instance boardFintype {r : ℕ} (S : Board r) : Fintype S.V := S.fin

namespace Board

variable (S : Board r)

def left : ℕ := #(univ \ S.B)
def right : ℕ := S.B.card

theorem total : S.left + S.right = Fintype.card S.V := by
  unfold left right
  rw [card_sdiff_of_subset (subset_univ S.B),card_univ,Nat.sub_add_cancel (card_le_univ S.B)]

def restrictB (p : S.V → Prop) : Finset {v // p v} :=
  univ.filter fun v => v.val ∈ S.B

theorem mem_restrictB (p : S.V → Prop) (u : {v // p v}) :
    u ∈ S.restrictB p ↔ u.val ∈ S.B := by simp [restrictB]

theorem keep_left (p : S.V → Prop) (hp : ∀ v, v ∉ S.B → p v) :
    ((univ \ S.restrictB p).map (Function.Embedding.subtype p)) = univ \ S.B := by
  ext x
  have he : (∃ _ : p x, x ∉ S.B) ↔ x ∉ S.B := ⟨fun ⟨_,hx⟩ => hx, fun hx => ⟨hp x hx,hx⟩⟩
  simpa [restrictB] using he

theorem keep_right (p : S.V → Prop) :
    (S.restrictB p).map (Function.Embedding.subtype p) = S.B.filter p := by
  ext x
  simp [restrictB,and_comm]

def trim (p : S.V → Prop) (hp : ∀ v, v ∉ S.B → p v) : Board r where
  V := {v // p v}
  G := S.G.induce {v | p v}
  B := S.restrictB p
  parts := by
    intro x y h
    simp only [mem_restrictB]
    exact S.parts h
  reg := by
    intro y hy
    have part : Parts (S.G.induce {v | p v}) (S.restrictB p) :=
      fun x y h => by simp only [mem_restrictB]; exact S.parts h
    have hy' := (S.mem_restrictB p y).mp hy
    rw [part.right _ hy,← dn_embed (G := S.G) _ (Function.Embedding.subtype p)
      (fun _ _ => Iff.rfl)]
    apply Eq.trans _ ((S.parts.right univ hy').symm.trans (S.reg _ hy'))
    congr 1
    ext x
    by_cases hx : x ∈ S.B
    · simp [restrictB,hx]
    · simp [restrictB,hx,hp x hx]

theorem left_trim (p : S.V → Prop) (hp : ∀ v, v ∉ S.B → p v) :
    (S.trim p hp).left = S.left := by
  unfold left
  let f : (S.trim p hp).V ↪ S.V := Function.Embedding.subtype p
  rw [← card_map f]
  congr 1
  ext x
  simp only [mem_map,mem_sdiff,mem_univ,true_and]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact fun h => hy ((S.mem_restrictB p y).mpr h)
  · intro hx
    exact ⟨⟨x,hp x hx⟩, fun h => hx ((S.mem_restrictB p _).mp h), rfl⟩

theorem right_trim (p : S.V → Prop) (hp : ∀ v, v ∉ S.B → p v) :
    (S.trim p hp).right = (S.B.filter p).card := by
  exact (card_map (Function.Embedding.subtype p) (s := S.restrictB p)).symm.trans
    (congrArg card (S.keep_right p))

theorem trim_thin {p : S.V → Prop} {hp : ∀ v, v ∉ S.B → p v} (h : ThinTwo S.G S.B L σ l t) :
    ThinTwo (S.trim p hp).G (S.trim p hp).B L σ l t :=
  h.restrict (Function.Embedding.subtype p) (S.restrictB p) fun x => (S.mem_restrictB p x).symm

end Board

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {r m : ℕ}

namespace Board

variable (S : Board (r+1)) (H : Board r) {P : Finset S.V} (hp : Disjoint P S.B)
  (π : P ≃ H.B)

theorem sum_univ (V U : Type) [Fintype V] [Fintype U] :
    (univ : Finset (V ⊕ U)) = univ.disjSum univ := by ext (x|y) <;> simp

def joined (hp : Disjoint P S.B) (π : P ≃ H.B) : Board (r+1) where
  V := S.V ⊕ H.V
  G := attachGraph S.G H.G P π
  B := S.B.disjSum H.B
  parts := attach_parts S.parts H.parts hp π
  reg := by
    rintro (x|y) hv
    · rw [sum_univ, dn_l]
      have hx := inl_mem_disjSum.mp hv
      have he := xdeg_le S.G H.G π univ x
      rw [if_neg (Finset.disjoint_left.mp hp.symm hx), Nat.le_zero] at he
      rw [he,add_zero]
      exact S.reg _ hx
    · have hy := inr_mem_disjSum.mp hv
      rw [sum_univ, dn_r,ydeg_full _ _ _ hy]
      exact congrArg (·+1) (H.reg _ hy)

theorem right_joined (hp : Disjoint P S.B) (π : P ≃ H.B) :
    (S.joined H hp π).right = S.right + H.right := card_disjSum _ _

theorem left_joined (hp : Disjoint P S.B) (π : P ≃ H.B) :
    (S.joined H hp π).left = S.left + H.left := by
  have hj := (S.joined H hp π).total
  change _ = Fintype.card (S.V ⊕ H.V) at hj
  rw [Fintype.card_sum,right_joined,← S.total,← H.total] at hj
  omega

theorem max_joined {Δ Δ' : ℕ} (h : MaxDeg S.G Δ) (h' : MaxDeg H.G Δ')
    (hp : Disjoint P S.B) (π : P ≃ H.B) :
    MaxDeg (S.joined H hp π).G (max Δ Δ' + 1) := by
  change MaxDeg (attachGraph S.G H.G P π) _
  rintro (x|y)
  · rw [sum_univ,dn_l]
    exact Nat.add_le_add ((h x).trans (le_max_left _ _))
      ((xdeg_le _ _ _ _ _).trans (by split <;> omega))
  · rw [sum_univ,dn_r]
    exact Nat.add_le_add ((h' y).trans (le_max_right _ _))
      ((ydeg_le _ _ _ _ _).trans (by split <;> omega))

def keep (T : Finset H.V) (v : S.V ⊕ H.V) : Prop := ∀ y, v = Sum.inr y → y ∉ T

theorem keep_inl (T : Finset H.V) (x : S.V) : keep S H T (.inl x) := fun _ h => nomatch h

theorem keep_left_all (hp : Disjoint P S.B) (π : P ≃ H.B) {T : Finset H.V} (ht : T ⊆ H.B) :
    ∀ v, v ∉ (S.joined H hp π).B → keep S H T v := by
  rintro v hv y rfl hy
  exact hv (inr_mem_disjSum.mpr (ht hy))

theorem joined_filter (hp : Disjoint P S.B) (π : P ≃ H.B) (T : Finset H.V) :
    (S.joined H hp π).B.filter (keep S H T) = S.B.disjSum (H.B \ T) := by
  change (S.B.disjSum H.B).filter _ = _
  ext (x|y) <;> simp [keep]

end Board

structure Stage (r m : ℕ) extends Board r where
  z : Fin m ↪ V
  base : ∀ i, z i ∉ B

namespace Stage

variable (S : Stage (r+1) m) (H : Board r)

theorem sites (P : Finset (Fin m)) : Disjoint (P.map S.z) S.B := by
  apply Finset.disjoint_left.mpr
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  exact S.base i

def grow (P : Finset (Fin m)) (π : P.map S.z ≃ H.B) {T : Finset H.V} (ht : T ⊆ H.B) :
    Stage (r+1) m where
  toBoard := (S.toBoard.joined H (S.sites P) π).trim _ (S.toBoard.keep_left_all H (S.sites P) π ht)
  z := ⟨fun i => ⟨Sum.inl (S.z i),S.toBoard.keep_inl H T _⟩, fun _ _ h =>
    S.z.injective (Sum.inl.inj (congrArg Subtype.val h))⟩
  base := by
    intro i h
    exact S.base i (inl_mem_disjSum.mp (((S.toBoard.joined H (S.sites P) π).mem_restrictB _ _).mp h))

theorem left_grow (P : Finset (Fin m)) (π : P.map S.z ≃ H.B) {T : Finset H.V} (ht : T ⊆ H.B) :
    (S.grow H P π ht).left = S.left + H.left :=
  (Board.left_trim _ _ (S.toBoard.keep_left_all H (S.sites P) π ht)).trans (Board.left_joined _ _ _ _)

theorem right_grow (P : Finset (Fin m)) (π : P.map S.z ≃ H.B) {T : Finset H.V} (ht : T ⊆ H.B) :
    (S.grow H P π ht).right + T.card = S.right + H.right := by
  have eq : (S.grow H P π ht).right = S.B.card + (H.B \ T).card :=
    ((S.toBoard.joined H (S.sites P) π).right_trim _ (S.toBoard.keep_left_all H (S.sites P) π ht)).trans
      ((congrArg card (S.toBoard.joined_filter H (S.sites P) π T)).trans (card_disjSum _ _))
  rw [eq,card_sdiff_of_subset ht]
  unfold Board.right
  have := card_le_card ht
  omega

end Stage

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {V U : Type} {G : SimpleGraph V} {H : SimpleGraph U} {P : Finset V} {D : Finset U}

theorem walk_prefix (G : SimpleGraph V) (H : SimpleGraph U) {P : Finset V} (π : P ≃ D)
    {a b : V ⊕ U} (w : (attachGraph G H P π).Walk a b) (x y : V)
    (hx : a = Sum.inl x) (hy : b = Sum.inl y) :
    (∃ v : G.Walk x y, v.length ≤ w.length) ∨
      ∃ z ∈ P, ∃ v : G.Walk x z, v.length < w.length := by
  induction w generalizing x y with
  | nil =>
    have h : x = y := Sum.inl.inj (hx.symm.trans hy)
    subst y
    exact .inl ⟨.nil, le_rfl⟩
  | @cons a b t h w ih =>
    subst a
    cases b with
    | inl u =>
      have hh : G.Adj x u := h
      rcases ih u y rfl hy with ⟨v,hv⟩ | ⟨z,hz,v,hv⟩
      · exact .inl ⟨v.cons hh,by simp; omega⟩
      · exact .inr ⟨z,hz,v.cons hh,by simp; omega⟩
    | inr u =>
      obtain ⟨hp,_⟩ := h
      exact .inr ⟨x,hp,.nil, Nat.succ_pos _⟩

variable {r m : ℕ} {S T A : Stage r m} {P₀ P₁ Q : Finset (Fin m)} {j k : ℕ}

def Keeps (S T : Stage r m) (P : Finset (Fin m)) : Prop :=
  ∀ x y, ∀ w : T.G.Walk (T.z x) (T.z y),
    (∃ v : S.G.Walk (S.z x) (S.z y), v.length ≤ w.length) ∨
    ∃ z ∈ P, ∃ v : S.G.Walk (S.z x) (S.z z), v.length < w.length

theorem Keeps.refl (S : Stage r m) (P : Finset (Fin m)) : Keeps S S P :=
  fun _ _ w => .inl ⟨w,le_rfl⟩

theorem Keeps.trans (h : Keeps S T P₀) (h' : Keeps T A P₁) :
    Keeps S A (P₀ ∪ P₁) := by
  intro x y w
  rcases h' x y w with ⟨v,hv⟩ | ⟨i,hi,v,hv⟩
  · rcases h x y v with ⟨u,hu⟩ | ⟨j,hj,u,hu⟩
    · exact .inl ⟨u,hu.trans hv⟩
    · exact .inr ⟨j,mem_union_left _ hj,u,hu.trans_le hv⟩
  · rcases h x i v with ⟨u,hu⟩ | ⟨j,hj,u,hu⟩
    · exact .inr ⟨i,mem_union_right _ hi,u,hu.trans_lt hv⟩
    · exact .inr ⟨j,mem_union_left _ hj,u,hu.trans hv⟩

theorem keeps_grow (S : Stage (r+1) m) (H : Board r) (P : Finset (Fin m))
    (π : P.map S.z ≃ H.B) {D : Finset H.V} (hd : D ⊆ H.B) :
    Keeps S (S.grow H P π hd) P := by
  let f : (S.grow H P π hd).G →g attachGraph S.G H.G _ π := ⟨Subtype.val, fun e => e⟩
  intro x y w
  have hi := walk_prefix S.G H.G π (w.map f) (S.z x) (S.z y) rfl rfl
  rw [Walk.length_map] at hi
  rcases hi with h | ⟨z,hz,v,hv⟩
  · exact .inl h
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
  exact .inr ⟨i,hi,v,hv⟩

def Apart (S : Stage r m) (P : Finset (Fin m)) (j : ℕ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ w : S.G.Walk (S.z x) (S.z y), j < w.length

theorem Apart.map (h : Apart S P₀ j) : Separated S.G (P₀.map S.z) j := by
  intro x hx y hy hxy
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
  obtain ⟨l,hl,rfl⟩ := mem_map.mp hy
  exact h i hi l hl (fun eq => hxy (congrArg S.z eq))

theorem Apart.zero (S : Stage r m) (P : Finset (Fin m)) : Apart S P 0 := by
  intro x _ y _ hxy w
  exact Nat.pos_of_ne_zero fun he => hxy (S.z.injective (Walk.eq_of_length_eq_zero he))

theorem Keeps.apart (h : Keeps S T P₀) (hp : Apart S Q j) (hs : Apart S P₁ k)
    (hj : j < k) (h₀ : P₀ ⊆ Q) (h₁ : P₁ ⊆ Q) (hd : Disjoint P₁ P₀) :
    Apart T P₁ (j+1) := by
  intro x hx y hy hxy w
  rcases h x y w with ⟨v,hv⟩ | ⟨z,hz,v,hv⟩
  · have := hs _ hx _ hy hxy v
    omega
  · have : x ≠ z := by rintro rfl; exact Finset.disjoint_left.mp hd hx hz
    have := hp x (h₁ hx) z (h₀ hz) this v
    omega

theorem color_sites {Δ : ℕ} (hΔ : 2 ≤ Δ) (hk : 1 ≤ k) (hd : MaxDeg S.G Δ)
    (P : Finset (Fin m)) :
    ∃ C : Fin (Δ^(k+1)) → Finset (Fin m),
      (∀ a b, a ≠ b → Disjoint (C a) (C b)) ∧ univ.biUnion C = P ∧
      ∀ i, Apart S (C i) k := by
  obtain ⟨A,ha,hu,hs⟩ := exists_dist_coloring S.G Δ k hΔ hk hd.deg (P.map S.z)
  let C := fun i => P.filter fun x => S.z x ∈ A i
  refine ⟨C,?_,?_,?_⟩
  · exact fun a b hn => Finset.disjoint_left.mpr fun _ hx hy =>
      Finset.disjoint_left.mp (ha a b hn) (mem_filter.mp hx).2 (mem_filter.mp hy).2
  · ext x
    refine ⟨fun hx => ?_,fun hx => ?_⟩
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hi).1
    · have hi := mem_map_of_mem S.z hx
      rw [← hu] at hi
      obtain ⟨i,hj,hi⟩ := mem_biUnion.mp hi
      exact mem_biUnion.mpr ⟨i,hj,mem_filter.mpr ⟨hx,hi⟩⟩
  · exact fun i _ hx _ hy hxy =>
      hs i _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 (fun he => hxy (S.z.injective he))

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

theorem scale_up (a q : ℚ) (hq : 0 < q) : ∃ n : ℕ, 1 ≤ n ∧ a ≤ q*n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (a/q)
  refine ⟨n+1, by omega, (div_le_iff₀' hq).mp ?_⟩
  exact hn.le.trans (by push_cast; linarith)

theorem need (a q : ℚ) (hq : 0 < q) : ∃ n : ℕ, ∀ m ≥ n, a ≤ q*m := by
  obtain ⟨n,_,h⟩ := scale_up a q hq
  exact ⟨n,fun m hm => h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) hq.le)⟩

theorem choose_ratio {δ q f : ℚ} (hd : 0 < δ) (hq : 0 < q) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ (u m : ℕ), u*R ≤ m → (u : ℚ) ≤ δ*m ∧ f*u ≤ q*m := by
  obtain ⟨n,hn,he⟩ := scale_up 1 δ hd
  obtain ⟨n',_,he'⟩ := scale_up f q hq
  refine ⟨n+n', by omega,fun u m hu => ?_⟩
  have h₁ : (u : ℚ)*n ≤ m := by
    exact_mod_cast (Nat.mul_le_mul_left u (Nat.le_add_right n n')).trans hu
  have h₂ : (u : ℚ)*n' ≤ m := by
    exact_mod_cast (Nat.mul_le_mul_left u (Nat.le_add_left n' n)).trans hu
  constructor
  · linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℚ) u),
      mul_le_mul_of_nonneg_left h₁ hd.le]
  · linarith only [mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (α := ℚ) u),
      mul_le_mul_of_nonneg_left h₂ hq.le]

theorem size_ratio (s : ℕ) {δ : ℚ} (hd : 0 < δ) :
    ∃ a : ℕ, 1 ≤ a ∧ ∀ (m p : ℕ), δ*m ≤ p → s*m ≤ a*p := by
  obtain ⟨a,ha,he⟩ := scale_up s δ hd
  refine ⟨a,ha,fun m p hp => ?_⟩
  have : (s : ℚ)*m ≤ (a : ℚ)*p := by
    linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℚ) m),
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℚ) a)]
  exact_mod_cast this

theorem choose_cutoffs (K D N : ℕ) {γ δ : ℚ} (hg : 0 < γ) (hd : 0 < δ) :
    ∃ n : ℕ, ∀ m ≥ n, K ≤ γ*m ∧ D ≤ δ*m ∧ N ≤ δ*m := by
  obtain ⟨i,hi⟩ := need K γ hg
  obtain ⟨j,hj⟩ := need D δ hd
  obtain ⟨k,hk⟩ := need N δ hd
  exact ⟨i+j+k,fun m hm => ⟨hi m (by omega),hj m (by omega),hk m (by omega)⟩⟩

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {r m : ℕ}

/-- The parameters used for a fixed induction step, including the target
tolerances and a distance scale K controlling short components. -/
structure Goal where
  L : ℕ
  c : ℚ
  τ : ℚ
  η : ℚ
  K : ℕ
  hc : 0 ≤ c
  ht : 0 < τ
  he : 0 < η
  he1 : η ≤ 1/32
  he2 : η ≤ τ/4
  he3 : η*K < 1
  hk : 1 ≤ K
  hk' : c+1 ≤ τ/4*K

/-- All numerical bounds here must be independent of m. -/
structure Limits (A : Goal) where
  Δ : ℕ
  size : ℕ
  γ : ℚ
  ε : ℚ
  σ : ℚ
  hΔ : 2 ≤ Δ
  hs : 1 ≤ size
  hg : 0 < γ
  hg' : γ ≤ 1/2
  he : 0 ≤ ε
  he' : ε < A.η
  ht : 0 ≤ σ
  ht' : σ < A.τ

structure Good (A : Goal) (b : Limits A) (S : Stage (r+1) m) : Prop where
  card : Fintype.card S.V ≤ b.size*m
  deg : MaxDeg S.G b.Δ
  sp : IsTreeSparse S.G (b.γ*m) b.ε
  thin : ThinTwo S.G S.B A.L b.σ (low A.c) (high A.c r)

def Supply (r : ℕ) (c : ℚ) : Prop :=
  ∀ (L R : ℕ) (τ η : ℚ), 1 ≤ R → 0 < τ → 0 < η → η ≤ 1/32 →
    ∃ (Δ N : ℕ) (γ : ℚ), 2 ≤ Δ ∧ 0 < γ ∧ γ ≤ 1/2 ∧
      ∀ M ≥ N, ∃ H : Board r, H.right = M ∧ H.left * R ≤ M ∧ MaxDeg H.G Δ ∧
        IsTreeSparse H.G (γ*M) η ∧ Thin H.G L τ c

variable {A : Goal} {b b' : Limits A} {δ δ' : ℚ}
  {S T U : Stage (r+1) m} {P Q : Finset (Fin m)}

structure Added (S T : Stage (r+1) m) (P : Finset (Fin m)) (δ : ℚ) : Prop where
  old : Keeps S T P
  left : (T.left : ℚ) ≤ S.left + δ*m
  right : (S.right : ℚ) + P.card ≤ T.right + δ*m

theorem Added.trans (h : Added S T P δ) (h' : Added T U Q δ') (hd : Disjoint P Q) :
    Added S U (P ∪ Q) (δ+δ') := by
  refine ⟨h.old.trans h'.old,?_,?_⟩
  · linarith only [h.left,h'.left]
  · rw [card_union_of_disjoint hd]
    push_cast
    linarith only [h.right,h'.right]

def Can (r : ℕ) (A : Goal) (j : ℕ) : Prop :=
  ∀ (b : Limits A) (δ : ℚ), 0 < δ → δ ≤ 1 →
    ∃ (b' : Limits A) (n : ℕ), ∀ m ≥ n, ∀ S : Stage (r+1) m, Good A b S →
      ∀ P, Apart S P j → ∃ T, Good A b' T ∧ Added S T P δ

theorem ThinTwo.relax {V : Type} {G : SimpleGraph V} {B : Finset V} {L : ℕ}
    {σ τ l t : ℚ} (h : ThinTwo G B L σ l t) (hστ : σ ≤ τ) :
    ThinTwo G B L τ l t := by
  intro W F hf hl
  exact (h W F hf hl).trans (add_le_add_left
    (add_le_add_left (mul_le_mul_of_nonneg_right (add_le_add_right hστ _)
      (Nat.cast_nonneg _)) _) _)

theorem Good.relax (h : Good A b S) (hΔ : b.Δ ≤ b'.Δ) (hs : b.size ≤ b'.size)
    (hg : b'.γ ≤ b.γ) (he : b.ε ≤ b'.ε) (ht : b.σ ≤ b'.σ) :
    Good A b' S :=
  ⟨h.card.trans (Nat.mul_le_mul_right _ hs),fun v => (h.deg v).trans hΔ,
    isTreeSparse_mono h.sp (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _)) he,
    h.thin.relax ht⟩

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {A : Goal} {r m Δ : ℕ} {b : Limits A} {S : Stage (r+1) m}
  {P : Finset (Fin m)} {γ δ : ℚ}

def upgrade (b : Limits A) (Δ : ℕ) (γ δ : ℚ) (hg : 0 < γ) (hg' : γ ≤ b.γ)
    (hd : 0 < δ) (hd' : δ ≤ 1) : Limits A where
  Δ := max b.Δ Δ + 1
  size := b.size + 2
  γ := γ*δ
  ε := (A.η + b.ε)/2
  σ := (A.τ + b.σ)/2
  hΔ := by have := b.hΔ; omega
  hs := by omega
  hg := mul_pos hg hd
  hg' := (mul_le_of_le_one_right hg.le hd').trans (hg'.trans b.hg')
  he := by linarith [A.he,b.he]
  he' := by linarith [b.he']
  ht := by linarith [A.ht,b.ht]
  ht' := by linarith [b.ht']

theorem same_good (h : Good A b S) (hg : 0 < γ) (hg' : γ ≤ b.γ)
    (hd : 0 < δ) (hd' : δ ≤ 1) (Δ : ℕ) :
    Good A (upgrade b Δ γ δ hg hg' hd hd') S := by
  apply h.relax
  · change b.Δ ≤ max b.Δ Δ + 1
    omega
  · exact Nat.le_add_right _ _
  · exact (mul_le_of_le_one_right hg.le hd').trans hg'
  · change b.ε ≤ (A.η+b.ε)/2
    linarith [b.he']
  · change b.σ ≤ (A.τ+b.σ)/2
    linarith [b.ht']

theorem good_grow (h : Good A b S) (hs : Apart S P (2*A.K)) (hk : A.K ≤ b.γ*m)
    (H : Board r) (hc : Fintype.card H.V ≤ 2*P.card) (hdg : MaxDeg H.G Δ)
    (hthin : Thin H.G A.L (A.τ/4) A.c)
    (hu : (low A.c+r)*((A.L * H.left : ℕ) : ℚ) ≤ (A.τ-b.σ)/2*(b.γ*m))
    (π : P.map S.z ≃ H.B) {T : Finset H.V} (ht : T ⊆ H.B)
    (hg : 0 < γ) (hg' : γ ≤ b.γ) (hd : 0 < δ) (hd' : δ ≤ 1) (hp : δ*m ≤ P.card)
    (hsp : IsTreeSparse (S.grow H P π ht).G (γ*P.card) ((A.η+b.ε)/2)) :
    Good A (upgrade b Δ γ δ hg hg' hd hd') (S.grow H P π ht) := by
  have hp' : P.card ≤ m := by simpa using card_le_univ P
  let J := S.toBoard.joined H (S.sites P) π
  have ht' := S.toBoard.keep_left_all H (S.sites P) π ht
  refine ⟨?_,?_,?_,?_⟩
  · have hc' : Fintype.card (S.grow H P π ht).V ≤ Fintype.card (S.V ⊕ H.V) :=
      Fintype.card_le_of_injective _ Subtype.val_injective
    rw [Fintype.card_sum] at hc'
    change _ ≤ (b.size+2)*m
    rw [Nat.add_mul]
    have := h.card
    omega
  · exact (S.toBoard.max_joined H h.deg hdg (S.sites P) π).restrict
      (Function.Embedding.subtype (S.toBoard.keep H T))
  · apply isTreeSparse_mono hsp _ le_rfl
    change γ*δ*m ≤ γ*P.card
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hp hg.le
  · have hshort : Short S.G A.K := IsTreeSparse.short h.sp b.he hk
      ((mul_le_mul_of_nonneg_right b.he'.le (Nat.cast_nonneg _)).trans_lt A.he3)
    have hth : ThinTwo J.G J.B A.L ((A.τ+b.σ)/2) (low A.c) (high A.c r) :=
      thin_join H.parts (fun y hy => (H.reg y hy).le) (S.sites P) hs.map (b.he'.le.trans A.he2)
        h.sp hshort h.thin hthin A.hc A.ht b.ht b.ht'.le A.hk' A.hk hu π
    exact J.trim_thin (hp := ht') hth

theorem added_grow (S : Stage (r+1) m) (H : Board r) (P : Finset (Fin m))
    (π : P.map S.z ≃ H.B) {T : Finset H.V} (ht : T ⊆ H.B)
    (hc : H.right = P.card) (hl : (H.left : ℚ) ≤ δ*m) (hT : (T.card : ℚ) ≤ δ*m) :
    Added S (S.grow H P π ht) P δ := by
  refine ⟨keeps_grow S H P π ht,?_,?_⟩
  · rw [Stage.left_grow]
    push_cast
    exact add_le_add_right hl _
  · have he := S.right_grow H P π ht
    rw [hc] at he
    have he' := congrArg (Nat.cast (R := ℚ)) he
    push_cast at he'
    linarith only [he',hT]

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {A : Goal} {r : ℕ}

theorem can_far (h : Supply r A.c) : Can r A (2*A.K) := by
  intro b δ hd hd'
  have hp : 0 < (A.τ-b.σ)/2*b.γ := mul_pos (by linarith [b.ht']) b.hg
  obtain ⟨R,hR,hu⟩ := choose_ratio (f := (low A.c+r)*A.L) hd hp
  obtain ⟨a,ha,ha'⟩ := size_ratio b.size hd
  obtain ⟨Δ,N,g,hΔ,hg,hg',hB⟩ := h A.L R (A.τ/4) (A.η/3) hR
    (by linarith [A.ht]) (by linarith [A.he]) (by linarith [A.he,A.he1])
  obtain ⟨D,M,q,_,hq,_,hqb,_,hm⟩ :=
    random_matching_params (A₂ := 2) (ε := (A.η+b.ε)/2)
      (ε₂ := A.η/3) b.hΔ hΔ ha (by decide) b.hg b.hg' hg hg' b.he
      (by linarith [b.he']) (by linarith [A.he]) (by linarith [b.he,A.he])
      (by linarith [b.he',A.he1])
  obtain ⟨n,hn⟩ := choose_cutoffs A.K D (N+M) b.hg hd
  refine ⟨upgrade b Δ q δ hq hqb hd hd',n,?_⟩
  intro m hmn S hs P hsep
  obtain ⟨hk,hD,hw⟩ := hn m hmn
  have hmc : P.card ≤ m := by simpa using card_le_univ P
  by_cases hP : δ*m ≤ P.card
  · have hmin : N+M ≤ P.card := by exact_mod_cast hw.trans hP
    obtain ⟨H,hc,hl,hdeg,hsp,hh⟩ := hB P.card (by omega)
    have hl' : H.left ≤ P.card := (Nat.le_mul_of_pos_right _ hR).trans hl
    have hsize : Fintype.card H.V ≤ 2*P.card := by rw [← H.total, hc]; omega
    have hsize' : Fintype.card S.V ≤ a*P.card := hs.card.trans (ha' _ _ hP)
    have hsp' : IsTreeSparse S.G (b.γ*P.card) b.ε :=
      isTreeSparse_mono hs.sp (mul_le_mul_of_nonneg_left (by exact_mod_cast hmc) b.hg.le) le_rfl
    obtain ⟨π,T,ht,ht',he⟩ := hm P.card (by omega) S.V H.V S.G H.G (P.map S.z) H.B
      (card_map _) hc hsize' hsize hs.deg.deg hdeg.deg hsp' hsp
    obtain ⟨hleft,hfit⟩ := hu H.left m (hl.trans hmc)
    have hfit' : (low A.c+r)*((A.L*H.left : ℕ) : ℚ) ≤ (A.τ-b.σ)/2*(b.γ*m) := by
      push_cast
      linarith only [hfit]
    exact ⟨S.grow H P π ht,good_grow hs hsep hk H hsize hdeg hh hfit' π ht hq hqb hd hd' hP he,
      added_grow S H P π ht hc hleft ((Nat.cast_le.mpr ht').trans hD)⟩
  · exact ⟨S,same_good hs hq hqb hd hd' Δ,Keeps.refl _ _,
      le_add_of_nonneg_right (by positivity),add_le_add_right (le_of_not_ge hP) _⟩

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {A : Goal} {r j k : ℕ} {δ : ℚ}

/-- Process a bounded number of cells with a uniform size threshold.
The coloring is chosen only after the size and input graph are specified. -/
theorem many_cells (h : Can r A (j+1)) (hjk : j < k) (b : Limits A)
    (hd : 0 < δ) (hd' : δ ≤ 1) (n : ℕ) :
    ∃ (b' : Limits A) (N : ℕ), ∀ m ≥ N, ∀ S : Stage (r+1) m, Good A b S →
      ∀ (I : Type) (C : I → Finset (Fin m)) (s : Finset I), s.card = n →
        (∀ a b, a ≠ b → Disjoint (C a) (C b)) →
        (∀ i, Apart S (C i) k) → Apart S (s.biUnion C) j →
        ∃ T, Good A b' T ∧ Added S T (s.biUnion C) ((n : ℚ)*δ) := by
  induction n with
  | zero =>
    refine ⟨b,0,?_⟩
    intro m _ S hs I C s hn _ _ _
    rw [card_eq_zero.mp hn]
    exact ⟨S, hs, Keeps.refl _ _, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨b₀,N,h₀⟩ := ih
    obtain ⟨b₁,M,h₁⟩ := h b₀ δ hd hd'
    refine ⟨b₁,N+M,?_⟩
    intro m hm S hs I C s hn hdj hsep hbase
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
    let s' := s.erase i
    have he : s.biUnion C = s'.biUnion C ∪ C i := by
      rw [← insert_erase hi,biUnion_insert,Finset.union_comm]
    have hf : Disjoint (C i) (s'.biUnion C) := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨l,hl,hy⟩ := mem_biUnion.mp hx'
      exact Finset.disjoint_left.mp (hdj _ _ (mem_erase.mp hl).1) hy hx
    have hu : s'.biUnion C ⊆ s.biUnion C := by rw [he]; exact Finset.subset_union_left
    have hv : C i ⊆ s.biUnion C := by rw [he]; exact Finset.subset_union_right
    have hb : Apart S (s'.biUnion C) j := fun x hx y hy => hbase x (hu hx) y (hu hy)
    obtain ⟨T,ht,hadd⟩ := h₀ m (by omega) S hs I C s' (by
      unfold s'
      rw [card_erase_of_mem hi,hn,Nat.add_sub_cancel]) hdj hsep hb
    obtain ⟨U,hU,hadd'⟩ := h₁ m (by omega) T ht (C i)
      (hadd.old.apart hbase (hsep i) hjk hu hv hf)
    rw [he,Nat.cast_succ,add_mul,one_mul]
    exact ⟨U,hU,hadd.trans hadd' hf.symm⟩

theorem can_closer (h : Can r A (j+1)) (hj : j < 2*A.K) : Can r A j := by
  intro b δ hd hd'
  let n := b.Δ^(2*A.K+1)
  have hn : (0 : ℚ) < n := by have := b.hΔ; unfold n; positivity
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n from Nat.cast_pos.mp hn)
  obtain ⟨b',N,h'⟩ := many_cells h hj b (div_pos hd hn)
    ((div_le_one hn).mpr (hd'.trans hn')) n
  refine ⟨b',N,?_⟩
  intro m hm S hs P hp
  obtain ⟨C,hC,hu,ha⟩ := color_sites b.hΔ (show 1 ≤ 2*A.K by omega) hs.deg P
  obtain ⟨T,ht,hadd⟩ := h' m hm S hs (Fin n) C univ (by simp) hC ha (hu.symm ▸ hp)
  rw [hu,mul_div_cancel₀ _ hn.ne'] at hadd
  exact ⟨T,ht,hadd⟩

theorem can_round (h : Can r A (2*A.K)) : Can r A 0 := by
  suffices ∀ n j : ℕ, n+j = 2*A.K → Can r A j from this _ 0 (Nat.add_zero _)
  intro n
  induction n with
  | zero =>
    intro j he
    rw [zero_add] at he
    exact he.symm ▸ h
  | succ n ih =>
    intro j he
    exact can_closer (ih (j+1) (by omega)) (by omega)

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {r : ℕ} {A : Goal}

theorem empty_dn {V : Type} (W : Finset V) (x : V) : dn (⊥ : SimpleGraph V) W x = 0 := by
  simp [dn]

theorem empty_count {V : Type} (W : Finset V) : inducedEdgeCount ⊥ W = 0 := by
  have hi := dn_sum ⊥ W
  simp [empty_dn] at hi
  omega

theorem empty_sparse {V : Type} (γ η : ℚ) :
    IsTreeSparse (⊥ : SimpleGraph V) γ η := fun W _ _ _ => by rw [empty_count]; omega

def blank (r m : ℕ) : Stage (r+1) m where
  V := Fin m
  G := ⊥
  B := ∅
  parts := fun _ _ h => False.elim h
  reg := by simp
  z := Function.Embedding.refl _
  base := by simp

def first (A : Goal) : Limits A where
  Δ := 2
  size := 1
  γ := 1/2
  ε := 0
  σ := 0
  hΔ := by decide
  hs := by decide
  hg := by norm_num
  hg' := le_rfl
  he := le_rfl
  he' := A.he
  ht := le_rfl
  ht' := A.ht

theorem good_blank (A : Goal) (r m : ℕ) : Good A (first A) (blank r m) := by
  refine ⟨?_,?_,empty_sparse _ _,?_⟩
  · change Fintype.card (Fin m) ≤ 1*m
    simp
  · change MaxDeg (⊥ : SimpleGraph (Fin m)) 2
    intro x
    rw [empty_dn]
    omega
  · intro W F _ _
    have hl := low_pos A.hc
    have hh := hl.trans_le (low_le_high A.c r)
    change (inducedEdgeCount (⊥ : SimpleGraph (blank r m).V) W : ℚ) ≤ (1+(0 : ℚ))*W.card +
      low A.c * _ + high A.c r * _
    rw [empty_count, Nat.cast_zero]
    positivity

theorem supply_zero : Supply 0 1 := by
  intro L R τ η _ ht _ _
  refine ⟨2,0,1/2,by decide,by norm_num,le_rfl,?_⟩
  intro M _
  let S : Board 0 := {
    V := Fin M, G := ⊥, B := univ, parts := fun _ _ h => False.elim h
    reg := fun _ _ => empty_dn _ _ }
  refine ⟨S,?_,?_,?_,empty_sparse _ _,?_⟩
  · simp [Board.right,S]
  · have hB : S.B = univ := rfl
    unfold Board.left
    rw [hB]
    simp
  · intro v
    exact (empty_dn _ _).le.trans (Nat.zero_le _)
  · intro W F _ _
    change (inducedEdgeCount (⊥ : SimpleGraph (Fin M)) W : ℚ) ≤ _
    rw [empty_count,Nat.cast_zero]
    positivity

theorem ready_goal (L : ℕ) {c τ η : ℚ} (hc : 0 ≤ c) (ht : 0 < τ) (he : 0 < η)
    (he' : η ≤ 1/32) : ∃ A : Goal, A.c = c ∧ A.L = L ∧ A.τ = τ ∧ A.η ≤ η := by
  obtain ⟨K,hK,hk⟩ := scale_up (c+1) (τ/4) (by positivity)
  let u : ℚ := min (min η (τ/4)) (1/((K : ℚ)+1))
  have hu := (min_le_left (min η (τ/4)) (1/((K : ℚ)+1)))
  have hu' : 0 < u := by unfold u; positivity
  have hu1 : u ≤ η := hu.trans (min_le_left _ _)
  have hu2 : u ≤ τ/4 := hu.trans (min_le_right _ _)
  have hu3 : u*K < 1 := by
    have h : u ≤ 1/((K : ℚ)+1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h,hu']
  exact ⟨⟨L,c,τ,u,K,hc,ht,hu',hu1.trans he',hu2,hu3,hK,hk⟩,rfl,rfl,rfl,hu1⟩

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {A : Goal} {r R m : ℕ}

theorem rounds (h : Can r A 0) {δ : ℚ} (hd : 0 < δ) (hd' : δ ≤ 1) (i : ℕ) :
    ∃ (b : Limits A) (N : ℕ), ∀ m ≥ N, ∃ S : Stage (r+1) m, Good A b S ∧
      (S.left : ℚ) ≤ m + (i : ℚ)*δ*m ∧ (i : ℚ)*m ≤ S.right + (i : ℚ)*δ*m := by
  induction i with
  | zero =>
    refine ⟨first A,0,fun m _ => ⟨blank r m,good_blank A r m,?_,?_⟩⟩
    · have ht := (blank r m).toBoard.total
      change _ = Fintype.card (Fin m) at ht
      rw [Fintype.card_fin] at ht
      simp only [Nat.cast_zero,zero_mul,add_zero]
      exact_mod_cast show (blank r m).left ≤ m by omega
    · simp
  | succ i ih =>
    obtain ⟨b₀,N,h₀⟩ := ih
    obtain ⟨b₁,M,h₁⟩ := h b₀ δ hd hd'
    refine ⟨b₁,N+M,?_⟩
    intro m hm
    obtain ⟨S,hs,hs₁,hs₂⟩ := h₀ m (by omega)
    obtain ⟨T,ht,hadd⟩ := h₁ m (by omega) S hs univ (Apart.zero _ _)
    have hr := hadd.right
    rw [card_univ,Fintype.card_fin] at hr
    refine ⟨T,ht,?_,?_⟩
    · push_cast
      linarith only [hs₁,hadd.left]
    · push_cast
      linarith only [hs₂,hr]

theorem many_rounds (h : Can r A 0) (R : ℕ) :
    ∃ (b : Limits A) (N : ℕ), ∀ m ≥ N, ∃ S : Stage (r+1) m, Good A b S ∧
      S.left ≤ 2*m ∧ (4*R)*m ≤ S.right := by
  let n := 4*R+1
  have hn : (0 : ℚ) < n := by unfold n; positivity
  have hn' : (1 : ℚ) ≤ n := by unfold n; push_cast; linarith [Nat.cast_nonneg (α := ℚ) R]
  obtain ⟨b,N,hb⟩ := rounds h (one_div_pos.mpr hn) ((div_le_one hn).mpr hn') n
  refine ⟨b,N,?_⟩
  intro m hm
  obtain ⟨S,hs,hl,hr⟩ := hb m hm
  rw [mul_div_cancel₀ _ hn.ne',one_mul] at hl hr
  rw [show n = 4*R+1 from rfl] at hr
  push_cast at hr
  have hl' : (S.left : ℚ) ≤ 2*m := by linarith only [hl]
  have hr' : (4*(R : ℚ))*m ≤ S.right := by linarith only [hr]
  exact ⟨S,hs,by exact_mod_cast hl',by exact_mod_cast hr'⟩

theorem room_for_trim (hR : 1 ≤ R) {N M : ℕ} (hM : (N+1)*(2*R) ≤ M) :
    ∃ m ≥ N, 2*m*R ≤ M ∧ M ≤ 4*R*m := by
  have h0 : 0 < 2*R := by omega
  let m := M / (2*R)
  have hm : N+1 ≤ m := (Nat.le_div_iff_mul_le h0).mpr hM
  have he : m*(2*R) ≤ M := Nat.div_mul_le_self _ _
  have hlo : M < (m+1)*(2*R) := by
    have hn : ¬m+1 ≤ m := by omega
    exact lt_of_not_ge (fun h => hn ((Nat.le_div_iff_mul_le h0).mpr h))
  refine ⟨m,by omega,by linarith only [he],?_⟩
  have ht := Nat.mul_le_mul_right (2*R) (show m+1 ≤ 2*m by omega)
  linarith only [hlo,ht]

theorem trim_to_size {b : Limits A} {S : Stage (r+1) m} (h : Good A b S)
    {M : ℕ} (hm : M ≤ S.right) :
    ∃ H : Board (r+1), H.right = M ∧ H.left = S.left ∧ MaxDeg H.G b.Δ ∧
      IsTreeSparse H.G (b.γ*m) b.ε ∧ Thin H.G A.L A.τ (high A.c r) := by
  obtain ⟨D,hd,hc⟩ := exists_subset_card_eq (s := S.B) hm
  let p := fun v => v ∈ S.B → v ∈ D
  let dec : DecidablePred p := fun _ => Classical.propDecidable _
  have hp : ∀ v, v ∉ S.B → p v := fun _ hv h' => (hv h').elim
  have he : S.B.filter p = D := by
    ext x
    exact ⟨fun hx => (mem_filter.mp hx).2 (mem_filter.mp hx).1,fun hx =>
      mem_filter.mpr ⟨hd hx,fun _ => hx⟩⟩
  exact ⟨S.toBoard.trim p hp,(S.toBoard.right_trim p hp).trans ((congrArg card he).trans hc),
    S.toBoard.left_trim p hp,h.deg.restrict (Function.Embedding.subtype p),
    isTreeSparse_induce (P := p) h.sp,
    ((S.toBoard.trim_thin (hp := hp) h.thin).relax b.ht'.le).forget (low_le_high _ _)⟩

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {r : ℕ} {c : ℚ}

theorem successor (hc : 0 ≤ c) (hi : Supply r c) : Supply (r+1) (high c r) := by
  intro L R τ η hR ht he he'
  obtain ⟨A,rfl,rfl,rfl,hA⟩ := ready_goal L hc ht he he'
  obtain ⟨b,N,hb⟩ := many_rounds (can_round (can_far (A := A) hi)) R
  let γ := b.γ/(4*R)
  have hr : (1 : ℚ) ≤ 4*R := by exact_mod_cast (show 1 ≤ 4*R by omega)
  have hf : (0 : ℚ) < 4*R := lt_of_lt_of_le zero_lt_one hr
  have hg : 0 < γ := div_pos b.hg hf
  have hg' : γ ≤ 1/2 := (div_le_self b.hg.le hr).trans b.hg'
  refine ⟨b.Δ,(N+1)*(2*R),γ,b.hΔ,hg,hg',?_⟩
  intro M hM
  obtain ⟨m,hm,hsize,hsize'⟩ := room_for_trim hR hM
  obtain ⟨S,hs,hl,hright⟩ := hb m hm
  obtain ⟨H,hc,hleft,hdeg,hsp,hthin⟩ := trim_to_size hs (hsize'.trans hright)
  refine ⟨H,hc,?_,hdeg,isTreeSparse_mono hsp ?_ (b.he'.le.trans hA),hthin⟩
  · rw [hleft]
    exact (Nat.mul_le_mul_right _ hl).trans hsize
  · have hcast : (M : ℚ) ≤ 4*(R : ℚ)*m := by exact_mod_cast hsize'
    apply (mul_le_mul_of_nonneg_left hcast hg.le).trans
    rw [← mul_assoc, show γ*(4*R) = b.γ from div_mul_cancel₀ _ hf.ne']

def cost : ℕ → ℚ
  | 0 => 1
  | r+1 => high (cost r) r

theorem cost_pos (r : ℕ) : 0 < cost r := by
  induction r with
  | zero => exact one_pos
  | succ r ih => exact (low_pos ih.le).trans_le (low_le_high _ _)

/-- Uniform sparse bipartite graphs with exact right degree and arbitrarily
many right vertices per left vertex. The coefficient cost depends only on r. -/
theorem supply (r : ℕ) : Supply r (cost r) := by
  induction r with
  | zero => exact supply_zero
  | succ r ih => exact successor (cost_pos r).le ih

theorem high_girth_boards (r L R g : ℕ) {τ : ℚ} (hR : 1 ≤ R) (ht : 0 < τ) :
    ∃ N : ℕ, ∀ M ≥ N, ∃ H : Board r, H.right = M ∧ H.left * R ≤ M ∧
      Short H.G g ∧ Thin H.G L τ (cost r) := by
  let η : ℚ := 1/((g : ℚ)+32)
  have he : 0 < η := by unfold η; positivity
  have he' : η ≤ 1/32 := one_div_le_one_div_of_le (by norm_num) (by
    linarith [Nat.cast_nonneg (α := ℚ) g])
  have hsmall : η*g < 1 := by
    unfold η
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨_,N,γ,_,hg,_,hb⟩ := supply r L R τ η hR ht he he'
  obtain ⟨K,hk⟩ := need g γ hg
  refine ⟨K+N,?_⟩
  intro M hm
  obtain ⟨H,hc,hl,_,hsp,hthin⟩ := hb M (by omega)
  exact ⟨H,hc,hl,IsTreeSparse.short hsp he.le (hk M (by omega)) hsmall,hthin⟩

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {V : Type} {G : SimpleGraph V} {v : V} {p : G.Walk v v}

theorem cycle_size (h : p.IsCycle) : p.support.toFinset.card = p.length := by
  have hn : v ∈ p.support.tail.toFinset := List.mem_toFinset.mpr (Walk.end_mem_tail_support h.not_nil)
  have he := congrArg List.toFinset p.cons_tail_support
  rw [List.toFinset_cons,insert_eq_of_mem hn] at he
  rw [← he,List.toFinset_card_of_nodup h.support_nodup,List.length_tail,p.length_support]
  omega

theorem cycle_degree (h : p.IsCycle) {x : V} (hx : x ∈ p.support.toFinset) :
    dn p.toSubgraph.spanningCoe p.support.toFinset x = 2 := by
  rw [← h.ncard_neighborSet_toSubgraph_eq_two (List.mem_toFinset.mp hx),dn,← Set.ncard_coe_finset]
  congr 1
  ext y
  exact ⟨fun hy => (mem_filter.mp hy).2, fun hy =>
    mem_filter.mpr ⟨List.mem_toFinset.mpr (p.mem_verts_toSubgraph.mp
      (p.toSubgraph.edge_vert (p.toSubgraph.adj_symm hy))),hy⟩⟩

theorem count_inter [Fintype V] (G : SimpleGraph V) (W : Finset V) :
    inducedEdgeCount G W = #(G.edgeFinset ∩ W.sym2) := by
  rw [← filter_edgeFinset_toFinset_subset, card_filter_edgeFinset_toFinset_subset]
  unfold inducedEdgeCount
  congr!

theorem count_univ [Fintype V] (G : SimpleGraph V) :
    inducedEdgeCount G univ = G.edgeSet.ncard := by
  rw [count_inter]
  rw [show G.edgeFinset ∩ univ.sym2 = G.edgeFinset by ext; simp]
  rw [← Set.ncard_coe_finset, coe_edgeFinset]

theorem chord_count [Fintype V] (h : p.IsCycle) :
    {e : Sym2 V | p.IsChord e}.ncard + p.length = inducedEdgeCount G p.support.toFinset := by
  let E := G.edgeFinset ∩ p.support.toFinset.sym2
  have hs : p.edges.toFinset ⊆ E := by
    intro e he
    rw [List.mem_toFinset] at he
    refine mem_inter.mpr ⟨mem_edgeFinset.mpr (p.edges_subset_edgeSet he),?_⟩
    induction e using Sym2.ind with
    | _ x y =>
      exact mk_mem_sym2_iff.mpr ⟨List.mem_toFinset.mpr (p.fst_mem_support_of_mem_edges he),
        List.mem_toFinset.mpr (p.snd_mem_support_of_mem_edges he)⟩
  have he : {e : Sym2 V | p.IsChord e} = ((E \ p.edges.toFinset : Finset _) : Set _) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Set.mem_ofPred_eq, Walk.isChord_sym2Mk, mem_coe, mem_sdiff, E, mem_inter,
        mem_edgeFinset,mem_edgeSet,mk_mem_sym2_iff,List.mem_toFinset]
      tauto
  have hl := List.toFinset_card_of_nodup h.edges_nodup
  rw [Walk.length_edges] at hl
  rw [he,Set.ncard_coe_finset,← hl,count_inter]
  exact card_sdiff_add_card_eq_card hs

theorem Thin.cycle_bound [Fintype V] {τ c : ℚ} (ht : Thin G 2 τ c)
    (h : p.IsCycle) : ({e : Sym2 V | p.IsChord e}.ncard : ℚ) ≤ τ*p.length := by
  have hd : Bounded p.toSubgraph.spanningCoe p.support.toFinset 2 :=
    fun _ hx => (cycle_degree h hx).le
  have hb : bad p.toSubgraph.spanningCoe p.support.toFinset (fun _ => True) = 0 := by
    rw [bad_sum]
    refine sum_eq_zero fun x hx => ?_
    rw [cycle_degree h hx]
    exact if_neg (by simp)
  have he := ht _ _ p.toSubgraph.spanningCoe_le hd
  rw [← chord_count h,cycle_size h,hb] at he
  push_cast at he
  linarith only [he]

theorem Short.girth [Fintype V] {g : ℕ} (hs : Short G g) (h : p.IsCycle) : g < p.length := by
  by_contra! hn
  have hi := hs p.support.toFinset ⟨v,List.mem_toFinset.mpr p.start_mem_support⟩
    ((cycle_size h).le.trans hn)
  rw [cycle_size h,← chord_count h] at hi
  omega

end Light

open Finset SimpleGraph
open scoped Classical
namespace Light

variable {V U : Type} {G : SimpleGraph V} {g r L : ℕ} {τ c : ℚ}

theorem Thin.pull (h : Thin G L τ c) (f : U ↪ V) : Thin (G.comap f) L τ c := by
  have h' : ThinTwo G ∅ L τ c c := by
    intro W F hf hl
    rw [add_assoc, ← mul_add, ← Nat.cast_add, bad_parts]
    exact h W F hf hl
  exact (h'.restrict f ∅ (by simp)).forget le_rfl

theorem Short.pull (h : Short G g) (f : U ↪ V) : Short (G.comap f) g := by
  intro W hw hn
  have hi := h (W.map f) hw.map ((card_map f).le.trans hn)
  rw [count_embed (G.comap f) f (fun _ _ => Iff.rfl),card_map] at hi
  exact hi

theorem Board.edges (H : Board r) : inducedEdgeCount H.G univ = r*H.right := by
  rw [H.parts.count,univ_inter,sum_congr rfl H.reg,sum_const,smul_eq_mul,mul_comm]
  rfl

/-- Chords can be made an arbitrarily small fraction of the length, with
arbitrarily high average degree and girth in the same graph. -/
theorem dense (D g : ℕ) {τ : ℚ} (ht : 0 < τ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), D*n < G.edgeSet.ncard ∧
      ∀ v, ∀ p : G.Walk v v, p.IsCycle → g < p.length ∧
        ({e : Sym2 (Fin n) | p.IsChord e}.ncard : ℚ) ≤ τ*p.length := by
  obtain ⟨N,hN⟩ := high_girth_boards (2*D+1) 2 1 g le_rfl ht
  obtain ⟨H,hc,hl,hgirth,hthin⟩ := hN (N+1) (by omega)
  let e := (Fintype.equivFin H.V).symm
  have he : univ.map e.toEmbedding = univ := by ext; simp
  refine ⟨Fintype.card H.V,H.G.comap e,?_,?_⟩
  · rw [← count_univ,← count_embed (G := H.G) (H.G.comap e) e.toEmbedding
      (fun _ _ => Iff.rfl), he,H.edges,← H.total,hc]
    rw [mul_one] at hl
    linarith only [Nat.mul_le_mul_left D hl,Nat.zero_le N]
  · intro v p hp
    exact ⟨(hgirth.pull e.toEmbedding).girth hp,(hthin.pull e.toEmbedding).cycle_bound hp⟩

end Light
