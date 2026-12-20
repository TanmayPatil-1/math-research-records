import FormalConjectures.ErdosProblems.«774»

-- Credit: @TanmayPatil-1
-- SPDX-License-Identifier: Apache-2.0

/-!
# Erdős 774. A finite union of dissociated sets

Tanmay Patil with OpenAI Codex, 20 December 2026.
AI-assisted research directed by the account holder. OpenAI Codex developed
the arguments and Lean formalization. Related manuscript and attribution:
https://github.com/TanmayPatil-1/math-research-records/tree/a488150c89ad36b5dbf9fe7884024a8b701fe0d9/records/erdos-774-dissociated

Earlier result. Conjectures.io records an affirmative Lean solution by
JenW1N, approved 15 December 2026. We learned of this earlier solution
after developing and assembling the argument below. No priority is claimed.
https://conjectures.io/problems/erdos774-erdos-774
https://www.erdosproblems.com/774

This file proves the original statement directly. It does not import a
reduction. The order is as follows.

* DissLift.partition reduces to two finite statements H1 and H2.
  A color stores a residue of a level and a word. Cancel any collision of
  subset sums. Choose the primary level maximizing the number of remaining
  terms at that level divided by two to the power of its index. A uniform
  palette for each finite part suffices by Rado selection.
* DissPart.complete_count proves H2 by counting words for a fixed profile.
  A histogram records signs and labels, relative to the input word on the
  primary level. Two words with the same record which agree off a dissociated
  subset of the singleton vertices must agree on that subset too. Compare
  subset sums one label at a time. Kraft bounds control the record costs.
* OddDegree.selection proves H1. It suffices to select labels so continuous
  greedy loads are small, and to feed the thresholded loads back as new
  inputs. BoxCycle.select and JointBox.target accomplish this successively.

The geometry here has a different proof from the manuscript. It is all
finite. Ordered simplicial chains over the field of two elements implement
a relative degree argument, including choice of complementary cycles and
antipodal coincidence. Many.win gives a full binary tree with a common
approximate output. Adaptive covariance decrements along the tree, with a
free completion at its leaves, give the concentration estimate in Many.waist.
The estimates use trigonometric polynomials and finite expectations.
A sparse vector is encoded by moments and decoded by finite minima and
maxima. A chain subdivision and a carried homotopy allow the mesh in these
coordinates to be chosen after the original cycle. A multiaffine rounding
argument converts a heavy fractional matching into a list detected by H2.

The final two lines of proof use the selection and counting theorems
to discharge both hypotheses, without a finiteness assumption on A.
-/

open Finset Function
open scoped Classical
noncomputable section

namespace DissLift

/-- A selection principle for arbitrary monotone families of primary groups.
It mentions neither subset sums nor dissociation. The finite geometric
argument below gives the selection, including deterministic rounding. -/
def H1 : Prop :=
  ∀ s : ℕ, 8 ≤ s →
  let b := s ^ 4
  ∀ F : Finset ℕ, F.Nonempty → ∃ k : ℕ,
  ∀ R : Fin (k + 1) → (Fin (k + 1) → Finset ℕ) → Finset ℕ → Prop,
  (∀ h S E, R h S E → E.Nonempty ∧ E ⊆ S h) →
  (∀ h S T E, (∀ i, S i ⊆ T i) → R h S E → R h T E) →
  (∀ (h : Fin (k + 1)) (S : Fin (k + 1) → Finset ℕ) (M : ℝ),
    0 < M → (∀ j, S j ⊆ F) →
    (∀ j, ((S j).card : ℝ) * 4 ^ j.val ≤ 16 * M * 4 ^ h.val) →
    ∃ bad : Finset (↥(S h) → Fin b → Bool),
      4 * bad.card ≤ Fintype.card (↥(S h) → Fin b → Bool) ∧
      ∀ (f : ℕ → Fin b → Bool) (m : ℕ) (B : Fin m → Finset ℕ)
        (c : Fin m → Fin b → Bool),
        (∀ a, R h S (B a)) →
        M ≤ 8 * (((S h).filter fun v =>
          (univ.filter fun a : Fin m => v ∈ B a).card = 1).card : ℝ) →
        (∑ a, ((B a).card : ℝ)) ≤ 128 * M →
        (∑ a, ∑ v ∈ B a,
          ((univ.filter fun l : Fin b => f v l ≠ c a l).card : ℝ))
          ≤ 524288 * (s : ℝ) ^ 3 * M →
        (fun v : ↥(S h) => f v.val) ∈ bad) →
  ∃ (u : ℕ → Fin (k + 1)) (f : ℕ → Fin b → Bool),
    ∀ h E, R h (fun j => F.filter (fun v => u v = j)) E →
    ∀ c : Fin b → Bool, ¬ (∀ v ∈ E, f v = c)

/-- A single-level counting estimate for signed relations, with all
availability sets fixed. The extraction hypothesis is only on the
primary set. The conclusion bounds a fraction of the labelings and
requires no partition or choice of levels. See Section 5. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ s : ℕ, 8 ≤ s ∧
  let b := s ^ 4
  ∀ k : ℕ,
  let R := fun (h : Fin (k + 1)) (S : Fin (k + 1) → Finset ℕ) (E : Finset ℕ) =>
    E.Nonempty ∧
    ∃ U W : Fin (k + 1) → Finset ℕ,
      E = U h ∪ W h ∧
      (∀ j, U j ⊆ S j ∧ W j ⊆ S j ∧ Disjoint (U j) (W j) ∧
        (U j ∪ W j).card * 2 ^ h.val ≤ E.card * 2 ^ j.val ∧
        ((U j ∪ W j).Nonempty → j.val % b = h.val % b)) ∧
      (∑ j, ∑ v ∈ U j, v) = ∑ j, ∑ v ∈ W j, v
  ∀ (h : Fin (k + 1)) (S : Fin (k + 1) → Finset ℕ) (M : ℝ),
    0 < M →
    (∀ j, ((S j).card : ℝ) * 4 ^ j.val ≤ 16 * M * 4 ^ h.val) →
    (∀ B ⊆ S h, ∃ D ⊆ B, δ * B.card ≤ (D.card : ℝ) ∧
      Set.IsDissociated (↑D : Set ℕ)) →
    ∃ bad : Finset (↥(S h) → Fin b → Bool),
      4 * bad.card ≤ Fintype.card (↥(S h) → Fin b → Bool) ∧
      ∀ (f : ℕ → Fin b → Bool) (m : ℕ) (B : Fin m → Finset ℕ)
        (c : Fin m → Fin b → Bool),
        (∀ a, R h S (B a)) →
        M ≤ 8 * (((S h).filter fun v =>
          (univ.filter fun a : Fin m => v ∈ B a).card = 1).card : ℝ) →
        (∑ a, ((B a).card : ℝ)) ≤ 128 * M →
        (∑ a, ∑ v ∈ B a,
          ((univ.filter fun l : Fin b => f v l ≠ c a l).card : ℝ))
          ≤ 524288 * (s : ℝ) ^ 3 * M →
        (fun v : ↥(S h) => f v.val) ∈ bad


/-- A finite palette can be fixed before applying Rado selection. -/
theorem pass_to_sets {ι : Type} [Finite ι] (A : Set ℕ)
    (hfinite : ∀ F : Finset ℕ, (↑F : Set ℕ) ⊆ A →
      ∃ f : ℕ → ι, ∀ i : ι, Set.IsDissociated {v | v ∈ F ∧ f v = i}) :
    ∃ T : Set (Set ℕ), (∀ S ∈ T, Set.IsDissociated S) ∧ T.Finite ∧ A = ⋃₀ T := by
  choose g hg using fun F : Finset ℕ =>
    hfinite (F.filter (· ∈ A)) (fun v hv => (mem_filter.mp hv).2)
  obtain ⟨f, hf⟩ := Finset.rado_selection (β := fun _ => ι) g
  refine ⟨Set.range fun i => {v | v ∈ A ∧ f v = i}, ?_, Set.finite_range _, ?_⟩
  · rintro S ⟨i, rfl⟩ X hX Y hY heq
    obtain ⟨T, hT, agree⟩ := hf (X ∪ Y)
    have sub : ∀ v ∈ X ∪ Y, v ∈ A ∧ f v = i := by
      intro v hv
      exact (mem_union.mp hv).elim (fun h => hX h) (fun h => hY h)
    have full : ∀ v ∈ X ∪ Y, v ∈ T.filter (· ∈ A) ∧ g T v = i := by
      intro v hv
      exact ⟨mem_filter.mpr ⟨hT hv, (sub v hv).1⟩,
        (agree v hv).symm.trans (sub v hv).2⟩
    exact hg T i (fun v hv => full v (mem_union_left _ hv))
      (fun v hv => full v (mem_union_right _ hv)) heq
  · ext v
    constructor
    · intro hv
      exact Set.mem_sUnion.mpr ⟨_, ⟨f v, rfl⟩, hv, rfl⟩
    · intro hv
      obtain ⟨S, ⟨i, rfl⟩, hs⟩ := Set.mem_sUnion.mp hv
      exact hs.1

/-- Cancellation leaves two disjoint sides, possibly with one side empty. -/
theorem cancel_collision (X Y : Finset ℕ) (hne : X ≠ Y)
    (heq : ∑ x ∈ X, x = ∑ y ∈ Y, y) :
    ∃ U W : Finset ℕ, U ⊆ X ∧ W ⊆ Y ∧ Disjoint U W ∧
        (U ∪ W).Nonempty ∧ (∑ u ∈ U, u) = ∑ w ∈ W, w := by
  refine ⟨X \ (X ∩ Y), Y \ (X ∩ Y), sdiff_subset, sdiff_subset,
    disjoint_left.mpr ?_, ?_, ?_⟩
  · intro x hu hw
    exact (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨(mem_sdiff.mp hu).1, (mem_sdiff.mp hw).1⟩)
  · by_contra h
    apply hne
    ext v
    constructor
    · intro hx
      by_contra hy
      exact h ⟨v, mem_union_left _ (mem_sdiff.mpr
        ⟨hx, fun hi => hy (mem_inter.mp hi).2⟩)⟩
    · intro hy
      by_contra hx
      exact h ⟨v, mem_union_right _ (mem_sdiff.mpr
        ⟨hy, fun hi => hx (mem_inter.mp hi).1⟩)⟩
  · exact Nat.add_right_cancel ((sum_sdiff (f := id) (inter_subset_left (s₁ := X)
      (s₂ := Y))).trans (heq.trans
        (sum_sdiff (f := id) (inter_subset_right (s₁ := X) (s₂ := Y))).symm))

/-- A dominant level with all comparisons stated over the naturals. -/
theorem dominant {k : ℕ} (E : Fin (k + 1) → Finset ℕ)
    (hne : ∃ j, (E j).Nonempty) :
    ∃ h, (E h).Nonempty ∧
      ∀ j, (E j).card * 2 ^ h.val ≤ (E h).card * 2 ^ j.val := by
  obtain ⟨h, _, hh⟩ := exists_max_image univ
    (fun j => ((E j).card : ℝ) / 2 ^ j.val) univ_nonempty
  have bound (j : Fin (k + 1)) :
      (E j).card * 2 ^ h.val ≤ (E h).card * 2 ^ j.val := by
    have hle := (div_le_div_iff₀ (by positivity : (0:ℝ) < 2 ^ j.val)
      (by positivity : (0:ℝ) < 2 ^ h.val)).mp (hh j (mem_univ _))
    exact_mod_cast hle
  refine ⟨h, card_pos.mp ?_, bound⟩
  obtain ⟨j, hj⟩ := hne
  have hpos := card_pos.mpr hj
  by_contra! hz
  have hb := bound j
  rw [Nat.eq_zero_of_le_zero hz, zero_mul] at hb
  exact (not_le_of_gt (by positivity)) hb

theorem partition : H1 → H2 → ∀ A : Set ℕ, A.IsProportionatelyDissociated →
    ∃ T : Set (Set ℕ), (∀ S ∈ T, S.IsDissociated) ∧ T.Finite ∧ A = ⋃₀ T := by
  intro select count A hA
  obtain ⟨δ, hδ, extA⟩ := hA
  obtain ⟨s, hs, bound⟩ := count δ hδ
  let b := s ^ 4
  have hb : 0 < b := Nat.pow_pos (by omega : 0 < s)
  apply pass_to_sets (ι := Fin b × (Fin b → Bool)) A
  intro F hF
  by_cases ne : F.Nonempty
  case neg =>
    refine ⟨fun _ => (⟨0, hb⟩, fun _ => false), ?_⟩
    intro i X hX Y hY _
    exact (eq_empty_of_forall_notMem (fun v hv => ne ⟨v, (hX hv).1⟩)).trans
      (eq_empty_of_forall_notMem (fun v hv => ne ⟨v, (hY hv).1⟩)).symm
  obtain ⟨k, chooseLayers⟩ := select s hs F ne
  let R := fun (h : Fin (k + 1)) (S : Fin (k + 1) → Finset ℕ) (E : Finset ℕ) =>
    E.Nonempty ∧
    ∃ U W : Fin (k + 1) → Finset ℕ,
      E = U h ∪ W h ∧
      (∀ j, U j ⊆ S j ∧ W j ⊆ S j ∧ Disjoint (U j) (W j) ∧
        (U j ∪ W j).card * 2 ^ h.val ≤ E.card * 2 ^ j.val ∧
        ((U j ∪ W j).Nonempty → j.val % b = h.val % b)) ∧
      (∑ j, ∑ v ∈ U j, v) = ∑ j, ∑ v ∈ W j, v
  have support : ∀ h S E, R h S E → E.Nonempty ∧ E ⊆ S h := by
    rintro h S E ⟨ha, U, W, e, incl, _⟩
    exact ⟨ha, e.symm ▸ union_subset (incl h).1 (incl h).2.1⟩
  have grow : ∀ h S T E, (∀ i, S i ⊆ T i) → R h S E → R h T E := by
    rintro h S T E sub ⟨ha, U, W, e, incl, eq⟩
    refine ⟨ha, U, W, e, ?_, eq⟩
    intro j
    exact ⟨(incl j).1.trans (sub j), (incl j).2.1.trans (sub j), (incl j).2.2⟩
  obtain ⟨u, f, good⟩ := chooseLayers R support grow (by
    intro h S M hM sub size
    apply bound k h S M hM size
    intro B hB
    exact extA B (fun _ hv => hF (sub h (hB hv))))
  let color (v : ℕ) : Fin b × (Fin b → Bool) :=
    (⟨(u v).val % b, Nat.mod_lt _ hb⟩, f v)
  refine ⟨color, ?_⟩
  intro i X hX Y hY heq
  by_contra hne
  obtain ⟨U, W, sU, sW, disj, nonempty, equal⟩ := cancel_collision X Y hne heq
  let P (j : Fin (k + 1)) := U.filter fun v => u v = j
  let N (j : Fin (k + 1)) := W.filter fun v => u v = j
  let E (j : Fin (k + 1)) := P j ∪ N j
  have info (j) (v : ℕ) (hv : v ∈ E j) : v ∈ F ∧ u v = j ∧ color v = i := by
    rcases mem_union.mp hv with h | h
    · obtain ⟨hv', lev⟩ := mem_filter.mp h
      exact ⟨(hX (sU hv')).1, lev, (hX (sU hv')).2⟩
    · obtain ⟨hv', lev⟩ := mem_filter.mp h
      exact ⟨(hY (sW hv')).1, lev, (hY (sW hv')).2⟩
  have live : ∃ j, (E j).Nonempty := by
    obtain ⟨v, hv⟩ := nonempty
    refine ⟨u v, v, ?_⟩
    rcases mem_union.mp hv with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨h, rfl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h, rfl⟩)
  obtain ⟨h, alive, dom⟩ := dominant E live
  have residue (j) (hj : (E j).Nonempty) : j.val % b = i.1.val := by
    obtain ⟨v, hv⟩ := hj
    obtain ⟨_, lev, col⟩ := info j v hv
    rw [← lev, ← col]
  apply good h (E h) _ i.2 (fun v hv => congrArg Prod.snd (info h v hv).2.2)
  refine ⟨alive, P, N, rfl, ?_, ?_⟩
  · intro j
    have incl : E j ⊆ F.filter (fun v => u v = j) :=
      fun v hv => mem_filter.mpr ⟨(info j v hv).1, (info j v hv).2.1⟩
    exact ⟨subset_union_left.trans incl, subset_union_right.trans incl,
      disj.mono (filter_subset _ _) (filter_subset _ _), dom j,
      fun hj => (residue j hj).trans (residue h alive).symm⟩
  · exact (sum_fiberwise U u id).trans (equal.trans (sum_fiberwise W u id).symm)

end DissLift

/- Partial Kraft sums and the cost of a fiber. -/

namespace DissPart

/-- A code may have a countable or even larger alphabet.
Only the partial sums on finite sets of words will be needed. -/
def Kraft {α : Type} (cost : α → ℝ) : Prop :=
  ∀ F : Finset α, ∑ a ∈ F, Real.exp (-cost a) ≤ 1

theorem kraft_pi {ι : Type} [Fintype ι] {A : ι → Type}
    (c : ∀ i, A i → ℝ) (hc : ∀ i, Kraft (c i)) :
    Kraft (fun x : ∀ i, A i => ∑ i, c i (x i)) := by
  intro F
  let t := fun i => F.image (fun x => x i)
  have sub : F ⊆ Fintype.piFinset t := fun x hx =>
    Fintype.mem_piFinset.mpr (fun i => mem_image_of_mem (fun y => y i) hx)
  calc
    ∑ x ∈ F, Real.exp (-(∑ i, c i (x i))) =
        ∑ x ∈ F, ∏ i, Real.exp (-c i (x i)) := by
          apply sum_congr rfl
          intro x _
          rw [← Real.exp_sum, sum_neg_distrib]
    _ ≤ ∑ x ∈ Fintype.piFinset t, ∏ i, Real.exp (-c i (x i)) :=
        sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => prod_nonneg
          (fun i _ => (Real.exp_pos _).le))
    _ = ∏ i, ∑ a ∈ t i, Real.exp (-c i a) :=
        (prod_univ_sum t (fun i a => Real.exp (-c i a))).symm
    _ ≤ 1 := prod_le_one (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le)
        (fun i _ => hc i (t i))

theorem kraft_count {a b : ℝ} (h : Real.exp (-a) + Real.exp (-b) ≤ 1) :
    Kraft (fun n : ℕ => b + (n : ℝ)*a) := by
  intro F
  obtain ⟨n, hn⟩ := exists_nat_subset_range F
  calc
    ∑ m ∈ F, Real.exp (-(b + (m : ℝ)*a))
        ≤ ∑ m ∈ range n, Real.exp (-(b + (m : ℝ)*a)) :=
            sum_le_sum_of_subset_of_nonneg hn (fun _ _ _ => (Real.exp_pos _).le)
    _ = (∑ m ∈ range n, Real.exp (-a) ^ m) * Real.exp (-b) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro m _
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
    _ ≤ (∑ m ∈ range n, Real.exp (-a) ^ m) * (1 - Real.exp (-a)) :=
        mul_le_mul_of_nonneg_left (by linarith)
          (sum_nonneg fun m _ => pow_nonneg (Real.exp_pos _).le _)
    _ = 1 - Real.exp (-a) ^ n := geom_sum_mul_neg _ _
    _ ≤ 1 := sub_le_self _ (pow_nonneg (Real.exp_pos _).le _)

theorem exp_two_le_one {a : ℝ} (ha : 1 ≤ a) :
    Real.exp (-a) + Real.exp (-(2 * Real.exp (-a))) ≤ 1 := by
  let p := Real.exp (-a)
  have hp : 0 ≤ p := (Real.exp_pos _).le
  have hq : p ≤ 1/2 := by
    unfold p
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp a])
  have hh : Real.exp (-(2*p)) ≤ 1/(1+2*p) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (2*p)])
  have hw : 1/(1+2*p) ≤ 1-p := by
    apply (div_le_iff₀ (by positivity : 0 < 1+2*p)).mpr
    nlinarith
  change p + Real.exp (-(2*p)) ≤ 1
  linarith

end DissPart

namespace DissPart

theorem exp_half_le_two : Real.exp (1/2) ≤ 2 :=
  (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).trans (by norm_num)

theorem two_le_exp_one : (2:ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp 1]

theorem exp_small_mul (a : ℝ) (n : ℕ) (h : (n : ℝ) ≤ a) :
    Real.exp (-a) * 2 ^ n ≤ 1 := by
  have hd : (2:ℝ)^n ≤ Real.exp a := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) two_le_exp_one n
    rw [← Real.exp_nat_mul, mul_one] at hh
    exact hh.trans (Real.exp_le_exp.mpr h)
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
  exact hd

theorem exp_bound_of_bits {d b : ℕ} {L : ℝ} (h : 2*L ≤ (d:ℝ)*b/2) (hl : 2 ≤ L) :
    4 * Real.exp L ≤ ((2:ℝ)^b)^d := by
  calc
    _ ≤ Real.exp 2 * Real.exp L := by
      have a := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) two_le_exp_one 2
      have sk : (4:ℝ) ≤ Real.exp 2 := by
        rw [← Real.exp_nat_mul] at a
        norm_num at a
        exact a
      exact mul_le_mul_of_nonneg_right sk (Real.exp_pos _).le
    _ = Real.exp (2+L) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (↑(b*d)*(1/2)) := by
      rw [Real.exp_le_exp, Nat.cast_mul]
      nlinarith
    _ = Real.exp (1/2) ^ (b*d) := Real.exp_nat_mul _ _
    _ ≤ 2^(b*d) := pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two _
    _ = _ := pow_mul 2 b d

/-- One code suffices per bad coloring. Small weight fibers give a global count. -/
theorem charge_codes {α β : Type} {W : β → ℝ} (H : Kraft W)
    (S : Finset α) (encode : α → β) (cap : ℝ)
    (hcost : ∀ a ∈ S, W (encode a) ≤ cap)
    {N : ℝ} (hn : 0 ≤ N)
    (hfiber : ∀ a ∈ S, 4 * Real.exp cap *
      ((S.filter (fun y => encode y = encode a)).card : ℝ) ≤ N) :
    4 * (S.card : ℝ) ≤ N := by
  let t := S.image encode
  have hh (w : β) (hw : w ∈ t) :
      4 * ((S.filter (fun y => encode y = w)).card : ℝ) ≤ Real.exp (-W w) * N := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg (hcost a ha))) hn)
    rw [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)]
    linarith only [hfiber a ha]
  have e : ∑ w ∈ t, ((S.filter fun y => encode y = w).card : ℝ) = (S.card : ℝ) := by
    simpa using (sum_fiberwise_of_maps_to (g := encode) (s := S) (t := t)
      (fun y hy => mem_image_of_mem encode hy) (fun _ => (1:ℝ)))
  rw [← e, mul_sum]
  exact (sum_le_sum hh).trans (by
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right (H t) hn).trans_eq (one_mul _))

theorem fiber_projection {V : Type} [Fintype V] {b : ℕ} (X : Finset V)
    (T : Finset (V → Fin b → Bool))
    (inj : ∀ f ∈ T, ∀ g ∈ T, (∀ v ∉ X, f v = g v) → f = g) :
    T.card * (2^b)^X.card ≤ Fintype.card (V → Fin b → Bool) := by
  let proj : (V → Fin b → Bool) → (↥(univ \ X : Finset V) → Fin b → Bool) :=
    fun f v => f v.val
  have P : Set.InjOn proj (T : Set (V → Fin b → Bool)) := by
    intro f hf g hg eq
    exact inj f hf g hg fun v hv => congrFun eq ⟨v, mem_sdiff.mpr ⟨mem_univ _, hv⟩⟩
  have U := card_le_card_of_injOn (s := T) (t := univ) proj
    (fun _ _ => mem_univ _) P
  have e : (univ \ X : Finset V).card + X.card = Fintype.card V := by
    simpa using (card_sdiff_add_card_eq_card (subset_univ X))
  have u : T.card ≤ (2^b)^(univ \ X : Finset V).card := by
    simpa [card_sdiff_of_subset (subset_univ X)] using U
  apply le_trans (Nat.mul_le_mul_right _ u)
  rw [← pow_add, e]
  simp

end DissPart

/- Mask costs, prices at other levels and a summable tail. -/

namespace DissPart

abbrev Label (b : ℕ) := Fin b → Bool

def flipBits {b : ℕ} (x y : Label b) : Label b := fun i => decide (x i ≠ y i)

theorem unflip {b : ℕ} (x y : Label b) : flipBits x (flipBits x y) = y := by
  funext i
  simp only [flipBits]
  exact (show ∀ a b : Bool, decide (a ≠ decide (a ≠ b)) = b from by decide) (x i) (y i)

theorem flip_swap {b : ℕ} (x y : Label b) : flipBits x y = flipBits y x := by
  funext i
  simp only [flipBits, ne_comm]

theorem flip_cancel {b : ℕ} (x y z : Label b)
    (h : flipBits x z = flipBits y z) : x = y := by
  rw [flip_swap x z, flip_swap y z] at h
  exact (unflip z x).symm.trans ((congrArg (flipBits z) h).trans (unflip z y))

def bitPrice {b : ℕ} (t : ℝ) (x : Label b) :=
  1 + (b : ℝ) * Real.exp (-t) + ∑ i, if x i then t else 0

theorem bitPrice_formula {b : ℕ} (t : ℝ) (x y : Label b) :
    bitPrice t (flipBits x y) =
    1 + b * Real.exp (-t) + ((univ.filter fun i => x i ≠ y i).card : ℝ) * t := by
  simp only [bitPrice, flipBits, decide_eq_true_eq, ← sum_filter, sum_const, nsmul_eq_mul]

theorem bitPrice_one {b : ℕ} {t : ℝ} (ht : 0 ≤ t) (x : Label b) :
    1 ≤ bitPrice t x := by
  have H : 0 ≤ ∑ i, if x i then t else (0:ℝ) := by
    apply sum_nonneg
    intro i _
    split <;> first | exact ht | exact le_rfl
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) H

theorem bitPrice_sum (b : ℕ) (t : ℝ) :
    (∑ x : Label b, Real.exp (-bitPrice t x)) ≤ 1 := by
  let w : Bool → ℝ := fun i => if i then t else 0
  have e : ∑ x : Label b, ∏ i, Real.exp (-w (x i)) = (1 + Real.exp (-t)) ^ b := by
    rw [← Fintype.prod_sum (fun (_ : Fin b) (a : Bool) => Real.exp (-w a))]
    simp [w, add_comm]
  calc
    ∑ x : Label b, Real.exp (-bitPrice t x) =
        Real.exp (-(1+b*Real.exp (-t))) * (1 + Real.exp (-t)) ^ b := by
      rw [← e, mul_sum]
      apply sum_congr rfl
      intro x _
      rw [← Real.exp_sum, ← Real.exp_add, sum_neg_distrib, ← neg_add]
      rfl
    _ ≤ Real.exp (-(1+b*Real.exp (-t))) * Real.exp (Real.exp (-t)) ^ b := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply pow_le_pow_left₀ (by positivity)
      simpa [add_comm] using Real.add_one_le_exp (Real.exp (-t))
    _ ≤ 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
      linarith

def overhead (a : ℝ) : ℝ := 2 * Real.exp (-a)

theorem bit_overhead (b : ℕ) (t : ℝ) :
    (∑ x : Label b, overhead (bitPrice t x)) ≤ 2 := by
  unfold overhead
  rw [← mul_sum]
  linarith [bitPrice_sum b t]

end DissPart

namespace DissPart

def spend (u : ℕ) : ℝ := (u + 1 : ℝ) / 2 ^ u

theorem spend_pos (u : ℕ) : 0 < spend u := by unfold spend; positivity

theorem spend_sum (s : Finset ℕ) : ∑ u ∈ s, spend u ≤ 4 := by
  have telescopes (n : ℕ) :
      ∑ u ∈ range n, spend u = 4 - (2 * (n:ℝ) + 4) / 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, ih, spend, Nat.cast_succ, pow_succ]
      field_simp
      ring
  obtain ⟨n, sub⟩ := exists_nat_subset_range s
  apply (sum_le_sum_of_subset_of_nonneg sub (fun u _ _ => (spend_pos u).le)).trans
  rw [telescopes]
  exact sub_le_self _ (by positivity)

theorem spend_all {k : ℕ} (h : Fin (k+1)) :
    (∑ j : Fin (k+1), spend (Nat.dist j.val h.val)) ≤ 8 := by
  let a (j : Fin (k+1)) := j.val ≤ h.val
  let d (j : Fin (k+1)) := Nat.dist j.val h.val
  have step (t : Finset (Fin (k+1))) (inj : Set.InjOn d t) :
      ∑ j ∈ t, spend (d j) ≤ 4 := by
    simpa only [sum_image inj] using spend_sum (t.image d)
  have lower := step (univ.filter a) (by
    intro i hi j hj eq
    have ha : i.val ≤ h.val := (mem_filter.mp hi).2
    have hb : j.val ≤ h.val := (mem_filter.mp hj).2
    unfold d Nat.dist at eq
    exact Fin.ext (by omega))
  have upper := step (univ.filter fun j => ¬ a j) (by
    intro i hi j hj eq
    have ha : ¬ i.val ≤ h.val := (mem_filter.mp hi).2
    have hb : ¬ j.val ≤ h.val := (mem_filter.mp hj).2
    unfold d Nat.dist at eq
    exact Fin.ext (by omega))
  rw [← sum_filter_add_sum_filter_not univ a]
  exact (add_le_add lower upper).trans (by norm_num)

theorem level_gap {j h b : ℕ} (hne : j ≠ h) (hm : j % b = h % b) :
    b ≤ Nat.dist j h := by
  rcases lt_or_gt_of_ne hne with low | high
  · rw [Nat.dist_eq_sub_of_le low.le]
    exact Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' low.le).mp hm)
  · rw [Nat.dist_eq_sub_of_le_right high.le]
    exact Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' high.le).mp hm.symm)

def highPrice (b u : ℕ) : ℝ := 6 * (1 + (b:ℝ) + u)

theorem highPrice_one (b u : ℕ) : 1 ≤ highPrice b u := by
  unfold highPrice
  linarith [Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) u]

theorem highPrice_le {b u : ℕ} (h : b ≤ u) :
    highPrice b u ≤ 18 * ((u:ℝ) + 1) := by
  unfold highPrice
  linarith [show (b:ℝ) ≤ u by exact_mod_cast h, Nat.cast_nonneg (α := ℝ) u]

theorem lowPrice_bound (b u : ℕ) :
    2 * Real.exp (-highPrice b u) * (2:ℝ) ^ b * 4 ^ u * 2 ^ u ≤ 1 := by
  have h := exp_small_mul (highPrice b u) (b + u + u + u + 1) (by
    unfold highPrice
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) u])
  simp only [pow_add, pow_one] at h
  rw [show (4:ℝ) ^ u = (2:ℝ) ^ u * 2 ^ u by rw [← mul_pow]; norm_num]
  linarith only [h]

end DissPart

namespace DissPart

/-- The lower levels have many bins but few entries. The upper levels
at distance at least b have few bins but may have many entries. -/
def swapFees (j h b : ℕ) : Prop := h < j ∧ b ≤ Nat.dist j h

def startFee (j h b : ℕ) : ℝ :=
  let L := highPrice b (Nat.dist j h)
  if swapFees j h b then L else overhead L

def itemFee (j h b : ℕ) : ℝ :=
  let L := highPrice b (Nat.dist j h)
  if swapFees j h b then overhead L else L

theorem kraft_fees (j h b : ℕ) :
    Real.exp (-itemFee j h b) + Real.exp (-startFee j h b) ≤ 1 := by
  unfold itemFee startFee
  by_cases h' : swapFees j h b
  · simp only [if_pos h']
    rw [add_comm]
    exact exp_two_le_one (highPrice_one _ _)
  · simp only [if_neg h']
    exact exp_two_le_one (highPrice_one _ _)

theorem shrink_slots {j h : ℕ} {V M : ℝ} (size : V * 4 ^ j ≤ 16 * M * 4 ^ h)
    (lo : j ≤ h) : V ≤ 16 * M * 4 ^ Nat.dist j h := by
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (4:ℝ)^j)).mp
  rw [mul_assoc, ← pow_add, Nat.dist_eq_sub_of_le lo, Nat.sub_add_cancel lo]
  exact size

theorem grow_slots {j h : ℕ} {V M : ℝ} (size : V * 4 ^ j ≤ 16 * M * 4 ^ h)
    (hi : h ≤ j) : V * 4 ^ Nat.dist j h ≤ 16 * M := by
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (4:ℝ)^h)).mp
  rw [mul_assoc, ← pow_add, Nat.dist_eq_sub_of_le_right hi, Nat.sub_add_cancel hi]
  exact size

theorem slot_control {j h : ℕ} {V M : ℝ} (hm : 0 ≤ M)
    (size : V * 4 ^ j ≤ 16 * M * 4 ^ h) : V ≤ 16 * M * 4 ^ Nat.dist j h := by
  rcases le_total j h with lo | hi
  · exact shrink_slots size lo
  have p : (1:ℝ) ≤ 4 ^ Nat.dist j h := one_le_pow₀ (by norm_num)
  calc
    _ ≤ 16 * M := by
      apply (mul_le_mul_iff_left₀ (by positivity : 0 < (4:ℝ)^(Nat.dist j h))).mp
      exact (grow_slots size hi).trans (le_mul_of_one_le_right (by positivity) p)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) p

theorem shrink_entries {j h : ℕ} {R M : ℝ} (cnt : R * 2 ^ h ≤ 128 * M * 2 ^ j)
    (lo : j ≤ h) : R * 2 ^ Nat.dist j h ≤ 128 * M := by
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (2:ℝ)^j)).mp
  rw [mul_assoc, ← pow_add, Nat.dist_eq_sub_of_le lo, Nat.sub_add_cancel lo]
  exact cnt

theorem grow_entries {j h : ℕ} {R M : ℝ} (cnt : R * 2 ^ h ≤ 128 * M * 2 ^ j)
    (hi : h ≤ j) : R ≤ 128 * M * 2 ^ Nat.dist j h := by
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (2:ℝ)^h)).mp
  rw [mul_assoc, ← pow_add, Nat.dist_eq_sub_of_le_right hi, Nat.sub_add_cancel hi]
  exact cnt

end DissPart

namespace DissPart

theorem fee_slots_small {V M : ℝ} {b u : ℕ} (hm : 0 ≤ M)
    (size : V ≤ 16 * M * 4 ^ u) :
    2 * V * (2:ℝ) ^ b * overhead (highPrice b u) ≤ 32 * M * spend u := by
  have h := lowPrice_bound b u
  unfold overhead spend
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^u)).mpr
  have pos := Real.exp_pos (-highPrice b u)
  calc
    _ ≤ 2 * (16 * M * 4 ^ u) * (2:ℝ)^b * (2 * Real.exp (-highPrice b u)) * 2^u := by
      gcongr
    _ = 32 * M * (2 * Real.exp (-highPrice b u) * 2 ^ b * 4 ^ u * 2 ^ u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.trans (le_add_of_nonneg_left (by positivity)))
      (by positivity)

theorem fee_items_large {R M : ℝ} {b u : ℕ} (hm : 0 ≤ M)
    (cnt : R * 2 ^ u ≤ 128 * M) (far : b ≤ u) :
    R * highPrice b u ≤ 2304 * M * spend u := by
  unfold spend
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (2:ℝ)^u)]
  calc
    _ = R * 2 ^ u * highPrice b u := by ring
    _ ≤ 128 * M * (18 * ((u:ℝ) + 1)) :=
      mul_le_mul cnt (highPrice_le far) (by linarith [highPrice_one b u]) (by positivity)
    _ = _ := by ring

theorem fee_slots_large {V M : ℝ} {b u : ℕ} (hv : 0 ≤ V)
    (size : V * 4 ^ u ≤ 16 * M) (far : b ≤ u) :
    2 * V * (2:ℝ) ^ b * highPrice b u ≤ 576 * M * spend u := by
  unfold spend
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (2:ℝ)^u)]
  have p : (2:ℝ) ^ b ≤ 2 ^ u := pow_le_pow_right₀ (by norm_num) far
  have pair : (2:ℝ) ^ u * 2 ^ u = 4 ^ u := by rw [← mul_pow]; norm_num
  calc
    _ ≤ 2 * V * (2:ℝ)^u * (18 * ((u:ℝ)+1)) * 2 ^ u := by
      gcongr
      · linarith [highPrice_one b u]
      · exact highPrice_le far
    _ = 2 * (V * 4 ^ u) * (18 * ((u:ℝ)+1)) := by rw [← pair]; ring
    _ ≤ 2 * (16 * M) * (18 * ((u:ℝ)+1)) := by gcongr
    _ = _ := by ring

theorem fee_items_small {R M : ℝ} {b u : ℕ} (hm : 0 ≤ M)
    (cnt : R ≤ 128 * M * 2 ^ u) :
    R * overhead (highPrice b u) ≤ 128 * M * spend u := by
  have hh : 2 * Real.exp (-highPrice b u) * 2 ^ u * 2 ^ u ≤ 1 := by
    apply le_trans _ (lowPrice_bound b u)
    have p : (1:ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
    have q : (2:ℝ) ^ u ≤ 4 ^ u := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hz : 2 * Real.exp (-highPrice b u) ≤ 2 * Real.exp (-highPrice b u) * 2 ^ b :=
      le_mul_of_one_le_right (by positivity) p
    exact mul_le_mul_of_nonneg_right (mul_le_mul hz q (by positivity) (by positivity))
      (by positivity)
  unfold overhead spend
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (2:ℝ)^u)]
  calc
    _ ≤ 128 * M * 2 ^ u * (2 * Real.exp (-highPrice b u)) * 2 ^ u := by gcongr
    _ = 128 * M * (2 * Real.exp (-highPrice b u) * 2 ^ u * 2 ^ u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hh.trans (le_add_of_nonneg_left (by positivity)))
      (by positivity)

theorem fee_side {j h b : ℕ} {V R M : ℝ} (hm : 0 ≤ M) (hv : 0 ≤ V) (hr : 0 ≤ R)
    (size : V * 4 ^ j ≤ 16 * M * 4 ^ h) (cnt : R * 2 ^ h ≤ 128 * M * 2 ^ j)
    (hne : j ≠ h) (res : 0 < R → j % b = h % b) :
    2 * V * (2:ℝ)^b * startFee j h b + R * itemFee j h b ≤
    4096 * M * spend (Nat.dist j h) := by
  have pp := mul_nonneg hm (spend_pos (Nat.dist j h)).le
  unfold startFee itemFee
  by_cases swap : swapFees j h b
  · simp only [if_pos swap]
    have a := fee_slots_large hv (grow_slots size swap.1.le) swap.2
    have c := fee_items_small (b := b) hm (grow_entries cnt swap.1.le)
    linarith only [pp, a, c]
  · simp only [if_neg swap]
    have a := fee_slots_small (b := b) hm (slot_control hm size)
    rcases hr.eq_or_lt with rfl | pos
    · linarith only [pp, a]
    have far := level_gap hne (res pos)
    have low : j ≤ h := le_of_not_gt fun hh => swap ⟨hh, far⟩
    have c := fee_items_large hm (shrink_entries cnt low) far
    linarith only [pp, a, c]

end DissPart

namespace DissPart

def totalBill (s : ℕ) (t M : ℝ) :=
  65536 * M + 128 * M * (s:ℝ)^4 * Real.exp (-t) + 524288 * t * (s:ℝ)^3 * M

def allowance (s : ℕ) (δ M : ℝ) := δ * (s:ℝ)^4 * M / 32

/-- The parameters are chosen before the sets, number of levels or list length. -/
theorem choose_prices (δ : ℝ) (hd : 0 < δ) :
    ∃ (s : ℕ) (t : ℝ), 8 ≤ s ∧ 0 ≤ t ∧
      (∀ M : ℝ, 0 ≤ M → totalBill s t M ≤ allowance s δ M) ∧
      (∀ M : ℝ, 1 ≤ 16*M → 2 ≤ allowance s δ M) := by
  let t := 8192 / δ
  have ht : 0 < t := by unfold t; positivity
  have ht' : 8192 ≤ δ * Real.exp t := by
    have e : 8192 = δ * t := by unfold t; field_simp
    calc
      _ = _ := e
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp t]) hd.le
  have ht'' : 8192 * Real.exp (-t) ≤ δ := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact ht'
  obtain ⟨s, hs⟩ := exists_nat_gt (8 + 268435456 * (t + 1) / δ)
  have big : (8:ℝ) ≤ s :=
    (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 268435456 * (t + 1) / δ)).trans hs.le
  have h1 : (1:ℝ) ≤ (s:ℝ)^3 := one_le_pow₀ (by linarith)
  have h2 : 268435456 * (t + 1) ≤ (s:ℝ)*δ :=
    (div_le_iff₀ hd).mp (by linarith only [hs])
  have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (s:ℝ)^3)
  have h4 : 65536 + 524288 * t * (s:ℝ)^3 ≤ δ * (s:ℝ)^4 / 64 := by
    linarith only [h3, h1, mul_nonneg ht.le (by positivity : 0 ≤ (s:ℝ)^3)]
  have h5 : 1024 ≤ δ * (s:ℝ)^4 := by
    linarith only [h4, mul_nonneg ht.le (by positivity : 0 ≤ (s:ℝ)^3)]
  refine ⟨s, t, by exact_mod_cast big, ht.le, ?_, ?_⟩
  · intro M hm
    unfold totalBill allowance
    linarith only [mul_le_mul_of_nonneg_right h4 hm,
      mul_le_mul_of_nonneg_right ht'' (by positivity : 0 ≤ M * (s:ℝ)^4)]
  · intro M hm
    unfold allowance
    have pos : 0 ≤ M := by linarith
    linarith only [mul_le_mul_of_nonneg_right h5 pos, hm]

theorem room_in_bits {d b s : ℕ} {δ M : ℝ}
    (eb : b = s^4) (h : δ*M ≤ 8*(d:ℝ)) (hh : 2 ≤ allowance s δ M) :
    4 * Real.exp (allowance s δ M) ≤ ((2:ℝ)^b)^d := by
  apply exp_bound_of_bits _ hh
  rw [eb, Nat.cast_pow]
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (s:ℝ)^4)]

end DissPart

/- What is recorded and what can be recovered. -/

namespace DissPart

abbrev Lv (k : ℕ) := Fin (k+1)

/-- A chosen list of equalities of subset sums. Each side is sorted by level. -/
structure Batch (k b : ℕ) where
  m : ℕ
  c : Fin m → Label b
  U : Fin m → Lv k → Finset ℕ
  W : Fin m → Lv k → Finset ℕ

variable {k b : ℕ}

def Batch.edge (P : Batch k b) (a : Fin P.m) (j : Lv k) : Finset ℕ := P.U a j ∪ P.W a j

def Batch.side (P : Batch k b) (a : Fin P.m) (j : Lv k) (σ : Bool) : Finset ℕ :=
  if σ then P.U a j else P.W a j

structure Valid (P : Batch k b) (h : Lv k) (S : Lv k → Finset ℕ) : Prop where
  sub : ∀ a j, P.edge a j ⊆ S j
  disj : ∀ a j, Disjoint (P.U a j) (P.W a j)
  dominant : ∀ a j, (P.edge a j).card * 2 ^ h.val ≤ (P.edge a h).card * 2 ^ j.val
  residue : ∀ a j, (P.edge a j).Nonempty → j.val % b = h.val % b
  balanced : ∀ a, (∑ j, ∑ v ∈ P.U a j, v) = ∑ j, ∑ v ∈ P.W a j, v

theorem Valid.side_sub {P : Batch k b} {h : Lv k} {S : Lv k → Finset ℕ}
    (H : Valid P h S) (a : Fin P.m) (j : Lv k) (σ : Bool) : P.side a j σ ⊆ S j := by
  apply Subset.trans _ (H.sub a j)
  cases σ
  · exact subset_union_right
  · exact subset_union_left

/-- The mask is stored only at the distinguished level. Elsewhere we store
a label directly, which makes the secondary rows independent of the input bits. -/
def key (h j : Lv k) (x : ℕ → Label b) (v : ℕ) (r : Label b) :=
  if j = h then flipBits (x v) r else r

theorem key_inj (h j : Lv k) (x : ℕ → Label b) (v : ℕ) :
    Injective (key h j x v) := by
  intro r s eq
  by_cases hj : j = h
  · simp only [key, if_pos hj] at eq
    exact (unflip (x v) r).symm.trans ((congrArg (flipBits (x v)) eq).trans (unflip (x v) s))
  · simpa only [key, if_neg hj] using eq

abbrev Code (S : Lv k → Finset ℕ) (b : ℕ) :=
  (j : Lv k) → ↥(S j) → Bool → Label b → ℕ

def row (P : Batch k b) (h : Lv k) (x : ℕ → Label b)
    (j : Lv k) (v : ℕ) (σ : Bool) (r : Label b) : ℕ :=
  (univ.filter fun a : Fin P.m => v ∈ P.side a j σ ∧ key h j x v (P.c a) = r).card

def encode (P : Batch k b) (h : Lv k) (S : Lv k → Finset ℕ)
    (x : ℕ → Label b) : Code S b := fun j v => row P h x j v.val

def EqualRows (P Q : Batch k b) (h : Lv k) (S : Lv k → Finset ℕ)
    (x y : ℕ → Label b) : Prop :=
  ∀ j, ∀ v ∈ S j, row P h x j v = row Q h y j v

theorem equal_rows {P Q : Batch k b} {h : Lv k} {S : Lv k → Finset ℕ}
    {x y : ℕ → Label b} (e : encode P h S x = encode Q h S y) : EqualRows P Q h S x y :=
  fun j v hv => congrFun (congrFun e j) ⟨v,hv⟩

def Batch.single (P : Batch k b) (h : Lv k) (v : ℕ) : Prop :=
  (univ.filter fun a : Fin P.m => v ∈ P.edge a h).card = 1

def Batch.singles (P : Batch k b) (h : Lv k) (S : Lv k → Finset ℕ) : Finset ℕ :=
  (S h).filter (P.single h)

def Batch.volume (P : Batch k b) (j : Lv k) : ℝ :=
  ∑ a, ((P.edge a j).card : ℝ)

def Batch.errors (P : Batch k b) (h : Lv k) (x : ℕ → Label b) : ℝ :=
  ∑ a, ∑ v ∈ P.edge a h, ((univ.filter fun l : Fin b => x v l ≠ P.c a l).card : ℝ)

end DissPart

namespace DissPart

variable {k b : ℕ}

/-- Use a proposed common label to read a row back, one sign at a time. -/
def readCount (P : Batch k b) (h : Lv k) (x : ℕ → Label b)
    (j : Lv k) (v : ℕ) (σ : Bool) (r : Label b) :=
  row P h x j v σ (key h j x v r)

theorem readCount_eq (P : Batch k b) (h : Lv k) (x : ℕ → Label b)
    (j : Lv k) (v : ℕ) (σ : Bool) (r : Label b) :
    readCount P h x j v σ r =
      ∑ a : Fin P.m, if P.c a = r then if v ∈ P.side a j σ then 1 else 0 else 0 := by
  unfold readCount row
  rw [card_filter]
  apply sum_congr rfl
  intro a _
  simp only [(key_inj h j x v).eq_iff]
  by_cases he : P.c a = r <;> simp [he]

theorem read_level (P : Batch k b) (h : Lv k) (x : ℕ → Label b)
    {S : Lv k → Finset ℕ} (H : Valid P h S) (j : Lv k) (σ : Bool) (r : Label b) :
    (∑ v ∈ S j, v * readCount P h x j v σ r) =
      ∑ a : Fin P.m, if P.c a = r then ∑ v ∈ P.side a j σ, v else 0 := by
  simp only [readCount_eq, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases ee : P.c a = r
  · have sub : (S j).filter (· ∈ P.side a j σ) = P.side a j σ := by
      ext v
      exact mem_filter.trans (and_iff_right_of_imp (fun hmem => H.side_sub a j σ hmem))
    simp only [if_pos ee, mul_ite, mul_one, mul_zero, ← sum_filter, sub]
  · simp [ee]

theorem read_balanced (P : Batch k b) (h : Lv k) (x : ℕ → Label b)
    {S : Lv k → Finset ℕ} (H : Valid P h S) (r : Label b) :
    (∑ j, ∑ v ∈ S j, v * readCount P h x j v true r) =
    (∑ j, ∑ v ∈ S j, v * readCount P h x j v false r) := by
  simp only [read_level P h x H]
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun j a =>
    if P.c a = r then ∑ v ∈ P.side a j false, v else 0)]
  apply sum_congr rfl
  intro a _
  by_cases he : P.c a = r
  · simpa [he, Batch.side] using H.balanced a
  · simp [he]

theorem equal_cross {P Q : Batch k b} {h : Lv k} {x y : ℕ → Label b}
    {S : Lv k → Finset ℕ} (HP : Valid P h S) (HQ : Valid Q h S)
    (eq : EqualRows P Q h S x y) (D : Finset ℕ) (sub : D ⊆ S h)
    (out : ∀ v ∈ S h, v ∉ D → x v = y v) (r : Label b) :
    (∑ v ∈ D, v * (readCount P h x h v true r + readCount Q h y h v false r)) =
    (∑ v ∈ D, v * (readCount P h x h v false r + readCount Q h y h v true r)) := by
  let A (j : Lv k) (v : ℕ) := v * (readCount P h x j v true r + readCount Q h y j v false r)
  let B (j : Lv k) (v : ℕ) := v * (readCount P h x j v false r + readCount Q h y j v true r)
  have e : (∑ j, ∑ v ∈ S j, A j v) = ∑ j, ∑ v ∈ S j, B j v := by
    simp only [A, B, mul_add, sum_add_distrib]
    rw [read_balanced P h x HP, read_balanced Q h y HQ]
  have same (j : Lv k) (v : ℕ) (hv : v ∈ S j) (hk : key h j x v = key h j y v) :
      A j v = B j v := by
    simp only [A, B, readCount, eq j v hv, hk, add_comm]
  have other : (∑ j ∈ univ.erase h, ∑ v ∈ S j, A j v) =
      ∑ j ∈ univ.erase h, ∑ v ∈ S j, B j v := by
    refine sum_congr rfl fun j hj => sum_congr rfl fun v hv => same j v hv ?_
    funext z
    simp only [key, if_neg (mem_erase.mp hj).1]
  have mid : (∑ v ∈ S h, A h v) = ∑ v ∈ S h, B h v := by
    rw [← add_sum_erase _ (fun j => ∑ v ∈ S j, A j v) (mem_univ h),
      ← add_sum_erase _ (fun j => ∑ v ∈ S j, B j v) (mem_univ h), other] at e
    exact Nat.add_right_cancel e
  have rem : (∑ v ∈ S h \ D, A h v) = ∑ v ∈ S h \ D, B h v := by
    refine sum_congr rfl fun v hv => same h v (mem_sdiff.mp hv).1 ?_
    funext z
    simp only [key, out v (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2]
  rw [← sum_sdiff sub (f := A h), ← sum_sdiff sub (f := B h), rem] at mid
  exact Nat.add_left_cancel mid

end DissPart

namespace DissPart

variable {k b : ℕ}

def Atomic (t : Bool → Label b → ℕ) : Prop :=
  ∃ (σ : Bool) (z : Label b), ∀ τ w, t τ w = if σ = τ ∧ z = w then 1 else 0

theorem single_atomic {P : Batch k b} {h : Lv k} {S : Lv k → Finset ℕ}
    (H : Valid P h S) {v : ℕ} (hv : P.single h v) (x : ℕ → Label b) :
    Atomic (row P h x h v) := by
  obtain ⟨a, ha⟩ := card_eq_one.mp hv
  have hit : v ∈ P.edge a h := (mem_filter.mp (ha.symm ▸ mem_singleton_self a :
      a ∈ univ.filter fun j : Fin P.m => v ∈ P.edge j h)).2
  let σ := decide (v ∈ P.U a h)
  have es (τ : Bool) : v ∈ P.side a h τ ↔ σ = τ := by
    have he := mem_union.mp hit
    have hd : v ∈ P.U a h → v ∈ P.W a h → False := fun hu hw =>
      disjoint_left.mp (H.disj a h) hu hw
    cases τ
    · simp only [Batch.side, Bool.false_eq_true, ↓reduceIte, σ, decide_eq_false_iff_not]
      exact ⟨fun hw hu => hd hu hw, fun hu => he.resolve_left hu⟩
    · simp [Batch.side, σ]
  refine ⟨σ, key h h x v (P.c a), ?_⟩
  intro τ w
  have esub (i : Fin P.m) (hh : v ∈ P.side i h τ) : i = a := by
    apply mem_singleton.mp
    rw [← ha]
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    unfold Batch.side at hh
    split at hh
    · exact mem_union_left _ hh
    · exact mem_union_right _ hh
  have ev : (univ.filter fun i : Fin P.m => v ∈ P.side i h τ ∧ key h h x v (P.c i) = w)
      = ({a} : Finset (Fin P.m)).filter fun _ => σ = τ ∧ key h h x v (P.c a) = w := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hi, eq⟩
      obtain rfl := esub i hi
      exact ⟨rfl, (es τ).mp hi, eq⟩
    · rintro ⟨rfl, hs, hw⟩
      exact ⟨(es τ).mpr hs, hw⟩
  unfold row
  rw [ev, card_filter, sum_singleton]

end DissPart

namespace DissPart

/-- The result is also valid for the empty set, and does not presume
that every element carries a nonzero coefficient. -/
theorem diss_weights {D : Finset ℕ} (hd : Set.IsDissociated (D : Set ℕ))
    (a c : ℕ → ℕ) (ha : ∀ v ∈ D, a v ≤ 1) (hc : ∀ v ∈ D, c v ≤ 1)
    (eq : ∑ v ∈ D, v * a v = ∑ v ∈ D, v * c v) : ∀ v ∈ D, a v = c v := by
  have part (f : ℕ → ℕ) (hf : ∀ v ∈ D, f v ≤ 1) :
      ∑ v ∈ D, v * f v = ∑ v ∈ D.filter (fun v => f v = 1), v := by
    rw [sum_filter]
    apply sum_congr rfl
    intro v hv
    rcases Nat.eq_zero_or_pos (f v) with hz | hp
    · simp [hz]
    · simp [show f v = 1 by have := hf v hv; omega]
  rw [part a ha, part c hc] at eq
  have e : D.filter (fun v => a v = 1) = D.filter (fun v => c v = 1) :=
    hd (fun _ hv => (mem_filter.mp hv).1) (fun _ hv => (mem_filter.mp hv).1) eq
  intro v hv
  have hh := Finset.ext_iff.mp e v
  simp only [mem_filter, hv, true_and] at hh
  have := ha v hv
  have := hc v hv
  omega

end DissPart

namespace DissPart

variable {k b : ℕ}

theorem atomic_cross {t : Bool → Label b → ℕ} (ht : Atomic t) (a c : Label b) :
    t true a + t false c ≤ 1 ∧ t false a + t true c ≤ 1 := by
  obtain ⟨σ, z, e⟩ := ht
  simp only [e]
  cases σ <;> simp <;> split_ifs <;> decide

theorem atomic_identifies {t : Bool → Label b → ℕ} (ht : Atomic t)
    (u w : Label b) (h : ∀ r : Label b, t true (flipBits u r) + t false (flipBits w r) =
      t false (flipBits u r) + t true (flipBits w r)) : u = w := by
  obtain ⟨σ, z, e⟩ := ht
  let r := flipBits u z
  have he : flipBits u r = z := unflip u z
  have hh := h r
  by_contra hw
  have ne : z ≠ flipBits w r := fun h' => hw (flip_cancel u w r (he.trans h'))
  cases σ <;> simp [e, he, ne] at hh

/-- In a fixed fiber, the labels off D determine the remaining labels.
At a singleton the row is a unit vector, so the two crossed coefficients
belong to {0,1}. A repeated occurrence could invalidate that step. -/
theorem recover {P Q : Batch k b} {h : Lv k} {x y : ℕ → Label b}
    {S : Lv k → Finset ℕ} (HP : Valid P h S) (HQ : Valid Q h S)
    (eq : EqualRows P Q h S x y) (D : Finset ℕ) (sub : D ⊆ S h)
    (hd : Set.IsDissociated (D : Set ℕ)) (atD : ∀ v ∈ D, Atomic (row P h x h v))
    (out : ∀ v ∈ S h, v ∉ D → x v = y v) :
    ∀ v ∈ S h, x v = y v := by
  have cross (r : Label b) : ∀ v ∈ D,
      readCount P h x h v true r + readCount Q h y h v false r =
      readCount P h x h v false r + readCount Q h y h v true r := by
    refine diss_weights hd _ _ ?_ ?_ (equal_cross HP HQ eq D sub out r)
    · intro v hv
      simp only [readCount, ← eq h v (sub hv)]
      exact (atomic_cross (atD v hv) _ _).1
    · intro v hv
      simp only [readCount, ← eq h v (sub hv)]
      exact (atomic_cross (atD v hv) _ _).2
  intro v hv
  by_cases d : v ∈ D
  · apply atomic_identifies (atD v d)
    intro r
    simpa only [readCount, ← eq h v hv, key, if_true] using cross r v d
  · exact out v hv d

end DissPart

/- Total cost, including repeated uses of the same vertex. -/

namespace DissPart

variable {k b : ℕ}

theorem row_eval (P : Batch k b) (h : Lv k) (x : ℕ → Label b)
    (j : Lv k) (v : ℕ) (σ : Bool) (w : Label b → ℝ) :
    ∑ r, (row P h x j v σ r : ℝ) * w r =
    ∑ a : Fin P.m, if v ∈ P.side a j σ then w (key h j x v (P.c a)) else 0 := by
  unfold row
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases hv : v ∈ P.side a j σ
  · simp only [hv, true_and, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq, if_true]
  · simp [hv]

theorem row_both (P : Batch k b) (h : Lv k) (x : ℕ → Label b)
    {S : Lv k → Finset ℕ} (H : Valid P h S) (j : Lv k) (v : ℕ) (w : Label b → ℝ) :
    (∑ σ, ∑ r, (row P h x j v σ r : ℝ) * w r) =
    ∑ a : Fin P.m, if v ∈ P.edge a j then w (key h j x v (P.c a)) else 0 := by
  rw [Fintype.sum_bool, row_eval, row_eval, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  have hd : v ∈ P.U a j → v ∉ P.W a j := fun hu hw => disjoint_left.mp (H.disj a j) hu hw
  by_cases hv : v ∈ P.U a j
  · simp [Batch.side, Batch.edge, hv, hd hv]
  · simp [Batch.side, Batch.edge, hv]

theorem row_level (P : Batch k b) (h : Lv k) (x : ℕ → Label b)
    {S : Lv k → Finset ℕ} (H : Valid P h S) (j : Lv k) (w : Label b → ℝ) :
    (∑ v : ↥(S j), ∑ σ, ∑ r, (encode P h S x j v σ r : ℝ) * w r) =
    ∑ a : Fin P.m, ∑ v ∈ P.edge a j, w (key h j x v (P.c a)) := by
  simp only [encode, row_both P h x H]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  have sub : (S j).filter (· ∈ P.edge a j) = P.edge a j := by
    ext v
    exact mem_filter.trans (and_iff_right_of_imp (fun hmem => H.sub a j hmem))
  rw [sum_coe_sort (S j) (fun v => if v ∈ P.edge a j then w (key h j x v (P.c a)) else 0),
    ← sum_filter, sub]

end DissPart

namespace DissPart

variable {k b : ℕ}

def start (h j : Lv k) (t : ℝ) (r : Label b) : ℝ :=
  if j = h then overhead (bitPrice t r) else startFee j.val h.val b

def price (h j : Lv k) (t : ℝ) (r : Label b) : ℝ :=
  if j = h then bitPrice t r else itemFee j.val h.val b

def billAt {S : Lv k → Finset ℕ} (h j : Lv k) (t : ℝ) (c : Code S b) :=
  ∑ v : ↥(S j), ∑ σ : Bool, ∑ r : Label b,
    (start h j t r + (c j v σ r : ℝ) * price h j t r)

def bill {S : Lv k → Finset ℕ} (h : Lv k) (t : ℝ) (c : Code S b) :=
  ∑ j, billAt h j t c

theorem kraft_bill (h : Lv k) (S : Lv k → Finset ℕ) (b : ℕ) {t : ℝ}
    (ht : 0 ≤ t) : Kraft (bill (S := S) (b := b) h t) := by
  apply kraft_pi (fun j (c : ↥(S j) → Bool → Label b → ℕ) =>
    ∑ v, ∑ σ, ∑ r, (start h j t r + (c v σ r : ℝ) * price h j t r))
  intro j
  apply kraft_pi (fun (_ : ↥(S j)) (c : Bool → Label b → ℕ) =>
    ∑ σ, ∑ r, (start h j t r + (c σ r : ℝ) * price h j t r))
  intro _
  apply kraft_pi (fun (_ : Bool) (c : Label b → ℕ) =>
    ∑ r, (start h j t r + (c r : ℝ) * price h j t r))
  intro _
  apply kraft_pi (fun (r : Label b) (n : ℕ) => start h j t r + (n:ℝ) * price h j t r)
  intro r
  apply kraft_count
  by_cases eq : j = h
  · simp only [price, start, if_pos eq]
    exact exp_two_le_one (bitPrice_one ht r)
  · simp only [price, start, if_neg eq]
    exact kraft_fees _ _ _

theorem billAt_formula (P : Batch k b) (h j : Lv k) (x : ℕ → Label b)
    {S : Lv k → Finset ℕ} (H : Valid P h S) (t : ℝ) :
    billAt h j t (encode P h S x) =
    2 * ((S j).card : ℝ) * (∑ r : Label b, start h j t r) +
    ∑ a, ∑ v ∈ P.edge a j, price h j t (key h j x v (P.c a)) := by
  unfold billAt
  simp only [sum_add_distrib]
  rw [row_level P h x H]
  congr 1
  simp only [sum_const, card_univ, Fintype.card_coe, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_ofNat]
  ring

theorem bill_secondary (P : Batch k b) (h j : Lv k) (x : ℕ → Label b)
    {S : Lv k → Finset ℕ} (H : Valid P h S) (t : ℝ) (ne : j ≠ h) :
    billAt h j t (encode P h S x) =
    2 * ((S j).card : ℝ) * (2:ℝ)^b * startFee j.val h.val b +
    P.volume j * itemFee j.val h.val b := by
  rw [billAt_formula P h j x H t]
  simp only [start, price, if_neg ne, sum_const, card_univ, nsmul_eq_mul,
    Batch.volume, ← sum_mul, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, mul_assoc]

end DissPart

namespace DissPart

variable {k b : ℕ}

theorem bill_primary (P : Batch k b) (h : Lv k) (x : ℕ → Label b)
    {S : Lv k → Finset ℕ} (H : Valid P h S) (t : ℝ) :
    billAt h h t (encode P h S x) =
    2 * ((S h).card : ℝ) * (∑ r : Label b, overhead (bitPrice t r)) +
    (P.volume h * (1 + b * Real.exp (-t)) + P.errors h x * t) := by
  rw [billAt_formula P h h x H t]
  simp only [start, price, key, if_true, bitPrice_formula, sum_add_distrib, sum_const,
    nsmul_eq_mul, Batch.volume, Batch.errors, ← sum_mul]
  ring

theorem volume_bound {P : Batch k b} {h : Lv k} {S : Lv k → Finset ℕ}
    (H : Valid P h S) {M : ℝ} (hi : P.volume h ≤ 128 * M) (j : Lv k) :
    P.volume j * 2 ^ h.val ≤ 128 * M * 2 ^ j.val := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (2:ℝ)^j.val))
  unfold Batch.volume
  rw [sum_mul, sum_mul]
  exact sum_le_sum fun a _ => by exact_mod_cast H.dominant a j

theorem volume_residue {P : Batch k b} {h : Lv k} {S : Lv k → Finset ℕ}
    (H : Valid P h S) (j : Lv k) (pos : 0 < P.volume j) : j.val % b = h.val % b := by
  by_contra ne
  have e : P.volume j = 0 := by
    unfold Batch.volume
    apply sum_eq_zero
    intro a _
    have hh : P.edge a j = ∅ := not_nonempty_iff_eq_empty.mp fun ex => ne (H.residue a j ex)
    simp [hh]
  exact (lt_irrefl 0) (e ▸ pos)

theorem bill_main_le {s : ℕ} {P : Batch k (s ^ 4)} {h : Lv k}
    {S : Lv k → Finset ℕ} {x : ℕ → Label (s^4)} (H : Valid P h S)
    {M t : ℝ} (ht : 0 ≤ t) (size : ((S h).card : ℝ) ≤ 16 * M)
    (hi : P.volume h ≤ 128 * M) (he : P.errors h x ≤ 524288 * (s:ℝ)^3 * M) :
    billAt h h t (encode P h S x) ≤
      192 * M + 128 * M * (s:ℝ)^4 * Real.exp (-t) + 524288 * t * (s:ℝ)^3 * M := by
  rw [bill_primary P h x H]
  have ii := mul_le_mul_of_nonneg_left (bit_overhead (s^4) t)
    (by positivity : 0 ≤ 2 * ((S h).card : ℝ))
  rw [Nat.cast_pow]
  linarith only [ii, size, mul_le_mul_of_nonneg_right he ht,
    mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ 1 + (s:ℝ)^4 * Real.exp (-t))]

theorem bill_le {s : ℕ} {P : Batch k (s^4)} {h : Lv k}
    {S : Lv k → Finset ℕ} {x : ℕ → Label (s^4)} (H : Valid P h S)
    {M t : ℝ} (hm : 0 < M) (ht : 0 ≤ t)
    (size : ∀ j, ((S j).card : ℝ) * 4 ^ j.val ≤ 16 * M * 4 ^ h.val)
    (hi : P.volume h ≤ 128 * M) (he : P.errors h x ≤ 524288 * (s:ℝ)^3 * M) :
    bill h t (encode P h S x) ≤ totalBill s t M := by
  have primary := bill_main_le H ht
    (le_of_mul_le_mul_right (size h) (by positivity)) hi he
  let terms := fun j : Lv k => spend (Nat.dist j.val h.val)
  have side : (∑ j ∈ univ.erase h, billAt h j t (encode P h S x)) ≤ 4096 * M * 8 := by
    calc
      _ ≤ ∑ j ∈ univ.erase h, 4096 * M * terms j := by
        apply sum_le_sum
        intro j hj
        have hne := (mem_erase.mp hj).1
        rw [bill_secondary P h j x H t hne]
        exact fee_side hm.le (by positivity) (by unfold Batch.volume; positivity)
          (size j) (volume_bound H hi j) (fun e => hne (Fin.ext e)) (volume_residue H j)
      _ ≤ ∑ j, 4096 * M * terms j :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
          fun i _ _ => mul_nonneg (by positivity) (spend_pos _).le
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (spend_all h) (by positivity)
  unfold bill totalBill
  rw [← add_sum_erase _ _ (mem_univ h)]
  linarith only [hm, primary, side]

end DissPart

/- Projection of each fiber and the bad set. -/

namespace DissPart

variable {k b : ℕ}

abbrev Words (T : Finset ℕ) (b : ℕ) := ↥T → Label b

structure Ticket (h : Lv k) (S : Lv k → Finset ℕ) (s : ℕ) (M : ℝ)
    (u : Words (S h) (s^4)) (P : Batch k (s^4)) (x : ℕ → Label (s^4)) : Prop where
  valid : Valid P h S
  equal : ∀ v : ↥(S h), x v.val = u v
  many : M ≤ 8 * ((P.singles h S).card : ℝ)
  few : P.volume h ≤ 128 * M
  close : P.errors h x ≤ 524288 * (s:ℝ)^3 * M

theorem projection_bound {S : Lv k → Finset ℕ} {h : Lv k}
    (P : Words (S h) b → Batch k b) (x : Words (S h) b → ℕ → Label b)
    (T : Finset (Words (S h) b)) (D : Finset ℕ) (sub : D ⊆ S h)
    (hd : Set.IsDissociated (D : Set ℕ))
    (hp : ∀ u ∈ T, Valid (P u) h S)
    (hx : ∀ u ∈ T, ∀ v : ↥(S h), x u v.val = u v)
    (ha : ∀ u ∈ T, ∀ v ∈ D, Atomic (row (P u) h (x u) h v))
    (he : ∀ u ∈ T, ∀ w ∈ T, EqualRows (P u) (P w) h S (x u) (x w)) :
    T.card * (2^b)^D.card ≤ Fintype.card (Words (S h) b) := by
  let X := (univ : Finset ↥(S h)).filter (fun v => v.val ∈ D)
  have ce : X.card = D.card := by
    refine card_bij (fun v _ => v.val) (fun v hv => (mem_filter.mp hv).2)
      (fun _ _ _ _ e => Subtype.ext e) ?_
    intro v hv
    exact ⟨⟨v,sub hv⟩, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩
  rw [← ce]
  refine (fiber_projection X T ?_).trans_eq
    (congrArg (@Fintype.card (Words (S h) b)) (Subsingleton.elim _ _))
  intro u hu w hw out
  have rest : ∀ v ∈ S h, v ∉ D → x u v = x w v := by
    intro v hv hne
    let z : ↥(S h) := ⟨v,hv⟩
    have hz : z ∉ X := fun h' => hne (mem_filter.mp h').2
    exact (hx u hu z).trans ((out z hz).trans (hx w hw z).symm)
  have same := recover (hp u hu) (hp w hw) (he u hu w hw) D sub hd (ha u hu) rest
  funext v
  exact (hx u hu v).symm.trans ((same v.val v.property).trans (hx w hw v))

theorem ticket_fiber {S : Lv k → Finset ℕ} {h : Lv k} {s : ℕ} {δ M : ℝ}
    (hm : 0 < M) (hd : 0 < δ)
    (size : ((S h).card : ℝ) ≤ 16 * M)
    (extract : ∀ B ⊆ S h, ∃ D ⊆ B, δ * B.card ≤ (D.card : ℝ) ∧
      Set.IsDissociated (D : Set ℕ))
    (space : 1 ≤ 16*M → 2 ≤ allowance s δ M)
    (P : Words (S h) (s^4) → Batch k (s^4)) (x : Words (S h) (s^4) → ℕ → Label (s^4))
    (B : Finset (Words (S h) (s^4))) (ok : ∀ u ∈ B, Ticket h S s M u (P u) (x u))
    (u : Words (S h) (s^4)) (hu : u ∈ B) :
    4 * Real.exp (allowance s δ M) *
      ((B.filter (fun y => encode (P y) h S (x y) = encode (P u) h S (x u))).card : ℝ) ≤
    (Fintype.card (Words (S h) (s^4)) : ℝ) := by
  let T := B.filter fun y => encode (P y) h S (x y) = encode (P u) h S (x u)
  have ot : ∀ z ∈ T, Ticket h S s M z (P z) (x z) :=
    fun z hz => ok z (mem_filter.mp hz).1
  have ref : ∀ z ∈ T, encode (P z) h S (x z) = encode (P u) h S (x u) :=
    fun z hz => (mem_filter.mp hz).2
  have big : 1 ≤ 16*M := by
    have p : 0 < ((P u).singles h S).card := by
      by_contra! e
      have a := (ok u hu).many
      rw [Nat.eq_zero_of_le_zero e, Nat.cast_zero, mul_zero] at a
      exact hm.not_ge a
    have n := p.trans_le (card_le_card (show (P u).singles h S ⊆ S h from filter_subset _ _))
    exact (show (1:ℝ) ≤ (S h).card by exact_mod_cast Nat.succ_le_of_lt n).trans size
  obtain ⟨D, dy, bound, diss⟩ := extract ((P u).singles h S) (filter_subset _ _)
  have sub : D ⊆ S h := dy.trans (filter_subset _ _)
  have atom : ∀ z ∈ T, ∀ v ∈ D, Atomic (row (P z) h (x z) h v) := by
    intro z hz v hv
    rw [equal_rows (ref z hz) h v (sub hv)]
    exact single_atomic (ok u hu).valid (mem_filter.mp (dy hv)).2 (x u)
  have card := projection_bound P x T D sub diss (fun z hz => (ot z hz).valid)
    (fun z hz => (ot z hz).equal) atom
    (fun z hz w hw => equal_rows ((ref z hz).trans (ref w hw).symm))
  have cash : δ*M ≤ 8 * (D.card : ℝ) := by
    linarith only [bound, mul_le_mul_of_nonneg_left (ok u hu).many hd.le]
  have fit := room_in_bits (b := s^4) rfl cash (space big)
  apply (mul_le_mul_of_nonneg_right fit (Nat.cast_nonneg T.card)).trans
  rw [mul_comm]
  exact_mod_cast card

end DissPart

namespace DissPart

theorem forbid_tickets {k s : ℕ} (S : Lv k → Finset ℕ) (h : Lv k) {δ t M : ℝ}
    (hm : 0 < M) (hd : 0 < δ) (ht : 0 ≤ t)
    (size : ∀ j, ((S j).card : ℝ) * 4 ^ j.val ≤ 16 * M * 4 ^ h.val)
    (extract : ∀ B ⊆ S h, ∃ D ⊆ B, δ * B.card ≤ (D.card : ℝ) ∧
      Set.IsDissociated (D : Set ℕ))
    (cap : totalBill s t M ≤ allowance s δ M) (space : 1 ≤ 16*M → 2 ≤ allowance s δ M) :
    ∃ bad : Finset (Words (S h) (s^4)),
      4 * bad.card ≤ Fintype.card (Words (S h) (s^4)) ∧
      ∀ u P x, Ticket h S s M u P x → u ∈ bad := by
  let B := (univ : Finset (Words (S h) (s^4))).filter fun u => ∃ P x, Ticket h S s M u P x
  refine ⟨B, ?_, fun u P x H => mem_filter.mpr ⟨mem_univ _, P, x, H⟩⟩
  have p : ∀ u ∈ B, ∃ P x, Ticket h S s M u P x := fun _ hu => (mem_filter.mp hu).2
  have : Nonempty (Batch k (s^4)) := ⟨⟨0, Fin.elim0, Fin.elim0, Fin.elim0⟩⟩
  choose! P x ok using p
  have v : (4:ℝ) * B.card ≤ (Fintype.card (Words (S h) (s^4)) : ℝ) := by
    refine charge_codes (kraft_bill h S (s^4) ht) B (fun z => encode (P z) h S (x z))
      (allowance s δ M) ?_ (by positivity) ?_
    · intro u hu
      exact (bill_le (ok u hu).valid hm ht size (ok u hu).few (ok u hu).close).trans cap
    · intro u hu
      have bound := ticket_fiber hm hd (le_of_mul_le_mul_right (size h) (by positivity))
        extract space P x B ok u hu
      refine le_trans (le_of_eq ?_) bound
      congr 4
  exact_mod_cast v

theorem complete_count : DissLift.H2 := by
  intro δ hd
  obtain ⟨s, t, hs, ht, cap, space⟩ := choose_prices δ hd
  refine ⟨s, hs, ?_⟩
  intro b k R h S M hm size extract
  obtain ⟨bad, small, put⟩ := forbid_tickets S h hm hd ht size extract (cap M hm.le) (space M)
  refine ⟨bad, small, ?_⟩
  intro f m B c witness many few close
  choose U W props using fun a => (witness a).2
  let P : Batch k b := ⟨m, c, U, W⟩
  have e (a : Fin m) : B a = P.edge a h := (props a).1
  have valid : Valid P h S := by
    constructor
    · intro a j
      exact union_subset ((props a).2.1 j).1 ((props a).2.1 j).2.1
    · intro a j
      exact ((props a).2.1 j).2.2.1
    · intro a j
      have eq : P.edge a h = B a := (e a).symm
      rw [eq]
      exact ((props a).2.1 j).2.2.2.1
    · exact fun a j => ((props a).2.1 j).2.2.2.2
    · exact fun a => (props a).2.2
  apply put _ P f
  refine ⟨valid, fun _ => rfl, ?_, ?_, ?_⟩
  · have e' : P.singles h S = (S h).filter (fun v =>
        (univ.filter fun a : Fin m => v ∈ B a).card = 1) := by
      ext v
      simp only [Batch.singles, Batch.single, mem_filter, e]
      rfl
    rw [e']
    exact many
  · simpa only [Batch.volume, e] using few
  · simpa only [Batch.errors, e] using close

end DissPart

namespace OddDegree

section Chains

/-- Finite ordered simplicial chains with coefficients in the field of two elements.
We include the empty simplex. In dimension d all the lists have length d+1. -/
abbrev K := ZMod 2
abbrev Chain (V : Type) := List V →₀ K

variable {V W U M : Type}

theorem casesK (t : K) : t = 0 ∨ t = 1 :=
  (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) t

@[simp] theorem kk (t : K) : t + t = 0 :=
  (show ∀ c : ZMod 2, c + c = 0 by decide) t

@[simp] theorem twice (C : Chain V) : C + C = 0 := by
  ext s
  exact kk (C s)

theorem kcancel {a b : K} : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    exact add_right_cancel (h.trans (kk b).symm)
  · rintro rfl
    exact kk _

theorem ccancel {A B : Chain V} : A + B = 0 ↔ A = B := by
  constructor
  · intro h
    exact add_right_cancel (h.trans (twice B).symm)
  · rintro rfl
    exact twice _

def atom (s : List V) : Chain V := Finsupp.single s 1

def extend [AddCommMonoid M] [Module K M] (f : List V → M) : Chain V →ₗ[K] M :=
  Finsupp.linearCombination K f

@[simp] theorem extend_atom [AddCommMonoid M] [Module K M]
    (f : List V → M) (s : List V) : extend f (atom s) = f s := by
  simp [extend, atom]

theorem chain_induction {P : Chain V → Prop} (C : Chain V)
    (zero : P 0) (one : ∀ s, P (atom s)) (add : ∀ A B, P A → P B → P (A+B)) : P C := by
  induction C using Finsupp.induction_linear with
  | zero => exact zero
  | add A B hA hB => exact add A B hA hB
  | single s t =>
    rcases casesK t with rfl | rfl
    · simpa using zero
    · exact one s

theorem map_ext [AddCommMonoid M] [Module K M] {a b : Chain V →ₗ[K] M}
    (h : ∀ s, a (atom s) = b (atom s)) : a = b := by
  apply LinearMap.ext
  intro C
  induction C using chain_induction with
  | zero => simp
  | one s => exact h s
  | add A B ha hb => rw [map_add, map_add, ha, hb]

def On (C : Chain V) (P : List V → Prop) : Prop :=
  ∀ s, C s ≠ 0 → P s

theorem On.zero (P : List V → Prop) : On 0 P := by
  intro s h
  exact (h rfl).elim

theorem On.mono {C : Chain V} {P Q : List V → Prop}
    (h : On C P) (imp : ∀ s, P s → Q s) : On C Q :=
  fun s hs => imp s (h s hs)

theorem On.and {C : Chain V} {P Q : List V → Prop}
    (h : On C P) (k : On C Q) : On C (fun s => P s ∧ Q s) :=
  fun s hs => ⟨h s hs, k s hs⟩

theorem On.add {A B : Chain V} {P : List V → Prop}
    (h : On A P) (k : On B P) : On (A+B) P := by
  intro s hs
  by_cases ha : A s = 0
  · exact k s (by simpa [ha] using hs)
  · exact h s ha

theorem On.single {s : List V} {P : List V → Prop} (h : P s) : On (atom s) P := by
  intro l hl
  have e : l = s := by
    by_contra ne
    exact hl (Finsupp.single_eq_of_ne ne)
  exact e.symm ▸ h

theorem On.transform {C : Chain V} {P : List V → Prop} {Q : List W → Prop}
    (h : On C P) (f : Chain V →ₗ[K] Chain W)
    (step : ∀ s, P s → On (f (atom s)) Q) : On (f C) Q := by
  intro t ht
  have e : C = ∑ s ∈ C.support, atom s := by
    ext u
    by_cases hu : u ∈ C.support
    · rw [Finsupp.finsetSum_apply, sum_eq_single_of_mem u hu]
      · have hh := Finsupp.mem_support_iff.mp hu
        exact (casesK (C u)).resolve_left hh |>.trans (Finsupp.single_eq_same (a := u)).symm
      · intro s _ hsu
        exact Finsupp.single_eq_of_ne (Ne.symm hsu)
    · rw [Finsupp.finsetSum_apply, sum_eq_zero, Finsupp.notMem_support_iff.mp hu]
      intro s hs
      exact Finsupp.single_eq_of_ne (by rintro rfl; exact hu hs)
  by_contra ht'
  apply ht
  rw [e, map_sum, Finsupp.finsetSum_apply]
  apply sum_eq_zero
  intro s hs
  exact not_ne_iff.mp fun hn => ht' (step s (h s (Finsupp.mem_support_iff.mp hs)) t hn)

def push (f : V → W) : Chain V →ₗ[K] Chain W := extend (fun s => atom (s.map f))
def cone (v : V) : Chain V →ₗ[K] Chain V := extend (fun s => atom (v :: s))

@[simp] theorem push_atom (f : V → W) (s : List V) :
    push f (atom s) = atom (s.map f) := extend_atom _ _

@[simp] theorem cone_atom (x : V) (s : List V) :
    cone x (atom s) = atom (x::s) := extend_atom _ _

theorem push_comp (f : V → W) (g : W → U) (C : Chain V) :
    push g (push f C) = push (g ∘ f) C := by
  induction C using chain_induction with
  | add _ _ a b => rw [map_add, map_add, map_add, a, b]
  | _ => simp

theorem push_cone (f : V → W) (v : V) (C : Chain V) :
    push f (cone v C) = cone (f v) (push f C) := by
  induction C using chain_induction with
  | add _ _ a b => simp only [map_add, a, b]
  | _ => simp

theorem push_on {C : Chain V} {P : List W → Prop} (f : V → W)
    (h : ∀ s, C s ≠ 0 → P (s.map f)) : On (push f C) P :=
  On.transform (P := fun s => P (s.map f)) h (push f) fun s hs =>
    by rw [push_atom]; exact On.single hs

end Chains

section Boundary

variable {V W : Type}

/-- Augmented boundary, with signs suppressed in characteristic two. -/
def faces : List V → Chain V
  | [] => 0
  | x :: s => atom s + cone x (faces s)

def bd : Chain V →ₗ[K] Chain V := extend faces

@[simp] theorem bd_nil : bd (atom ([] : List V)) = 0 := by
  rw [bd, extend_atom, faces]

theorem bd_cons (x : V) (s : List V) :
    bd (atom (x :: s)) = atom s + cone x (bd (atom s)) := by
  rw [bd, extend_atom, extend_atom, faces]

@[simp] theorem bd_single (x : V) : bd (atom [x]) = atom [] := by
  rw [bd_cons, bd_nil, map_zero, add_zero]

theorem bd_cone (x : V) (C : Chain V) : bd (cone x C) = C + cone x (bd C) := by
  induction C using chain_induction with
  | zero => simp
  | one s => rw [cone_atom, bd_cons]
  | add U V hU hV => simp only [map_add, hU, hV]; abel

@[simp] theorem bd_bd (C : Chain V) : bd (bd C) = 0 := by
  induction C using chain_induction with
  | zero => simp
  | add A B hA hB => simp [hA, hB]
  | one s =>
    induction s with
    | nil => simp
    | cons x s ih => rw [bd_cons, map_add, bd_cone, ih, map_zero, add_zero, twice]

theorem bd_push (f : V → W) (C : Chain V) : bd (push f C) = push f (bd C) := by
  induction C using chain_induction with
  | zero => simp
  | add A B hA hB => simp only [map_add, hA, hB]
  | one s =>
    induction s with
    | nil => simp
    | cons x s ih =>
      rw [bd_cons, map_add, push_cone, ← ih, push_atom, push_atom, List.map_cons, bd_cons]

theorem cone_on (x : V) {C : Chain V} {P : List V → Prop}
    (h : ∀ s, C s ≠ 0 → P (x :: s)) : On (cone x C) P :=
  On.transform (P := fun s => P (x :: s)) h (cone x) fun s hs =>
    by rw [cone_atom]; exact On.single hs

theorem faces_sub (s : List V) : On (bd (atom s))
    (fun t => t.Sublist s ∧ t.length + 1 = s.length) := by
  induction s with
  | nil => rw [bd_nil]; exact On.zero _
  | cons x s ih =>
    rw [bd_cons]
    refine On.add (On.single ⟨List.sublist_cons_of_sublist x (List.Sublist.refl _), rfl⟩) ?_
    apply cone_on
    intro t ht
    obtain ⟨a,b⟩ := ih t ht
    exact ⟨a.cons_cons x, by simp only [List.length_cons, b]⟩

theorem bd_on {C : Chain V} {P : List V → Prop}
    (h : ∀ s, C s ≠ 0 → ∀ t : List V, t.Sublist s → t.length + 1 = s.length → P t) :
    On (bd C) P :=
  On.transform (P := fun s => ∀ t : List V, t.Sublist s → t.length + 1 = s.length → P t)
    h bd fun s hs => (faces_sub s).mono fun t hh => hs t hh.1 hh.2

end Boundary

section Slice

variable {V W : Type}

def lead (f : V → K) : List V → K
  | [] => 0
  | x :: _ => f x

def mask (f : V → K) : Chain V →ₗ[K] Chain V :=
  extend fun s => lead f s • atom s

@[simp] theorem mask_atom (f : V → K) (s : List V) :
    mask f (atom s) = lead f s • atom s := extend_atom _ _

theorem mask_cone (f : V → K) (x : V) (C : Chain V) :
    mask f (cone x C) = f x • cone x C := by
  induction C using chain_induction with
  | add _ _ a b => simp only [map_add, smul_add, a, b]
  | _ => simp [lead]

/-- Cap with the coboundary of a bit, including the augmentation term. -/
def cut (f : V → K) : Chain V →ₗ[K] Chain V :=
  bd.comp (mask f) + (mask f).comp bd

theorem cut_def (f : V → K) (C : Chain V) :
    cut f C = bd (mask f C) + mask f (bd C) := rfl

theorem bd_cut (f : V → K) (C : Chain V) : bd (cut f C) = cut f (bd C) := by
  simp [cut_def]

@[simp] theorem cut_nil (f : V → K) : cut f (atom []) = 0 := by
  simp [cut_def, lead]

theorem cut_atom (f : V → K) (x : V) (s : List V) :
    cut f (atom (x :: s)) = (f x + lead f s) • atom s := by
  rw [cut_def, mask_atom, lead, map_smul, bd_cons, map_add, mask_atom, mask_cone,
    smul_add, add_smul, add_add_add_comm, twice, add_zero]

@[simp] theorem cut_single (f : V → K) (x : V) :
    cut f (atom [x]) = f x • atom [] := by rw [cut_atom, lead, add_zero]

@[simp] theorem cut_step (f : V → K) (x y : V) (s : List V) :
    cut f (atom (x :: y :: s)) = (f x + f y) • atom (y :: s) := cut_atom _ _ _

def cuts : List (V → K) → (Chain V →ₗ[K] Chain V)
  | [] => LinearMap.id
  | f :: l => (cuts l).comp (cut f)

@[simp] theorem cuts_nil (C : Chain V) : cuts [] C = C := rfl

@[simp] theorem cuts_cons (f : V → K) (l : List (V → K)) (C : Chain V) :
    cuts (f::l) C = cuts l (cut f C) := rfl

theorem cuts_append (l m : List (V → K)) (C : Chain V) :
    cuts (l ++ m) C = cuts m (cuts l C) := by
  induction l generalizing C with
  | nil => rfl
  | cons f l ih => simp only [List.cons_append, cuts_cons, ih]

theorem bd_cuts (l : List (V → K)) (C : Chain V) :
    bd (cuts l C) = cuts l (bd C) := by
  induction l generalizing C with
  | nil => rfl
  | cons f l ih => rw [cuts_cons, ih, bd_cut, cuts_cons]

def mass : Chain V →ₗ[K] K := (Finsupp.lapply []).comp bd

def degree (l : List (V → K)) : Chain V →ₗ[K] K := mass.comp (cuts l)

theorem mass_def (C : Chain V) : mass C = bd C [] := rfl

theorem degree_def (l : List (V → K)) (C : Chain V) :
    degree l C = mass (cuts l C) := rfl

@[simp] theorem mass_bd (C : Chain V) : mass (bd C) = 0 := by rw [mass_def, bd_bd]; rfl

@[simp] theorem mass_single (x : V) : mass (atom [x]) = 1 := by
  rw [mass_def, bd_single]
  exact Finsupp.single_eq_same

@[simp] theorem degree_nil (C : Chain V) : degree [] C = mass C := rfl

@[simp] theorem degree_cons (f : V → K) (l : List (V → K)) (C : Chain V) :
    degree (f::l) C = degree l (cut f C) := rfl

theorem degree_append (l m : List (V → K)) (C : Chain V) :
    degree (l ++ m) C = degree m (cuts l C) := by
  rw [degree_def, cuts_append, degree_def]

@[simp] theorem degree_bd (l : List (V → K)) (C : Chain V) : degree l (bd C) = 0 := by
  rw [degree_def, ← bd_cuts, mass_bd]

theorem stokes (f : V → K) (l : List (V → K)) (C : Chain V) :
    degree (f::l) C = degree l (mask f (bd C)) := by
  rw [degree_cons, cut_def, map_add, degree_bd, zero_add]

end Slice

section Carrier

variable {V W M : Type}

theorem chain_sum (C : Chain V) : C = ∑ s ∈ C.support, atom s := by
  calc
    C = C.sum Finsupp.single := (Finsupp.sum_single C).symm
    _ = _ := by
      apply sum_congr rfl
      intro s hs
      have e : C s = 1 := (casesK _).resolve_left (Finsupp.mem_support_iff.mp hs)
      rw [e]
      rfl

theorem compare_on [AddCommMonoid M] [Module K M] (C : Chain V)
    (f g : Chain V →ₗ[K] M) (h : ∀ s, C s ≠ 0 → f (atom s) = g (atom s)) :
    f C = g C := by
  rw [chain_sum C, map_sum, map_sum]
  exact sum_congr rfl fun s hs => h s (Finsupp.mem_support_iff.mp hs)

theorem zero_on [AddCommMonoid M] [Module K M] (C : Chain V)
    (f : Chain V →ₗ[K] M) (h : ∀ s, C s ≠ 0 → f (atom s) = 0) :
    f C = 0 := compare_on C f 0 h

theorem On.smul {C : Chain V} {P : List V → Prop} (h : On C P) (r : K) :
    On (r • C) P := by
  rcases casesK r with rfl | rfl
  · rw [zero_smul]; exact On.zero _
  · rwa [one_smul]

theorem On.sub {C : Chain V} {P : List V → Prop}
    (h : On C P) {A : Chain V} (incl : ∀ s, A s ≠ 0 → C s ≠ 0) : On A P :=
  fun s hs => h s (incl s hs)

theorem On.of_zero {C : Chain V} {P : List V → Prop} (eq : C = 0) : On C P :=
  eq.symm ▸ On.zero P

theorem On.exists_origin {C : Chain V} (a : Chain V →ₗ[K] Chain W)
    {t : List W} (ht : a C t ≠ 0) : ∃ s, C s ≠ 0 ∧ a (atom s) t ≠ 0 := by
  by_contra! h
  apply ht
  rw [chain_sum C, map_sum, Finsupp.finsetSum_apply]
  exact sum_eq_zero fun s hs => h s (Finsupp.mem_support_iff.mp hs)

def Crosses (l : List (V → K)) (s : List V) : Prop :=
  ∀ f ∈ l, ∃ x ∈ s, ∃ y ∈ s, f x ≠ f y

theorem Crosses.mono {l : List (V → K)} {s t : List V}
    (h : Crosses l s) (sub : s ⊆ t) : Crosses l t := by
  intro f hf
  obtain ⟨x,hx,y,hy,ne⟩ := h f hf
  exact ⟨x,sub hx,y,sub hy,ne⟩

theorem cuts_carrier (l : List (V → K)) (s : List V) (len : l.length < s.length) :
    On (cuts l (atom s)) fun t =>
      t.Sublist s ∧ t.length + l.length = s.length ∧ Crosses l s := by
  induction l generalizing s with
  | nil =>
    refine On.single ⟨List.Sublist.refl _, rfl, ?_⟩
    exact fun _ hf => (List.not_mem_nil hf).elim
  | cons f l ih =>
    match s with
    | [] => simp at len
    | [_] => simp at len
    | x::y::s =>
      rw [cuts_cons, cut_step, map_smul]
      by_cases ne : f x = f y
      · rw [ne, kk, zero_smul]
        exact On.zero _
      apply On.smul
      have sub := List.sublist_cons_of_sublist x (List.Sublist.refl (y :: s))
      refine (ih (y::s) (by simpa using len)).mono ?_
      rintro t ⟨ts, n, h⟩
      refine ⟨ts.trans sub, by simp only [List.length_cons] at *; omega, ?_⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | inl
      · exact ⟨x,by simp,y,by simp,ne⟩
      · exact (h.mono sub.subset) g inl

theorem cuts_vanish {l : List (V → K)} {s : List V} (len : l.length < s.length)
    (h : ¬ Crosses l s) : cuts l (atom s) = 0 := by
  ext t
  exact not_ne_iff.mp fun ht => h (cuts_carrier l s len t ht).2.2

theorem degree_vanish {l : List (V → K)} {s : List V} (len : l.length < s.length)
    (h : ¬ Crosses l s) : degree l (atom s) = 0 := by
  rw [degree_def, cuts_vanish len h, map_zero]

theorem cuts_on {C : Chain V} {P : List V → Prop} (l : List (V → K))
    (len : ∀ s, C s ≠ 0 → l.length < s.length)
    (h : ∀ s, C s ≠ 0 → Crosses l s → ∀ t : List V, t.Sublist s →
      t.length + l.length = s.length → P t) : On (cuts l C) P := by
  intro t ht
  obtain ⟨s, hs, hst⟩ := On.exists_origin (cuts l) ht
  obtain ⟨sub, eq, hc⟩ := cuts_carrier l s (len s hs) t hst
  exact h s hs hc t sub eq

end Carrier

section Natural

variable {V W U : Type}

def pull {α : Type} (p : V → W) (g : List (W → α)) : List (V → α) :=
  g.map fun f => f ∘ p

@[simp] theorem pull_length {α : Type} (p : V → W) (g : List (W → α)) :
    (pull p g).length = g.length := by simp [pull]

theorem pull_twice {α : Type} (p : V → W) (q : W → U) (g : List (U → α)) :
    pull p (pull q g) = pull (q ∘ p) g := by simp [pull, Function.comp_def]

theorem cut_push (p : V → W) (f : W → K) (C : Chain V) :
    cut f (push p C) = push p (cut (f ∘ p) C) := by
  induction C using chain_induction with
  | zero => simp
  | add _ _ a b => simp only [map_add, a, b]
  | one s => match s with
    | [] => simp
    | [_] => simp
    | _::_::_ => simp

theorem cuts_push (p : V → W) (g : List (W → K)) (C : Chain V) :
    cuts g (push p C) = push p (cuts (pull p g) C) := by
  induction g generalizing C with
  | nil => rfl
  | cons f g ih => rw [cuts_cons, cut_push, ih]; rfl

theorem mass_push (p : V → W) (C : Chain V) : mass (push p C) = mass C := by
  rw [mass_def, bd_push, mass_def]
  generalize bd C = A
  induction A using chain_induction with
  | zero => simp
  | add _ _ a b => simp only [map_add, Finsupp.add_apply, a, b]
  | one s => cases s <;> simp [atom, push, extend]

theorem degree_push (p : V → W) (g : List (W → K)) (C : Chain V) :
    degree g (push p C) = degree (pull p g) C := by
  rw [degree_def, cuts_push, mass_push, degree_def]

/-- A bit may be reversed under symmetry. Its edge jumps must be preserved. -/
def SameJumps (g h : List (V → K)) : Prop :=
  List.Forall₂ (fun f q => ∀ x y, f x + f y = q x + q y) g h

theorem cuts_same_atom {g h : List (V → K)} (e : SameJumps g h)
    (s : List V) (n : g.length < s.length) : cuts g (atom s) = cuts h (atom s) := by
  induction e generalizing s with
  | nil => rfl
  | cons a _ ih =>
    match s with
    | [] => simp at n
    | [_] => simp at n
    | x :: y :: xs =>
      rw [cuts_cons, cuts_cons, cut_step, cut_step, map_smul, map_smul, a x y,
        ih (y :: xs) (by simpa using n)]

def Dim (C : Chain V) (d : ℕ) : Prop := On C (fun s => s.length = d+1)

theorem Dim.cut_all {C : Chain V} {d : ℕ} (h : Dim C d) (l : List (V → K))
    (m : l.length ≤ d) : Dim (cuts l C) (d - l.length) := by
  refine cuts_on l (fun s hs => by rw [h s hs]; omega) ?_
  intro s hs _ t _ eq
  have := h s hs
  omega

theorem Dim.push {C : Chain V} {d : ℕ} (h : Dim C d) (p : V → W) :
    Dim (OddDegree.push p C) d := by
  exact push_on p fun s hs => (List.length_map _).trans (h s hs)

theorem Dim.bd {C : Chain V} {d : ℕ} (h : Dim C d) :
    On (OddDegree.bd C) (fun s => s.length = d) :=
  bd_on fun s hs _ _ n => Nat.add_right_cancel (n.trans (h s hs))

theorem cuts_same {C : Chain V} {d : ℕ} {g h : List (V → K)}
    (e : SameJumps g h) (dim : Dim C d) (m : g.length ≤ d) :
    cuts g C = cuts h C :=
  compare_on C _ _ fun s hs => cuts_same_atom e s (by rw [dim s hs]; omega)

def Equivariant (p : V → V) (g : List (V → K)) : Prop :=
  ∀ f ∈ g, ∀ x y, f (p x) + f (p y) = f x + f y

theorem equivariant_pull {p : V → V} {g : List (V → K)} (e : Equivariant p g) :
    SameJumps (pull p g) g := by
  induction g with
  | nil => exact .nil
  | cons f g ih =>
    exact .cons (e f (by simp)) (ih fun q hq => e q (List.mem_cons_of_mem _ hq))

theorem cuts_equivariant {p : V → V} {g : List (V → K)} (e : Equivariant p g)
    {C : Chain V} {d : ℕ} (dim : Dim C d) (m : g.length ≤ d) :
    cuts g (push p C) = push p (cuts g C) := by
  rw [cuts_push, cuts_same (equivariant_pull e) dim (by rwa [pull_length])]

theorem degree_equivariant {p : V → V} {g : List (V → K)} (e : Equivariant p g)
    {C : Chain V} {d : ℕ} (dim : Dim C d) (m : g.length ≤ d) :
    degree g (push p C) = degree g C := by
  rw [degree_def, cuts_equivariant e dim m, mass_push, degree_def]

end Natural

section Shuffle

variable {V W : Type}

/-- A shuffle of two ordered simplices. Both orders in a square occur.
The last term supplies a point precisely when both tails are empty. -/
def shuffle : List V → List W → Chain (V × W)
  | [], _ => 0
  | _::_, [] => 0
  | x::s, y::t => cone (x,y) (shuffle s (y::t) + shuffle (x::s) t +
      (atom s [] * atom t []) • atom [])
termination_by s t => s.length + t.length

def boxProd : Chain V →ₗ[K] (Chain W →ₗ[K] Chain (V × W)) :=
  extend fun s => extend (shuffle s)

theorem prod_atom (s : List V) (t : List W) : boxProd (atom s) (atom t) = shuffle s t := by
  rw [boxProd, extend_atom, extend_atom]

@[simp] theorem atom_here (s : List V) : atom s s = 1 := Finsupp.single_eq_same

@[simp] theorem atom_not_nil (x : V) (s : List V) : atom (x::s) [] = 0 :=
  Finsupp.single_eq_of_ne (by simp)

@[simp] theorem mass_nil : mass (atom ([] : List V)) = 0 := by rw [mass_def, bd_nil]; rfl

@[simp] theorem cone_tip (x : V) (C : Chain V) : cone x C [] = 0 := by
  induction C using chain_induction with
  | add A B a b => simp [a,b]
  | _ => simp

@[simp] theorem mass_cone (x : V) (C : Chain V) : mass (cone x C) = C [] := by
  rw [mass_def, bd_cone, Finsupp.add_apply, cone_tip, add_zero]

@[simp] theorem mass_cons (x : V) (s : List V) : mass (atom (x::s)) = atom s [] :=
  by rw [← cone_atom, mass_cone]

@[simp] theorem prod_nil_left (B : Chain W) : boxProd (atom ([] : List V)) B = 0 := by
  induction B using chain_induction with
  | one s => rw [prod_atom, shuffle]
  | add _ _ a b => simp [a,b]
  | zero => simp

@[simp] theorem prod_nil_right (A : Chain V) : boxProd A (atom ([] : List W)) = 0 := by
  induction A using chain_induction with
  | one s => cases s <;> rw [prod_atom, shuffle]
  | add _ _ a b => simp [a,b]
  | zero => simp

@[simp] theorem tip_prod (A : Chain V) (B : Chain W) : (boxProd A B) [] = 0 := by
  induction A using chain_induction with
  | zero => simp
  | add _ _ a b => simp [a,b]
  | one s =>
    induction B using chain_induction with
    | zero => simp
    | add _ _ a b => simp [a,b]
    | one t =>
      cases s <;> cases t <;> first | exact cone_tip _ _ | simp [prod_atom, shuffle]

theorem prod_cons (x : V) (s : List V) (y : W) (t : List W) :
    boxProd (atom (x::s)) (atom (y::t)) =
    cone (x,y) (boxProd (atom s) (atom (y::t)) + boxProd (atom (x::s)) (atom t) +
      (atom s [] * atom t []) • atom []) := by
  rw [prod_atom, shuffle, prod_atom, prod_atom]

theorem prod_cone (x : V) (A : Chain V) (y : W) (B : Chain W) :
    boxProd (cone x A) (cone y B) =
    cone (x,y) (boxProd A (cone y B) + boxProd (cone x A) B + (A [] * B []) • atom []) := by
  induction A using chain_induction with
  | zero => simp
  | add U V a b =>
    simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, add_mul, add_smul, a, b]
    abel
  | one s =>
    induction B using chain_induction with
    | zero => simp
    | add U V a b =>
      simp only [map_add, Finsupp.add_apply, mul_add, add_smul, a, b]
      abel
    | one t => rw [cone_atom, cone_atom, prod_cons]

@[simp] theorem mass_prod (A : Chain V) (B : Chain W) :
    mass (boxProd A B) = mass A * mass B := by
  induction A using chain_induction with
  | zero => simp
  | add _ _ a b => simp [a,b,add_mul]
  | one s =>
    induction B using chain_induction with
    | zero => simp
    | add _ _ a b => simp [a,b,mul_add]
    | one t =>
      cases s with
      | nil => simp
      | cons x s =>
        cases t with
        | nil => simp
        | cons y t => rw [prod_cons]; simp

end Shuffle

section Leibniz

variable {V W : Type}

theorem plus_dup (A B : Chain V) : A + (A + B) = B := by rw [← add_assoc, twice, zero_add]

def Leib (A : Chain V) (B : Chain W) : Prop :=
  bd (boxProd A B) = boxProd (bd A) B + boxProd A (bd B) + (mass A * mass B) • atom []

theorem rearrange_prod (a b e p q r s t u v : Chain V) :
    a + b + e + (p + (q + r) + s + (q + t + u + v)) =
    a + (p + t + s) + (b + (r + u + v)) + e := by
  calc
    _ = a + (p + t + s) + (b + (r + u + v)) + e + (q+q) := by abel
    _ = _ := by rw [twice, add_zero]

theorem Leib.cones (x : V) (A : Chain V) (y : W) (B : Chain W)
    (i : Leib A (cone y B)) (j : Leib (cone x A) B) :
    Leib (cone x A) (cone y B) := by
  unfold Leib at *
  rw [prod_cone, bd_cone, map_add bd, map_add bd, map_smul bd, bd_nil, smul_zero, add_zero, i, j]
  simp only [bd_cone, map_add, LinearMap.add_apply, mass_cone, prod_cone x (bd A) y B,
    prod_cone x A y (bd B), ← mass_def]
  exact rearrange_prod _ _ _ _ _ _ _ _ _ _

theorem leib_atoms (s : List V) (t : List W) : Leib (atom s) (atom t) := by
  induction s generalizing t with
  | nil => simp [Leib]
  | cons x s ih =>
    induction t with
    | nil => simp [Leib]
    | cons y t ih' =>
      rw [← cone_atom, ← cone_atom]
      exact Leib.cones x _ y _ (by rw [cone_atom]; exact ih _) (by rw [cone_atom]; exact ih')

theorem bd_prod (A : Chain V) (B : Chain W) :
    bd (boxProd A B) = boxProd (bd A) B + boxProd A (bd B) + (mass A * mass B) • atom [] := by
  induction A using chain_induction with
  | zero => simp
  | add _ _ i j => simp only [map_add, LinearMap.add_apply, add_mul, add_smul, i, j]; abel
  | one s =>
    induction B using chain_induction with
    | zero => simp
    | add _ _ i j => simp only [map_add, mul_add, add_smul, i, j]; abel
    | one t => exact leib_atoms s t

end Leibniz

section ProdNatural

variable {V W T U : Type}

theorem swap_atoms (s : List V) (t : List W) :
    push Prod.swap (boxProd (atom s) (atom t)) = boxProd (atom t) (atom s) := by
  induction s generalizing t with
  | nil => simp
  | cons x s ih =>
    induction t with
    | nil => simp
    | cons y t j =>
      rw [prod_cons, push_cone, map_add (push _), map_add (push _), map_smul, ih, j, push_atom,
        prod_cons y, add_comm (boxProd (atom (y :: t)) (atom s)), mul_comm]
      rfl

theorem swap_prod (A : Chain V) (B : Chain W) :
    push Prod.swap (boxProd A B) = boxProd B A := by
  induction A using chain_induction with
  | zero => simp
  | add _ _ i j => simp [i,j]
  | one s =>
    induction B using chain_induction with
    | zero => simp
    | add _ _ i j => simp [i,j]
    | one t => exact swap_atoms s t

theorem map_atoms (p : V → T) (q : W → U) (s : List V) (t : List W) :
    push (Prod.map p q) (boxProd (atom s) (atom t)) = boxProd (atom (s.map p)) (atom (t.map q)) := by
  induction s generalizing t with
  | nil => simp
  | cons x s ih =>
    induction t with
    | nil => simp
    | cons y t j =>
      rw [prod_cons, push_cone, map_add (push _), map_add (push _), map_smul, ih, j, push_atom,
        List.map_cons, List.map_cons, prod_cons]
      have ep {X Y : Type} (f : X → Y) (a : List X) : atom (a.map f) [] = atom a [] := by
        cases a <;> simp
      rw [ep, ep]
      rfl

theorem map_prod (p : V → T) (q : W → U) (A : Chain V) (B : Chain W) :
    push (Prod.map p q) (boxProd A B) = boxProd (push p A) (push q B) := by
  induction A using chain_induction with
  | zero => simp
  | add _ _ i j => simp [i,j]
  | one s =>
    induction B using chain_induction with
    | zero => simp
    | add _ _ i j => simp [i,j]
    | one t => rw [push_atom, push_atom, map_atoms]

theorem mask_prod (f : V → K) (A : Chain V) (B : Chain W) :
    mask (f ∘ Prod.fst) (boxProd A B) = boxProd (mask f A) B := by
  induction A using chain_induction with
  | zero => simp
  | add _ _ i j => simp [i,j]
  | one s =>
    induction B using chain_induction with
    | zero => simp
    | add _ _ i j => simp [i,j]
    | one t =>
      rw [mask_atom, map_smul, LinearMap.smul_apply]
      cases s with
      | nil => simp
      | cons x s =>
        cases t with
        | nil => simp
        | cons y t => rw [prod_cons, mask_cone]; rfl

end ProdNatural

section ProdCarrier

variable {V W : Type}

def ShuffleOf (s : List V) (t : List W) (w : List (V × W)) : Prop :=
  w.length + 1 = s.length + t.length ∧
  ∀ z ∈ w, z.1 ∈ s ∧ z.2 ∈ t

theorem shuffles (s : List V) (t : List W) :
    On (boxProd (atom s) (atom t)) (ShuffleOf s t) := by
  induction s generalizing t with
  | nil => rw [prod_nil_left]; exact On.zero _
  | cons x s ih =>
    induction t with
    | nil => rw [prod_nil_right]; exact On.zero _
    | cons y t j =>
      rw [prod_cons, map_add, map_add]
      refine On.add (On.add ?_ ?_) ?_
      · apply cone_on
        intro w hw
        obtain ⟨e,h⟩ := ih (y :: t) w hw
        refine ⟨by simp only [List.length_cons] at *; omega, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | inw
        · simp
        · exact ⟨List.mem_cons_of_mem _ (h z inw).1,(h z inw).2⟩
      · apply cone_on
        intro w hw
        obtain ⟨e,h⟩ := j w hw
        refine ⟨by simp only [List.length_cons] at *; omega, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | inw
        · simp
        · exact ⟨(h z inw).1,List.mem_cons_of_mem _ (h z inw).2⟩
      · match s, t with
        | [], [] =>
          rw [map_smul, cone_atom]
          exact (On.single (by simp [ShuffleOf])).smul _
        | _::_, _ => rw [atom_not_nil, zero_mul, zero_smul, map_zero]; exact On.zero _
        | [], _::_ => rw [atom_not_nil, mul_zero, zero_smul, map_zero]; exact On.zero _

def prodRight (B : Chain W) : Chain V →ₗ[K] Chain (V × W) where
  toFun A := boxProd A B
  map_add' A D := by rw [map_add, LinearMap.add_apply]
  map_smul' t A := by rw [map_smul, LinearMap.smul_apply]; rfl

theorem prod_on {A : Chain V} {B : Chain W} {P : List (V × W) → Prop}
    (h : ∀ s, A s ≠ 0 → ∀ t, B t ≠ 0 → ∀ w, ShuffleOf s t w → P w) : On (boxProd A B) P := by
  refine On.transform (P := fun s => A s ≠ 0) (fun _ hs => hs) (prodRight B) ?_
  intro s hs
  exact On.transform (P := fun t => B t ≠ 0) (fun _ ht => ht) (boxProd (atom s))
    (fun t ht => (shuffles s t).mono (h s hs t ht))

theorem Dim.prod {A : Chain V} {B : Chain W} {a b : ℕ} (h : Dim A a) (g : Dim B b) :
    Dim (boxProd A B) (a+b) := by
  refine prod_on ?_
  intro s hs t ht w hw
  have hh := h s hs
  have gg := g t ht
  have := hw.1
  omega

theorem Dim.add {A B : Chain V} {a : ℕ} (h : Dim A a) (g : Dim B a) : Dim (A+B) a :=
  On.add h g

theorem Dim.zero (n : ℕ) : Dim (0 : Chain V) n := On.zero _

theorem Dim.mask {A : Chain V} {n : ℕ} (h : Dim A n) (f : V → K) :
    Dim (OddDegree.mask f A) n := by
  refine On.transform h (OddDegree.mask f) ?_
  intro s hs
  rw [mask_atom]
  exact (On.single hs).smul _

theorem Dim.no_mass {A : Chain V} {n : ℕ} (h : Dim A n) (hn : 0 < n) : mass A = 0 := by
  rw [mass_def]
  exact not_ne_iff.mp fun e => by have := h.bd [] e; simp at this; omega

end ProdCarrier

section ProdDegree

variable {V W : Type}

theorem cut_prod {A : Chain V} {d : ℕ} (h : Dim A d) (hd : 0 < d)
    (f : V → K) (B : Chain W) :
    cut (f ∘ Prod.fst) (boxProd A B) = boxProd (cut f A) B := by
  rw [cut_def, mask_prod, bd_prod, (h.mask f).no_mass hd, zero_mul, zero_smul, add_zero,
    bd_prod, h.no_mass hd, zero_mul, zero_smul, add_zero, map_add (mask _), mask_prod,
    mask_prod, cut_def, map_add boxProd, LinearMap.add_apply, add_add_add_comm, twice, add_zero]

theorem cuts_prod {A : Chain V} {d : ℕ} (h : Dim A d)
    (l : List (V → K)) (hl : l.length ≤ d) (B : Chain W) :
    cuts (pull Prod.fst l) (boxProd A B) = boxProd (cuts l A) B := by
  induction l generalizing d A with
  | nil => rfl
  | cons f l ih =>
    have h1 : 1 ≤ d := le_trans (by simp) hl
    have dim : Dim (cut f A) (d-1) := h.cut_all [f] h1
    change cuts ((f ∘ Prod.fst)::pull Prod.fst l) _ = _
    rw [cuts_cons, cut_prod h h1, cuts_cons, ih dim (by simp at hl; omega)]

theorem cuts_prod_right {B : Chain W} {d : ℕ} (h : Dim B d)
    (l : List (W → K)) (hl : l.length ≤ d) (A : Chain V) :
    cuts (pull Prod.snd l) (boxProd A B) = boxProd A (cuts l B) := by
  rw [← swap_prod B A, cuts_push, pull_twice]
  change push Prod.swap (cuts (pull Prod.fst l) (boxProd B A)) = _
  rw [cuts_prod h l hl, swap_prod]

theorem degree_prod {A : Chain V} {B : Chain W} {a b : ℕ}
    (h : Dim A a) (j : Dim B b) (l : List (V → K)) (m : List (W → K))
    (hl : l.length ≤ a) (hm : m.length ≤ b) :
    degree (pull Prod.fst l ++ pull Prod.snd m) (boxProd A B) = degree l A * degree m B := by
  rw [degree_def, cuts_append, cuts_prod h l hl, cuts_prod_right j m hm,
      mass_prod, degree_def, degree_def]

end ProdDegree

section Homotopy

variable {V : Type}

/-- A pair of bit lists has a common constant coordinate on a simplex. -/
def FixedBit (f g : V → K) (s : List V) : Prop :=
  ∃ a, ∀ x ∈ s, f x = a ∧ g x = a

def Common (l r : List (V → K)) (s : List V) : Prop :=
  ∃ fg ∈ l.zip r, FixedBit fg.1 fg.2 s

theorem Common.cons {f g : V → K} {l r : List (V → K)} {s : List V} :
    Common (f::l) (g::r) s ↔ FixedBit f g s ∨ Common l r s := by
  simp [Common]

theorem Common.mono {l r : List (V → K)} {s t : List V} (h : Common l r s)
    (sub : t ⊆ s) : Common l r t := by
  obtain ⟨fg, hm, a, eq⟩ := h
  exact ⟨fg, hm, a, fun x hx => eq x (sub hx)⟩

theorem Common.excludes {l r : List (V → K)} {s : List V} (h : Common l r s) :
    ¬ Crosses l s := by
  obtain ⟨⟨f,g⟩, hm, a, eq⟩ := h
  intro hh
  obtain ⟨x,hx,y,hy,ne⟩ := hh f (List.of_mem_zip hm).1
  exact ne ((eq x hx).1.trans (eq y hy).1.symm)

theorem Common.swap {l r : List (V → K)} {s : List V} (h : Common l r s) :
    Common r l s := by
  induction l generalizing r with
  | nil => simp [Common] at h
  | cons f l ih =>
    cases r with
    | nil => simp [Common] at h
    | cons g r =>
      rw [Common.cons] at h ⊢
      exact h.imp (fun ⟨a,e⟩ => ⟨a, fun x hx => (e x hx).symm⟩) ih

theorem change_first {A : Chain V} {l r : List (V → K)} {f g : V → K}
    (dim : Dim A (f::l).length)
    (lock : ∀ s, bd A s ≠ 0 → Common (f::l) (g::r) s) :
    degree (f::l) A = degree (g::l) A := by
  rw [stokes, stokes g]
  apply compare_on (bd A) ((degree l).comp (mask f)) ((degree l).comp (mask g))
  intro s hs
  simp only [LinearMap.comp_apply, mask_atom, map_smul]
  rcases Common.cons.mp (lock s hs) with ⟨a, eq⟩ | other
  · cases s with
    | nil => rfl
    | cons x xs =>
      have hit := eq x (by simp)
      rw [lead, lead, hit.1, hit.2]
  · rw [degree_vanish (by rw [dim.bd s hs]; simp) other.excludes, smul_zero, smul_zero]

theorem degree_change {A : Chain V} {l r : List (V → K)} (dim : Dim A l.length)
    (len : l.length = r.length)
    (lock : ∀ s, bd A s ≠ 0 → s = [] ∨ Common l r s) : degree l A = degree r A := by
  induction l generalizing A r with
  | nil =>
    have e : r = [] := List.eq_nil_of_length_eq_zero len.symm
    rw [e]
  | cons f l ih =>
    match r with
    | [] => simp at len
    | g :: r =>
      have n : l.length = r.length := Nat.succ.inj len
      have safe : ∀ s, bd A s ≠ 0 → Common (f::l) (g::r) s := by
        intro s hs
        exact (lock s hs).resolve_left (by
          intro e
          have h := dim.bd s hs
          rw [e] at h
          simp at h)
      rw [change_first dim safe, degree_cons, degree_cons g r]
      have dc : Dim (cut g A) l.length := dim.cut_all [g] (by simp)
      apply ih dc n
      intro t ht
      by_cases em : t = []
      · exact Or.inl em
      right
      rw [bd_cut] at ht
      obtain ⟨s,hs,u⟩ := On.exists_origin (cut g) ht
      rcases s with _ | ⟨x, _ | ⟨y,s⟩⟩
      · simp at u
      · rw [cut_single] at u
        exact (em ((On.single (s := []) (P := fun w : List V => w = []) rfl).smul _ t u)).elim
      · rw [cut_step] at u
        rcases Common.cons.mp (safe _ hs) with ⟨a,eq⟩ | h
        · rw [(eq x (by simp)).2,(eq y (by simp)).2, kk, zero_smul] at u
          exact (u rfl).elim
        · exact (On.single (h.mono (List.subset_cons_of_subset x (List.Subset.refl _)))).smul _ t u

end Homotopy

section Antipodal

variable {V W : Type}

def Anti (p : V → V) (f : V → K) : Prop := ∀ x, f x + f (p x) = 1

theorem Anti.jumps {p : V → V} {f : V → K} (a : Anti p f) (x y : V) :
    f (p x) + f (p y) = f x + f y := by
  apply kcancel.mp
  rw [add_add_add_comm, add_comm (f (p x)), add_comm (f (p y)), a x, a y, kk]

theorem mask_push (p : V → W) (f : W → K) (A : Chain V) :
    mask f (push p A) = push p (mask (f ∘ p) A) := by
  induction A using chain_induction with
  | zero => simp
  | add _ _ a b => simp [a,b]
  | one s => cases s <;> simp [lead]

theorem mask_half {A : Chain V} {n : ℕ} {p : V → V} {f : V → K}
    (dim : Dim A n) (a : Anti p f) : mask f A + mask (f ∘ p) A = A := by
  refine compare_on A (mask f + mask (f ∘ p)) LinearMap.id ?_
  intro s hs
  cases s with
  | nil => have := dim [] hs; simp at this
  | cons x s =>
    simp only [LinearMap.add_apply, LinearMap.id_apply, mask_atom, lead, comp_apply,
      ← add_smul, a x, one_smul]

theorem paired_degree {A : Chain V} {n : ℕ} {p : V → V} {f : V → K}
    {g : List (V → K)} (dim : Dim A n) (len : g.length ≤ n)
    (a : Anti p f) (e : Equivariant p g) :
    degree g (mask f (A + push p A)) = degree g A := by
  rw [map_add, mask_push, map_add, degree_equivariant e (dim.mask _) len,
    ← map_add, mask_half dim a]

theorem Crosses.append_right {l r : List (V → K)} {s : List V}
    (h : Crosses (l++r) s) : Crosses r s :=
  fun f hf => h f (List.mem_append.mpr (.inr hf))

theorem Crosses.append_left {l r : List (V → K)} {s : List V}
    (h : Crosses (l++r) s) : Crosses l s :=
  fun f hf => h f (List.mem_append.mpr (.inl hf))

def Lower (p : V → V) (C : ℕ → Chain V) : ℕ → Chain V
  | 0 => 0
  | i+1 => C i + push p (C i)

def Rim (p : V → V) (C : ℕ → Chain V) (i : ℕ) := bd (C i) + Lower p C i

theorem rim_shape {p : V → V} {C : ℕ → Chain V} {d i : ℕ}
    (dim : ∀ j ≤ i, Dim (C j) (j+d)) : On (Rim p C i) (fun s => s.length = i+d) := by
  refine On.add (dim i le_rfl).bd ?_
  cases i with
  | zero => exact On.zero _
  | succ i =>
    have hi := dim i (Nat.le_succ _)
    have e : i.succ+d = i+d+1 := by omega
    rw [e]
    exact hi.add (hi.push p)

theorem upstairs {p : V → V} {C : ℕ → Chain V} {g : List (V → K)}
    (e : Equivariant p g) (l : List (V → K)) (ha : ∀ f ∈ l, Anti p f)
    (dim : ∀ i ≤ l.length, Dim (C i) (i + g.length))
    (wall : ∀ i ≤ l.length, On (Rim p C i) (fun s => s = [] ∨ ¬ Crosses g s)) :
    degree (l ++ g) (C l.length) = degree g (C 0) := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    have ih' := ih (fun q hq => ha q (List.mem_cons_of_mem _ hq))
      (fun i hi => dim i (Nat.le_succ_of_le hi)) (fun i hi => wall i (Nat.le_succ_of_le hi))
    have ev : Equivariant p (l ++ g) := by
      intro q hq
      rcases List.mem_append.mp hq with left | right
      · exact (ha q (List.mem_cons_of_mem _ left)).jumps
      · exact e q right
    have vanish : degree (l++g) (mask f (Rim p C (f::l).length)) = 0 := by
      refine zero_on _ ((degree (l++g)).comp (mask f)) ?_
      intro s hs
      have t := rim_shape dim s hs
      have len : (l++g).length < s.length := by rw [t]; simp
      have nc := (wall _ le_rfl s hs).resolve_left (by intro h; rw [h] at len; simp at len)
      rw [LinearMap.comp_apply, mask_atom, map_smul,
        degree_vanish len (fun hc => nc hc.append_right), smul_zero]
    unfold Rim at vanish
    rw [map_add, map_add, List.length_cons, Lower, paired_degree (dim _ (Nat.le_succ _))
      (by simp) (ha f (by simp)) ev] at vanish
    rw [List.cons_append, stokes]
    exact (kcancel.mp vanish).trans ih'

end Antipodal

section Descend

variable {V W : Type}

theorem Crosses.map_iff (π : V → W) (g : List (W → K)) (s : List V) :
    Crosses g (s.map π) ↔ Crosses (pull π g) s := by
  constructor
  · intro h f hf
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    obtain ⟨x,hx,y,hy,ne⟩ := h p hp
    obtain ⟨x',mx,rfl⟩ := List.mem_map.mp hx
    obtain ⟨y',my,rfl⟩ := List.mem_map.mp hy
    exact ⟨x',mx,y',my,ne⟩
  · intro h f hf
    obtain ⟨x,hx,y,hy,ne⟩ := h (f ∘ π) (List.mem_map.mpr ⟨_,hf,rfl⟩)
    exact ⟨π x,List.mem_map_of_mem hx,π y,List.mem_map_of_mem hy,ne⟩

theorem cuts_rim {p : V → V} {C : ℕ → Chain V} {q : List (V → K)} {i d : ℕ}
    (eq : Equivariant p q) (dim : ∀ j ≤ i, Dim (C j) (q.length + (j + d))) :
    Rim p (fun j => cuts q (C j)) i = cuts q (Rim p C i) := by
  unfold Rim
  rw [map_add, bd_cuts]
  cases i with
  | zero => simp [Lower]
  | succ i =>
    simp only [Lower, map_add]
    rw [cuts_equivariant eq (dim i (Nat.le_succ _)) (by omega)]

theorem push_rim {p : V → V} {π : V → W} {C : ℕ → Chain V}
    (inv : ∀ v, π (p v) = π v) (i : ℕ) : bd (push π (C i)) = push π (Rim p C i) := by
  rw [Rim, map_add, bd_push]
  cases i with
  | zero => rw [Lower, map_zero, add_zero]
  | succ i =>
    rw [Lower, map_add, push_comp, show π ∘ p = π from funext inv, twice, add_zero]

theorem rim_dim {V : Type} {C : ℕ → Chain V} {p : V → V} {d i : ℕ}
    (dim : ∀ j ≤ i, Dim (C j) (j+d)) (nonempty : 0 < i+d) :
    Dim (Rim p C i) (i+d-1) := by
  refine (rim_shape dim (p := p)).mono ?_
  intro s hs
  omega

theorem anti_bits {p : V → V} {g : List (V → K)}
    (a : ∀ f ∈ g, Anti p f) : Equivariant p g := fun f hf => (a f hf).jumps

theorem pull_invariant {p : V → V} {π : V → W} (inv : ∀ x, π (p x) = π x)
    (g : List (W → K)) : Equivariant p (pull π g) := by
  intro f hf x y
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hf
  simp [inv]

/-- Cut by paired equations, then apply the antipodal comparison to the
remaining differences. The common output survives passage to the quotient. -/
theorem descend (p : V → V) (π : V → W) (C : ℕ → Chain V) (q l : List (V → K))
    (g : List (W → K)) (R : List W → Prop)
    (inv : ∀ x, π (p x) = π x) (eq : Equivariant p q) (ha : ∀ f ∈ l, Anti p f)
    (dim : ∀ i ≤ l.length, Dim (C i) (q.length + (i + g.length)))
    (base : degree (q ++ pull π g) (C 0) = 1)
    (empty : R []) (mono : ∀ s, R s → ∀ t : List W, t.Sublist s → R t)
    (side : ∀ s, R s → s = [] ∨ ¬ Crosses g s)
    (wall : ∀ i ≤ l.length, ∀ s, Rim p C i s ≠ 0 → Crosses q s → R (s.map π)) :
    let A := push π (cuts (q++l) (C l.length))
    Dim A g.length ∧ On (bd A) R ∧ degree g A = 1 := by
  let D := fun j => cuts q (C j)
  have dim' (i) (hi : i ≤ l.length) : Dim (D i) (i+g.length) := by
    simpa only [D, Nat.add_sub_cancel_left] using (dim i hi).cut_all q (by omega)
  have R' (i) (hi : i ≤ l.length) : On (Rim p D i) (fun s => R (s.map π)) := by
    rw [show Rim p D i = cuts q (Rim p C i) from cuts_rim eq (fun j hj => dim j (hj.trans hi))]
    intro t ht
    by_cases nil : t = []
    · rw [nil, List.map_nil]; exact empty
    have hlen := rim_shape (p := p) (C := D) (fun j hj => dim' j (hj.trans hi))
    have hh : t.length = i+g.length := by
      apply hlen
      rwa [show Rim p D i = cuts q (Rim p C i) from cuts_rim eq (fun j hj => dim j (hj.trans hi))]
    obtain ⟨s,hs,sub⟩ := On.exists_origin (cuts q) ht
    have orig : ∀ j ≤ i, Dim (C j) (j + (q.length + g.length)) := by
      intro j hj
      rw [show j+(q.length+g.length)=q.length+(j+g.length) by omega]
      exact dim j (hj.trans hi)
    have slen := rim_shape orig s hs
    have hpos := List.length_pos_iff.mpr nil
    obtain ⟨a, _, cr⟩ := cuts_carrier q s (by omega) t sub
    exact mono _ (wall i hi s hs cr) _ (a.map π)
  dsimp only
  rw [cuts_append]
  have ed : Dim (cuts l (D l.length)) g.length := by
    simpa only [Nat.add_sub_cancel_left] using (dim' _ le_rfl).cut_all l (by omega)
  refine ⟨ed.push π, ?_, ?_⟩
  · change On (bd (push π (cuts l (D l.length)))) R
    by_cases hzero : g.length = 0
    · intro s hs
      have n := (ed.push π).bd s hs
      rw [List.eq_nil_of_length_eq_zero (n.trans hzero)]
      exact empty
    rw [bd_push, bd_cuts]
    have drop : push π (cuts l (Lower p D l.length)) = 0 := by
      cases hl : l.length with
      | zero => simp [Lower]
      | succ i =>
        rw [Lower, map_add, cuts_equivariant (anti_bits ha) (dim' i (by omega)) (by omega),
          map_add, push_comp, show π ∘ p = π from funext inv, twice]
    have e : push π (cuts l (Rim p D l.length)) = push π (cuts l (bd (D l.length))) := by
      rw [Rim, map_add, map_add, drop, add_zero]
    rw [← e]
    refine push_on π ?_
    exact cuts_on (P := fun s => R (s.map π)) l
      (fun s hs => by rw [rim_shape dim' s hs]; omega)
      (fun s hs _ _ sub _ => mono _ (R' _ le_rfl s hs) _ (sub.map π))
  · rw [degree_push]
    change degree (pull π g) (cuts l (D l.length)) = 1
    rw [← degree_append, upstairs (C := D) (pull_invariant inv g) l ha]
    · exact (degree_append _ _ _).symm.trans base
    · simpa only [pull_length] using dim'
    · intro i hi s hs
      rcases side _ (R' i hi s hs) with he | hn
      · exact .inl (List.map_eq_nil_iff.mp he)
      · exact .inr (fun h => hn ((Crosses.map_iff π g s).mpr h))

end Descend

section Cap

variable {V : Type}

/-- On an ordered simplex we evaluate a cochain on its front face
and retain the complementary back face, sharing one vertex. -/
def cap (n : ℕ) (u : Chain V →ₗ[K] K) : Chain V →ₗ[K] Chain V :=
  extend fun s => u (atom (s.take (n+1))) • atom (s.drop n)

theorem cap_atom (n : ℕ) (u : Chain V →ₗ[K] K) (s : List V) :
    cap n u (atom s) = u (atom (s.take (n+1))) • atom (s.drop n) := extend_atom _ _

theorem cap_cone (n : ℕ) (u : Chain V →ₗ[K] K) (v : V) (C : Chain V) :
    cap (n+1) u (cone v C) = cap n (u.comp (cone v)) C := by
  induction C using chain_induction with
  | zero => simp
  | add _ _ a b => simp [a,b]
  | one s => rw [cone_atom, cap_atom, cap_atom, LinearMap.comp_apply, cone_atom]; rfl

def correction (n : ℕ) (u : Chain V →ₗ[K] K) : Chain V →ₗ[K] Chain V :=
  bd.comp (cap n u) + (cap n u).comp bd

theorem correction_def (n : ℕ) (u : Chain V →ₗ[K] K) (C : Chain V) :
    correction n u C = bd (cap n u C) + cap n u (bd C) := rfl

theorem bd_correction (n : ℕ) (u : Chain V →ₗ[K] K) (C : Chain V) :
    bd (correction n u C) = correction n u (bd C) := by simp [correction_def]

theorem correction_cone (n : ℕ) (u : Chain V →ₗ[K] K) (x : V) (C : Chain V) :
    correction (n+1) u (cone x C) = cap (n+1) u C + correction n (u.comp (cone x)) C := by
  rw [correction_def, bd_cone, map_add, cap_cone, cap_cone, correction_def]
  abel

theorem cap_zero_cone (u : Chain V →ₗ[K] K) (x : V) (C : Chain V) :
    cap 0 u (cone x C) = u (atom [x]) • cone x C := by
  induction C using chain_induction with
  | zero => simp
  | add _ _ a b => simp only [map_add, a, b, smul_add]
  | one s => rw [cone_atom, cap_atom]; rfl

theorem correction_atom (n : ℕ) (u : Chain V →ₗ[K] K) (s : List V)
    (len : n+1 < s.length) :
    correction n u (atom s) = u (bd (atom (s.take (n+2)))) • atom (s.drop (n+1)) := by
  induction n generalizing u s with
  | zero =>
    match s with
    | [] => simp at len
    | [_] => simp at len
    | x :: y :: xs =>
      rw [← cone_atom x, correction_def, cap_zero_cone, map_smul, bd_cone,
        map_add (cap 0 u), cap_zero_cone, cap_atom, smul_add, add_add_add_comm, twice, add_zero]
      change u (atom [x]) • atom (y::xs) + u (atom [y]) • atom (y::xs) =
        u (bd (atom [x,y])) • atom (y::xs)
      rw [bd_cons, bd_single, cone_atom, map_add, add_smul, add_comm]
  | succ n ih =>
    cases s with
    | nil => simp at len
    | cons x s =>
      rw [← cone_atom, correction_cone, cap_atom, ih _ _ (by simpa using len),
        LinearMap.comp_apply, ← add_smul, ← map_add]
      rw [List.take_succ_cons, bd_cons]
      rfl

theorem slice_atom (l : List (V → K)) (s : List V) (len : l.length < s.length) :
    cuts l (atom s) = degree l (atom (s.take (l.length + 1))) • atom (s.drop l.length) := by
  induction l generalizing s with
  | nil =>
    cases s with
    | nil => simp at len
    | cons x s => simp
  | cons f l ih =>
    match s with
    | [] => simp at len
    | [_] => simp at len
    | x :: y :: s =>
      rw [cuts_cons, cut_step, map_smul, ih _ (by simpa using len), smul_smul,
        degree_cons, List.length_cons, List.take_succ_cons, List.take_succ_cons,
        List.take_succ_cons, cut_step, map_smul, smul_eq_mul]
      rfl

end Cap

section Corrected

variable {V : Type}

/-- An extension of the degree cochain by a relative coboundary. -/
def adjust (g : List (V → K)) (u : Chain V →ₗ[K] K) :=
  cuts g + correction (g.length-1) u

theorem adjust_eval (g : List (V → K)) (u : Chain V →ₗ[K] K) (C : Chain V) :
    adjust g u C = cuts g C + correction (g.length-1) u C := rfl

theorem bd_adjust (g : List (V → K)) (u : Chain V →ₗ[K] K) (C : Chain V) :
    bd (adjust g u C) = adjust g u (bd C) := by
  rw [adjust_eval, map_add, bd_cuts, bd_correction, adjust_eval]

theorem adjust_atom (g : List (V → K)) (u : Chain V →ₗ[K] K) (s : List V)
    (pos : 0 < g.length) (len : g.length < s.length) :
    adjust g u (atom s) =
    (degree g (atom (s.take (g.length+1))) + u (bd (atom (s.take (g.length+1))))) •
      atom (s.drop g.length) := by
  rw [adjust_eval, slice_atom g _ len, correction_atom _ _ _ (by omega),
    show g.length-1+2 = g.length+1 by omega, Nat.sub_add_cancel pos, add_smul]

def Hereditary (R : List V → Prop) : Prop := ∀ s, R s → ∀ t : List V, t.Sublist s → R t

structure Relative (R : List V → Prop) (g : List (V → K)) : Prop where
  sub : Hereditary R
  fixed : ∀ s, R s → ¬ Crosses g s

theorem cap_vanish {u : Chain V →ₗ[K] K} {R : List V → Prop} (n : ℕ)
    (mono : Hereditary R) (hu : ∀ s, R s → u (atom s) = 0)
    {s : List V} (hs : R s) : cap n u (atom s) = 0 := by
  rw [cap_atom, hu _ (mono _ hs _ (List.take_sublist _ _)), zero_smul]

theorem adjust_vanish {u : Chain V →ₗ[K] K} {g : List (V → K)} {R : List V → Prop}
    (rel : Relative R g) (hu : ∀ s, R s → u (atom s) = 0)
    {s : List V} (hs : R s) (len : g.length < s.length) : adjust g u (atom s) = 0 := by
  rw [adjust_eval, correction_def, cuts_vanish len (rel.fixed _ hs),
    cap_vanish _ rel.sub hu hs, map_zero, zero_add, zero_add]
  exact zero_on _ _ fun t ht => cap_vanish _ rel.sub hu
    (rel.sub _ hs _ (faces_sub s t ht).1)

theorem adjust_shape {C : Chain V} {g : List (V → K)} {n : ℕ} (u : Chain V →ₗ[K] K)
    (dim : Dim C (g.length+n)) (pos : 0 < g.length) : Dim (adjust g u C) n := by
  intro t ht
  obtain ⟨s,hs,e⟩ := On.exists_origin (adjust g u) ht
  rw [adjust_atom g u s pos (by rw [dim s hs]; omega)] at e
  have len : (s.drop g.length).length = n+1 := by rw [List.length_drop, dim s hs]; omega
  exact (On.single (P := fun w => w.length = n+1) len).smul _ t e

theorem adjust_boundary {C : Chain V} {g h : List (V → K)} {R S : List V → Prop}
    {u : Chain V →ₗ[K] K} (dim : Dim C (g.length+h.length)) (pos : 0 < g.length)
    (more : 0 < h.length) (f : Relative R g) (r : Relative S h)
    (hu : ∀ s, R s → u (atom s) = 0) (wall : On (bd C) (fun s => R s ∨ S s)) :
    On (bd (adjust g u C)) S := by
  rw [bd_adjust]
  refine On.transform (On.and wall dim.bd) _ ?_
  rintro s ⟨left|right, n⟩
  · exact On.of_zero (adjust_vanish f hu left (by omega))
  · rw [adjust_atom g u s pos (by omega)]
    exact (On.single (r.sub _ right _ (List.drop_sublist _ _))).smul _

theorem adjust_degree {C : Chain V} {g h : List (V → K)} {R S : List V → Prop}
    {u : Chain V →ₗ[K] K} (dim : Dim C (g.length+h.length)) (pos : 0 < g.length)
    (f : Relative R g) (r : Relative S h) (hu : ∀ s, R s → u (atom s) = 0)
    (wall : On (bd C) (fun s => R s ∨ S s)) :
    degree h (adjust g u C) = degree (g++h) C := by
  rw [adjust_eval, correction_def, map_add, map_add, degree_bd, zero_add, degree_append]
  suffices degree h (cap (g.length-1) u (bd C)) = 0 by rw [this, add_zero]
  rw [← LinearMap.comp_apply]
  refine zero_on _ _ ?_
  intro s hs
  rw [LinearMap.comp_apply]
  rcases wall s hs with a|b
  · rw [cap_vanish _ f.sub hu a, map_zero]
  · have len := dim.bd s hs
    rw [cap_atom, map_smul, degree_vanish
      (by rw [List.length_drop]; omega) (r.fixed _ (r.sub _ b _ (List.drop_sublist _ _))),
      smul_zero]

end Corrected

section Separation

variable {V : Type}

def CycleIn (g : List (V → K)) (G R : List V → Prop) : Prop :=
  ∃ A : Chain V, Dim A g.length ∧ On A G ∧ On (bd A) R ∧ degree g A = 1

/-- If no allowed relative cycle pairs nontrivially with the bit list,
the pairing on allowed chains can be read on their boundaries. -/
theorem separate {g : List (V → K)} {G R : List V → Prop}
    (h : ¬ CycleIn g G R) :
    ∃ u : Chain V →ₗ[K] K, (∀ s, R s → u (atom s) = 0) ∧
      ∀ s : List V, s.length = g.length+1 → G s → u (bd (atom s)) = degree g (atom s) := by
  let L : Submodule K (Chain V × K) := {
    carrier := {p | ∃ A : Chain V, Dim A g.length ∧ On A G ∧
      On (p.1 + bd A) R ∧ degree g A = p.2}
    zero_mem' := by
      refine ⟨0, Dim.zero _, On.zero _, ?_, map_zero _⟩
      simp only [Prod.fst_zero, map_zero, add_zero]
      exact On.zero _
    add_mem' := by
      rintro p q ⟨A,d,a,r,m⟩ ⟨B,e,b,s,n⟩
      refine ⟨A+B,d.add e,a.add b,?_,?_⟩
      · rw [Prod.fst_add, map_add, add_add_add_comm]
        exact r.add s
      · rw [map_add,m,n,Prod.snd_add]
    smul_mem' := by
      intro z p hp
      rcases casesK z with rfl|rfl
      · rw [zero_smul]
        refine ⟨0, Dim.zero _, On.zero _, ?_, map_zero _⟩
        simp only [Prod.fst_zero, map_zero, add_zero]
        exact On.zero _
      · rwa [one_smul]
  }
  have no : ((0,1) : Chain V × K) ∉ L := by
    rintro ⟨A,d,a,r,m⟩
    exact h ⟨A,d,a,by simpa using r,m⟩
  obtain ⟨z,neq,ker⟩ := Submodule.exists_le_ker_of_notMem no
  have one : z (0,1) = 1 := (casesK _).resolve_left neq
  let u := z.comp (LinearMap.inl K (Chain V) K)
  have uz (A : Chain V) : u A = z (A,0) := rfl
  refine ⟨u,?_,?_⟩
  · intro s hs
    rw [uz]
    apply LinearMap.mem_ker.mp
    apply ker
    refine ⟨0,Dim.zero _,On.zero _,?_,map_zero _⟩
    simpa using On.single hs
  · intro s ds hs
    have mem : (bd (atom s), degree g (atom s)) ∈ L := by
      refine ⟨atom s, On.single ds, On.single hs, ?_,rfl⟩
      exact On.of_zero (twice _)
    have e := LinearMap.mem_ker.mp (ker mem)
    have eq (x : K) : z (0,x) = x := by
      rcases casesK x with rfl|rfl
      · exact map_zero z
      · exact one
    rw [uz]
    apply kcancel.mp
    rw [← eq (degree g (atom s)), ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact e

end Separation

section Alternative

variable {V : Type}

/-- Either the first degree survives in the allowed simplices or the
second survives beside a forbidden face. Both alternatives use the
actual boundary conditions of the two lists of bits. -/
theorem alternative {C : Chain V} {g h : List (V → K)} {R S : List V → Prop}
    (dim : Dim C (g.length+h.length)) (pos : 0 < g.length) (more : 0 < h.length)
    (f : Relative R g) (r : Relative S h)
    (wall : On (bd C) (fun s => R s ∨ S s)) (odd : degree (g++h) C = 1)
    (G B : List V → Prop) (cover : ∀ s, C s ≠ 0 →
      G (s.take (g.length+1)) ∨ B (s.drop g.length)) :
    CycleIn g G R ∨ CycleIn h B S := by
  by_cases e : CycleIn g G R
  · exact Or.inl e
  right
  obtain ⟨u, hu, read⟩ := separate e
  refine ⟨adjust g u C, adjust_shape u dim pos, ?_,
    adjust_boundary dim pos more f r hu wall,
    (adjust_degree dim pos f r hu wall).trans odd⟩
  intro t ht
  obtain ⟨s, hs, eq⟩ := On.exists_origin (adjust g u) ht
  have len := dim s hs
  rw [adjust_atom g u s pos (by omega)] at eq
  rcases cover s hs with good|bad
  · rw [read _ (by rw [List.length_take]; omega) good, kk, zero_smul] at eq
    exact (eq rfl).elim
  · exact (On.single bad).smul _ t eq

/-- Slicing a relative cycle using the first block of bits retains
degree one over the remaining block. -/
theorem slice_cycle {C : Chain V} {g h : List (V → K)} {R S : List V → Prop}
    (dim : Dim C (g.length+h.length)) (f : Relative R g) (r : Hereditary S)
    (empty : S []) (wall : On (bd C) (fun s => R s ∨ S s))
    (odd : degree (g++h) C = 1) :
    Dim (cuts g C) h.length ∧ On (bd (cuts g C)) S ∧ degree h (cuts g C) = 1 := by
  have dc : Dim (cuts g C) h.length := by
    simpa only [Nat.add_sub_cancel_left] using dim.cut_all g (by omega)
  refine ⟨dc, ?_, (degree_append _ _ _).symm.trans odd⟩
  by_cases hz : h.length = 0
  · intro t ht
    rwa [List.eq_nil_of_length_eq_zero ((dc.bd t ht).trans hz)]
  rw [bd_cuts]
  refine cuts_on g (fun s hs => by rw [dim.bd s hs]; omega) ?_
  intro s hs cross t sub _
  exact r _ ((wall s hs).resolve_left (fun e => f.fixed _ e cross)) _ sub

end Alternative

section Box

abbrev Vec := ℕ → ℝ

variable {V W : Type}

def InBox (n : ℕ) (x : Vec) : Prop :=
  (∀ i, |x i| ≤ 1) ∧ (∀ i, n ≤ i → x i = 0)

def Wall (n : ℕ) (p : V → Vec) (s : List V) : Prop :=
  s = [] ∨ ∃ i < n, ∃ a : ℝ, |a| = 1 ∧ ∀ v ∈ s, p v i = a

def Close (ε : ℝ) (x y : Vec) : Prop := ∀ i, |x i - y i| ≤ ε

def Fine (p : V → Vec) (ε : ℝ) (s : List V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, Close ε (p x) (p y)

def Inside (n : ℕ) (p : V → Vec) (s : List V) : Prop :=
  ∀ x ∈ s, InBox n (p x)

def sign (x : ℝ) : K := if x < 0 then 0 else 1

def bits (n : ℕ) (p : V → Vec) : List (V → K) :=
  (List.range n).map fun i v => sign (p v i)

@[simp] theorem length_bits (n : ℕ) (p : V → Vec) : (bits n p).length = n := by
  simp [bits]

@[simp] theorem bits_zero (p : V → Vec) : bits 0 p = [] := by simp [bits]

theorem pull_bits (n : ℕ) (p : V → Vec) (f : W → V) :
    pull f (bits n p) = bits n (p ∘ f) := by simp [pull, bits, comp_def]

theorem mem_bits {n i : ℕ} (p : V → Vec) (hi : i < n) :
    (fun x => sign (p x i)) ∈ bits n p :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

theorem bits_eq {n : ℕ} {p q : V → Vec} (h : ∀ v, ∀ i < n, p v i = q v i) :
    bits n p = bits n q := by
  apply List.map_congr_left
  intro i hi
  exact funext fun v => congrArg sign (h v i (List.mem_range.mp hi))

theorem wall_sub (n : ℕ) (p : V → Vec) : Hereditary (Wall n p) := by
  rintro s (rfl|⟨i, hi, a, ha, h⟩) t sub
  · exact Or.inl (List.sublist_nil.mp sub)
  · exact Or.inr ⟨i,hi,a,ha,fun x hx => h x (sub.subset hx)⟩

theorem wall_relative {n : ℕ} (p : V → Vec) (hn : 0 < n) :
    Relative (Wall n p) (bits n p) := by
  refine ⟨wall_sub n p, ?_⟩
  rintro s (rfl|⟨i, hi, a, _, h⟩) cross
  · obtain ⟨_,hx,_⟩ := cross _ (mem_bits p hn)
    exact List.not_mem_nil hx
  · obtain ⟨x,hx,y,hy,hne⟩ := cross _ (mem_bits p hi)
    exact hne (congrArg sign ((h x hx).trans (h y hy).symm))

theorem Inside.sub {n : ℕ} {p : V → Vec} {s t : List V} (h : Inside n p s)
    (ht : t ⊆ s) : Inside n p t := fun x hx => h x (ht hx)

theorem Fine.sub {p : V → Vec} {ε : ℝ} {s t : List V} (h : Fine p ε s)
    (ht : t ⊆ s) : Fine p ε t := fun x hx y hy => h x (ht hx) y (ht hy)

structure BoxCycle (n : ℕ) (p : V → Vec) (C : Chain V) : Prop where
  dim : Dim C n
  inside : On C (Inside n p)
  wall : On (bd C) (Wall n p)
  odd : degree (bits n p) C = 1

end Box

section Path

def seg : ℕ → ℝ → ℝ → Chain ℝ
  | 0, a, b => atom [a,b]
  | j+1, a, b => seg j a ((a+b)/2) + seg j ((a+b)/2) b

theorem dim_seg (j : ℕ) (a b : ℝ) : Dim (seg j a b) 1 := by
  induction j generalizing a b with
  | zero => exact On.single rfl
  | succ j ih => exact (ih a _).add (ih _ b)

theorem bd_seg (j : ℕ) (a b : ℝ) : bd (seg j a b) = atom [a] + atom [b] := by
  induction j generalizing a b with
  | zero => rw [seg, bd_cons, bd_single, cone_atom, add_comm]
  | succ j ih =>
    rw [seg, map_add, ih, ih, add_assoc, plus_dup]

def Small (ε : ℝ) (s : List ℝ) : Prop := ∀ x ∈ s, ∀ y ∈ s, |x-y| ≤ ε

theorem small_seg (j : ℕ) {a b ε : ℝ} (hab : a ≤ b) (hε : b-a ≤ ε * 2^j) :
    On (seg j a b) fun s => (∀ x ∈ s, a ≤ x ∧ x ≤ b) ∧ Small ε s := by
  induction j generalizing a b with
  | zero =>
    rw [pow_zero, mul_one] at hε
    rw [seg]
    apply On.single
    constructor
    · simp [hab]
    · intro x hx y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
        rw [abs_le] <;> constructor <;> linarith
  | succ j ih =>
    rw [pow_succ] at hε
    rw [seg]
    refine On.add ?_ ?_
    · refine (ih (a:=a) (b:=(a+b)/2) (by linarith) (by linarith)).mono ?_
      rintro s ⟨h, sm⟩
      exact ⟨fun x hx => ⟨(h x hx).1, (h x hx).2.trans (by linarith)⟩, sm⟩
    · refine (ih (a:=(a+b)/2) (b:=b) (by linarith) (by linarith)).mono ?_
      rintro s ⟨h, sm⟩
      exact ⟨fun x hx => ⟨le_trans (by linarith) (h x hx).1, (h x hx).2⟩, sm⟩

def half (j : ℕ) := seg j 0 1
def bar (j : ℕ) := half j + push Neg.neg (half j)

theorem dim_half (j : ℕ) : Dim (half j) 1 := dim_seg _ _ _
theorem dim_bar (j : ℕ) : Dim (bar j) 1 :=
  (dim_half j).add ((dim_half j).push Neg.neg)

theorem bd_half (j : ℕ) : bd (half j) = atom [0] + atom [1] := bd_seg _ _ _
theorem bd_bar (j : ℕ) : bd (bar j) = atom [1] + atom [-1] := by
  rw [bar, map_add, bd_push, bd_half, map_add, push_atom, push_atom, add_add_add_comm]
  simp

theorem degree_bar (j : ℕ) : degree [sign] (bar j) = 1 := by
  rw [stokes, bd_bar]
  simp [mask_atom, lead, sign, not_lt_of_ge zero_le_one]

theorem push_id {V : Type} (C : Chain V) : push id C = C := by
  induction C using chain_induction with
  | add _ _ a b => rw [map_add, a, b]
  | _ => simp

theorem push_neg_neg {V : Type} [InvolutiveNeg V] (C : Chain V) :
    push Neg.neg (push Neg.neg C) = C := by
  rw [push_comp, show (Neg.neg ∘ Neg.neg : V → V) = id from funext neg_neg, push_id]

theorem bar_symm (j : ℕ) : push Neg.neg (bar j) = bar j := by
  rw [bar, map_add, push_neg_neg, add_comm]

end Path

section Mesh

variable {V W : Type} {ε : ℝ} {n j : ℕ}

def InSegment (ε : ℝ) (s : List ℝ) : Prop := (∀ x ∈ s, |x| ≤ 1) ∧ Small ε s

theorem half_mesh (e : 1 ≤ ε * 2^j) : On (half j) (InSegment ε) := by
  refine (small_seg j (a := 0) (b := 1) zero_le_one (by simpa using e)).mono ?_
  rintro s ⟨h,g⟩
  exact ⟨fun x hx => by rw [abs_of_nonneg (h x hx).1]; exact (h x hx).2,g⟩

theorem bar_mesh (e : 1 ≤ ε * 2^j) : On (bar j) (InSegment ε) := by
  refine On.add (half_mesh e) (push_on _ ?_)
  intro s hs
  obtain ⟨h,g⟩ := half_mesh e s hs
  constructor
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    simpa only [abs_neg] using h u hu
  · intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    rw [neg_sub_neg]
    exact g v hv u hu

def setLast (n : ℕ) (p : Vec × ℝ) : Vec := update p.1 n p.2

@[simp] theorem last_eq (p : Vec × ℝ) : setLast n p n = p.2 := update_self _ _ _
theorem last_ne (p : Vec × ℝ) {i : ℕ} (h : i ≠ n) : setLast n p i = p.1 i :=
  update_of_ne h _ _

theorem last_neg (p : Vec × ℝ) :
    setLast n (Prod.map Neg.neg Neg.neg p) = - setLast n p := by
  funext i
  by_cases h : i = n
  · subst i; simp
  · simp only [Pi.neg_apply, last_ne _ h, Prod.map_fst]

theorem last_bits (n : ℕ) :
    pull (setLast n) (bits (n+1) id) =
      pull Prod.fst (bits n id) ++ pull Prod.snd [sign] := by
  rw [pull_bits, pull_bits]
  unfold bits
  rw [List.range_succ, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro i hi
    exact funext fun p => congrArg sign (last_ne p (List.mem_range.mp hi).ne)
  · simp [pull, comp_def]

theorem last_mesh {s : List Vec} {t : List ℝ} {w : List (Vec × ℝ)}
    (h : Inside n id s ∧ Fine id ε s) (g : InSegment ε t) (hw : ShuffleOf s t w) :
    Inside (n+1) id (w.map (setLast n)) ∧ Fine id ε (w.map (setLast n)) := by
  constructor
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨a,b⟩ := hw.2 u hu
    constructor
    · intro i
      change |setLast n u i| ≤ 1
      by_cases he : i = n
      · subst i; rw [last_eq]; exact g.1 _ b
      · rw [last_ne u he]; exact (h.1 _ a).1 i
    · intro i hi
      change setLast n u i = 0
      rw [last_ne u (by omega)]
      exact (h.1 _ a).2 i (by omega)
  · intro x hx y hy i
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    obtain ⟨a,b⟩ := hw.2 u hu
    obtain ⟨c,d⟩ := hw.2 v hv
    change |setLast n u i - setLast n v i| ≤ ε
    by_cases he : i = n
    · subst i; rw [last_eq, last_eq]; exact g.2 _ b _ d
    · rw [last_ne u he,last_ne v he]; exact h.2 _ a _ c i

end Mesh

section Full

variable {n j : ℕ} {ε : ℝ}

def full (j : ℕ) : ℕ → Chain Vec
  | 0 => atom [0]
  | n+1 => push (setLast n) (boxProd (full j n) (bar j))

theorem dim_full (j n : ℕ) : Dim (full j n) n := by
  induction n with
  | zero => exact On.single rfl
  | succ n ih => exact (ih.prod (dim_bar j)).push (setLast n)

theorem degree_full (j n : ℕ) : degree (bits n id) (full j n) = 1 := by
  induction n with
  | zero => simp [full]
  | succ n ih =>
    rw [full, degree_push, last_bits, degree_prod (dim_full j n) (dim_bar j) _ _
      (by simp) (by simp), degree_bar, ih, one_mul]

theorem neg_lift (C : Chain (Vec × ℝ)) :
    push Neg.neg (push (setLast n) C) =
    push (setLast n) (push (Prod.map Neg.neg Neg.neg) C) := by
  rw [push_comp, push_comp, show (setLast n ∘ Prod.map Neg.neg Neg.neg) =
    Neg.neg ∘ setLast n from funext last_neg]

theorem full_symm (j n : ℕ) : push Neg.neg (full j n) = full j n := by
  induction n with
  | zero => simp [full]
  | succ n ih => rw [full, neg_lift, map_prod, ih, bar_symm]

theorem full_mesh (n : ℕ) (e : 1 ≤ ε * 2^j) :
    On (full j n) fun s => Inside n id s ∧ Fine id ε s := by
  induction n with
  | zero =>
    have he : 0 ≤ ε := nonneg_of_mul_nonneg_left (zero_le_one.trans e) (by positivity)
    rw [full]
    apply On.single
    simp [Inside, InBox, Fine, Close, he]
  | succ n ih =>
    rw [full]
    apply push_on
    exact prod_on (fun s hs t ht _ hw => last_mesh (ih s hs) (bar_mesh e t ht) hw)

theorem boundary_mesh {V : Type} {p : V → Vec} {C : Chain V}
    (b : On C fun s => Inside n p s ∧ Fine p ε s) :
    On (bd C) fun s => Inside n p s ∧ Fine p ε s :=
  bd_on fun s hs _ sub _ => ⟨(b s hs).1.sub sub.subset, (b s hs).2.sub sub.subset⟩

theorem wall_left {s : List Vec} {t : List ℝ} {w : List (Vec × ℝ)}
    (h : Wall n id s) (hw : ShuffleOf s t w) :
    Wall (n+1) id (w.map (setLast n)) := by
  rcases h with rfl|⟨i,hi,a,ha,h⟩
  · left
    have e : w = [] := List.eq_nil_iff_forall_not_mem.mpr fun v hv =>
      List.not_mem_nil (hw.2 v hv).1
    rw [e,List.map_nil]
  · right
    refine ⟨i,by omega,a,ha,?_⟩
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact (last_ne v hi.ne).trans (h _ (hw.2 v hv).1)

theorem wall_right {s : List Vec} {t : List ℝ} {w : List (Vec × ℝ)}
    {a : ℝ} (ha : |a| = 1) (ht : ∀ x ∈ t, x = a) (hw : ShuffleOf s t w) :
    Wall (n+1) id (w.map (setLast n)) := by
  refine Or.inr ⟨n, by omega,a,ha,?_⟩
  intro x hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  exact (last_eq v).trans (ht _ (hw.2 v hv).2)

theorem at_vertex {V : Type} {s : List V} {x : V} (h : atom [x] s ≠ 0) :
    ∀ y ∈ s, y = x := On.single (s:=[x]) (P:=fun t => ∀ y ∈ t, y=x) (by simp) _ h

theorem bd_full (j n : ℕ) :
    bd (full j (n+1)) =
      push (setLast n) (boxProd (bd (full j n)) (bar j) + boxProd (full j n) (atom [1]+atom [-1])) := by
  rw [full, bd_push, bd_prod, (dim_bar j).no_mass (by decide), mul_zero, zero_smul,
    add_zero, bd_bar]

theorem wall_full (j n : ℕ) : On (bd (full j n)) (Wall n id) := by
  induction n with
  | zero =>
    rw [full,bd_single]
    exact On.single (Or.inl rfl)
  | succ n ih =>
    rw [bd_full, map_add (boxProd _)]
    apply push_on
    refine On.add (prod_on (fun s hs _ _ _ hw => wall_left (ih s hs) hw)) ?_
    exact On.add (prod_on (fun _ _ _ ht _ hw => wall_right (by simp) (at_vertex ht) hw))
      (prod_on (fun _ _ _ ht _ hw => wall_right (by simp) (at_vertex ht) hw))

theorem full_cycle (n : ℕ) (e : 1 ≤ ε * 2^j) :
    BoxCycle n id (full j n) :=
  ⟨dim_full j n, fun s hs => (full_mesh n e s hs).1, wall_full j n, degree_full j n⟩

end Full

section Hemi

variable {V W : Type} {n j : ℕ} {ε : ℝ}

theorem prod_point_atom (s : List V) (y : W) (hs : s ≠ []) :
    boxProd (atom s) (atom [y]) = atom (s.map (fun x => (x,y))) := by
  induction s with
  | nil => exact (hs rfl).elim
  | cons x s ih =>
    rw [prod_cons, prod_nil_right, add_zero, atom_here, mul_one, List.map_cons]
    cases s with
    | nil => simp
    | cons z zs => rw [atom_not_nil, zero_smul, add_zero, ih (by simp), cone_atom]

theorem prod_point {C : Chain V} (y : W) (hs : C [] = 0) :
    boxProd C (atom [y]) = push (fun x => (x,y)) C := by
  refine compare_on C (prodRight (atom [y])) _ ?_
  intro s h
  rw [push_atom]
  exact prod_point_atom s y (by rintro rfl; exact h hs)

theorem last_zero {C : Chain Vec} (hs : C [] = 0) (ins : On C (Inside n id)) :
    push (setLast n) (boxProd C (atom [0])) = C := by
  rw [prod_point _ hs, push_comp]
  refine compare_on C _ LinearMap.id ?_
  intro s h
  rw [push_atom, LinearMap.id_apply]
  congr 1
  nth_rw 2 [← List.map_id s]
  apply List.map_congr_left
  intro v hv
  funext i
  by_cases he : i = n
  · subst i; exact (last_eq (v,0)).trans ((ins s h _ hv).2 n le_rfl).symm
  · exact last_ne (v,0) he

/-- Upper half of the cubical sphere, built from a lid and the half-height sides. -/
def hemi (j n : ℕ) : Chain Vec :=
  push (setLast n) (boxProd (full j n) (atom [1]) + boxProd (bd (full j n)) (half j))

theorem hemi_zero (j : ℕ) : hemi j 0 = atom [setLast 0 (0,1)] := by
  rw [hemi, full, bd_single, prod_nil_left, add_zero, prod_point_atom _ _ (by simp)]
  simp

theorem dim_hemi (j n : ℕ) : Dim (hemi j n) n := by
  cases n with
  | zero => rw [hemi_zero]; exact On.single rfl
  | succ i =>
    have u : Dim (bd (full j (i+1))) i := (dim_full _ _).bd
    have v : Dim (atom [(1:ℝ)]) 0 := On.single rfl
    exact (((dim_full j (i+1)).prod v).add (u.prod (dim_half j))).push (setLast _)

theorem hemi_double (j n : ℕ) :
    hemi j n + push Neg.neg (hemi j n) = bd (full j (n+1)) := by
  rw [hemi, neg_lift, map_add (push (Prod.map _ _)), map_prod, map_prod, ← bd_push,
    full_symm, push_atom, ← map_add, add_add_add_comm, ← map_add, ← map_add,
    bd_full, add_comm _ (boxProd (bd (full _ _)) _)]
  rfl

theorem dim_full_zero {C : Chain Vec} (h : Dim C (n+1)) : C [] = 0 :=
  not_ne_iff.mp fun e => by have := h [] e; simp at this

theorem hemi_boundary (j n : ℕ) (ins : On (bd (full j (n+1))) (Inside (n+1) id)) :
    bd (hemi j (n+1)) = hemi j n + push Neg.neg (hemi j n) := by
  have e := (dim_full j (n+1)).no_mass (by omega)
  rw [hemi_double, hemi, bd_push, map_add, bd_prod, bd_prod, bd_bd, map_zero,
    LinearMap.zero_apply, mass_bd, e, bd_single, prod_nil_right, zero_mul, zero_smul,
    zero_mul, zero_smul, zero_add, add_zero, add_zero, add_zero, bd_half, map_add (boxProd _),
    add_comm (boxProd (bd (full _ _)) (atom [0])) _, plus_dup]
  exact last_zero e ins

end Hemi

section HemiMesh

variable {n j : ℕ} {ε : ℝ}

theorem hemi_mesh (n : ℕ) (e : 1 ≤ ε * 2^j) :
    On (hemi j n) fun s => (Inside (n+1) id s ∧ Fine id ε s) ∧ Wall (n+1) id s := by
  unfold hemi
  apply push_on
  refine On.add (prod_on ?_) (prod_on ?_)
  · intro s hs t ht w hw
    have v := at_vertex ht
    have he : 0 ≤ ε := nonneg_of_mul_nonneg_left (zero_le_one.trans e) (by positivity)
    refine ⟨last_mesh (full_mesh n e s hs) ?_ hw, wall_right (by simp) v hw⟩
    exact ⟨fun x hx => by rw [v x hx]; simp, fun x hx y hy => by rw [v x hx,v y hy]; simpa⟩
  · intro s hs t ht w hw
    exact ⟨last_mesh (boundary_mesh (full_mesh n e) s hs) (half_mesh e t ht) hw,
      wall_left (wall_full j n s hs) hw⟩

theorem wall_vertex {V : Type} {p : V → Vec} {s : List V} (h : Wall n p s)
    {x : V} (hx : x ∈ s) : ∃ i < n, |p x i| = 1 := by
  rcases h with rfl|⟨i,hi,a,ha,w⟩
  · exact (List.not_mem_nil hx).elim
  exact ⟨i,hi,by rw [w x hx,ha]⟩

theorem wall_ne {V : Type} {p : V → Vec} {s : List V} (h : Wall n p s)
    {x : V} (hx : x ∈ s) : p x ≠ 0 := by
  obtain ⟨i,_,hi⟩ := wall_vertex h hx
  rintro e
  simp [e] at hi

abbrev Dir := {x : Vec // x ≠ 0}
def unitDir : Dir := ⟨fun _ => 1, fun e => one_ne_zero (congrFun e 0)⟩
def toDir (x : Vec) : Dir := if h : x ≠ 0 then ⟨x,h⟩ else unitDir
def opp (t : Dir) : Dir := ⟨-t.val, neg_ne_zero.mpr t.property⟩
@[simp] theorem opp_val (t : Dir) : (opp t).val = -t.val := rfl
@[simp] theorem opp_opp (t : Dir) : opp (opp t) = t := Subtype.ext (neg_neg t.val)
theorem toDir_val {x : Vec} (hx : x ≠ 0) : (toDir x).val = x := by simp [toDir,hx]
theorem opp_toDir {x : Vec} (hx : x ≠ 0) : opp (toDir x) = toDir (-x) := by
  apply Subtype.ext
  rw [opp_val, toDir_val hx, toDir_val (neg_ne_zero.mpr hx)]

theorem has_axis (t : Dir) : ∃ i, t.val i ≠ 0 := by
  by_contra! he
  exact t.property (funext he)

def axis (t : Dir) := Nat.find (has_axis t)

theorem axis_ne (t : Dir) : t.val (axis t) ≠ 0 := Nat.find_spec (has_axis t)

theorem axis_opp (t : Dir) : axis (opp t) = axis t := by
  apply Nat.le_antisymm
  · exact Nat.find_min' _ (neg_ne_zero.mpr (axis_ne t))
  · exact Nat.find_min' _ (neg_ne_zero.mp (axis_ne (opp t)))

def orient (t : Dir) : K := sign (t.val (axis t))

theorem anti_orient : Anti opp orient := by
  intro t
  rw [orient, orient, axis_opp, opp_val, Pi.neg_apply]
  rcases lt_or_gt_of_ne (axis_ne t) with h|h
  · simp [sign,h,not_lt.mpr (neg_nonneg.mpr h.le)]
  · simp [sign,h,not_lt.mpr h.le]

end HemiMesh

section Ladder

variable {V W : Type} {n j k : ℕ} {ε : ℝ}

theorem push_congr {C : Chain V} {f g : V → W}
    (h : ∀ s, C s ≠ 0 → ∀ x ∈ s, f x = g x) : push f C = push g C :=
  compare_on C _ _ fun s hs => by
    rw [push_atom, push_atom, List.map_congr_left (h s hs)]

def ladder (j n : ℕ) := push toDir (hemi j n)

theorem ladder_dim (j n : ℕ) : Dim (ladder j n) n := (dim_hemi j n).push _

def pole := toDir (setLast 0 (0,1))
theorem ladder_zero (j : ℕ) : ladder j 0 = atom [pole] := by
  rw [ladder, hemi_zero, push_atom]; rfl

theorem ladder_step (e : 1 ≤ ε * 2^j) (n : ℕ) :
    bd (ladder j (n+1)) = ladder j n + push opp (ladder j n) := by
  have ins : On (bd (full j (n+1))) (Inside (n+1) id) :=
    fun s hs => (boundary_mesh (full_mesh (n+1) e) s hs).1
  simp only [ladder,bd_push,hemi_boundary j n ins,map_add,push_comp]
  congr 1
  refine push_congr ?_
  intro s hs x hx
  exact (opp_toDir (wall_ne (hemi_mesh n e s hs).2 hx)).symm

def OnSphere (k : ℕ) (t : Dir) : Prop :=
  InBox (k+1) t.val ∧ ∃ i < k+1, |t.val i| = 1

theorem ladder_mesh (e : 1 ≤ ε * 2^j) (le : n ≤ k) :
    On (ladder j n) fun s => (∀ x ∈ s, OnSphere k x) ∧ Fine Subtype.val ε s := by
  apply push_on
  intro s hs
  obtain ⟨⟨h,sm⟩,w⟩ := hemi_mesh n e s hs
  constructor
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,hi,hi'⟩ := wall_vertex w hu
    unfold OnSphere
    rw [toDir_val (show u ≠ 0 from wall_ne w hu)]
    exact ⟨⟨(h u hu).1, fun i h' => (h u hu).2 i (by omega)⟩, i, by omega, hi'⟩
  · intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    rw [toDir_val (show u ≠ 0 from wall_ne w hu), toDir_val (show v ≠ 0 from wall_ne w hv)]
    exact sm _ hu _ hv

end Ladder

section MeshExists

variable {V W : Type} {ε : ℝ} {n j : ℕ}

theorem mesh_exists (e : 0 < ε) : ∃ j : ℕ, 1 ≤ ε * 2^j := by
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
  have a : (j : ℝ) < 2 ^ j := by
    have aux : (j : ℝ) + 1 ≤ 2 ^ j := by
      clear hj
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.cast_succ, pow_succ]
        linarith [Nat.cast_nonneg (α := ℝ) j]
    linarith
  refine ⟨j, ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ e).mp (hj.trans a).le

end MeshExists

section Read

variable {V : Type} {n : ℕ} {s : List V} {ε : ℝ}

theorem zip_app {α β : Type} (a c : List α) (b d : List β)
    (e : a.length = b.length) :
    (a++c).zip (b++d) = a.zip b ++ c.zip d := by
  induction a generalizing b with
  | nil => rw [List.eq_nil_of_length_eq_zero e.symm]; simp
  | cons x a ih =>
    cases b with
    | nil => simp at e
    | cons y b =>
      simp only [List.cons_append,List.zip_cons_cons, ih b (by simpa using e)]

theorem Common.appL {a b : List (V → K)} (c d : List (V → K))
    (e : a.length = b.length) (h : Common a b s) : Common (a++c) (b++d) s := by
  unfold Common
  rw [zip_app _ _ _ _ e]
  obtain ⟨z,hz,hh⟩ := h
  exact ⟨z,List.mem_append.mpr (Or.inl hz),hh⟩

theorem Common.appR (a b : List (V → K)) {c d : List (V → K)}
    (e : a.length = b.length) (h : Common c d s) : Common (a++c) (b++d) s := by
  unfold Common
  rw [zip_app _ _ _ _ e]
  obtain ⟨z,hz,hh⟩ := h
  exact ⟨z,List.mem_append.mpr (Or.inr hz),hh⟩

def row (n : ℕ) (f : ℕ → V → K) := (List.range n).map f

@[simp] theorem length_row (n : ℕ) (f : ℕ → V → K) : (row n f).length = n := by
  simp [row]

theorem common_row {f g : ℕ → V → K} {i : ℕ} (hi : i < n)
    (h : FixedBit (f i) (g i) s) : Common (row n f) (row n g) s := by
  refine ⟨(f i,g i),?_,h⟩
  have aux (l : List ℕ) (e : i ∈ l) : (f i,g i) ∈ (l.map f).zip (l.map g) := by
    induction l with
    | nil => simp at e
    | cons j l ih =>
      rw [List.map_cons,List.map_cons,List.zip_cons_cons]
      rcases List.mem_cons.mp e with rfl|e
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih e)
  exact aux _ (List.mem_range.mpr hi)

theorem common_bits {p q : V → Vec} {i : ℕ} (hi : i < n)
    (h : FixedBit (fun v => sign (p v i)) (fun v => sign (q v i)) s) :
    Common (bits n p) (bits n q) s :=
  common_row (f := fun j v => sign (p v j)) (g := fun j v => sign (q v j)) hi h

theorem common_wall {p : V → Vec} (h : Wall n p s) :
    s = [] ∨ Common (bits n p) (bits n p) s := by
  rcases h with h|⟨i,hi,a,_,eq⟩
  · exact Or.inl h
  exact Or.inr (common_bits hi ⟨sign a, fun v hv => by simp [eq v hv]⟩)

def Reads (x : ℝ) (a : K) : Prop := (x < 0 → a = 0) ∧ (0 < x → a = 1)

theorem reads_sign (x : ℝ) : Reads x (sign x) := by
  exact ⟨fun h => if_pos h,fun h => if_neg (not_lt_of_ge h.le)⟩

def tieSign (x : ℝ) (t : Dir) := if x = 0 then orient t else sign x

theorem reads_tie (x : ℝ) (t : Dir) : Reads x (tieSign x t) := by
  by_cases h : x = 0
  · simp [h,Reads]
  · rw [tieSign, if_neg h]; exact reads_sign x

theorem tie_anti (x : ℝ) (t : Dir) : tieSign x t + tieSign (-x) (opp t) = 1 := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [(reads_tie _ _).1 h,(reads_tie _ _).2 (neg_pos.mpr h),zero_add]
  · rw [h, neg_zero,tieSign,tieSign,if_pos rfl,if_pos rfl]
    exact anti_orient t
  · rw [(reads_tie _ _).2 h,(reads_tie _ _).1 (neg_neg_of_pos h),add_zero]

theorem crossed_close {f : V → ℝ} {g : V → K} {x : V}
    (r : ∀ z, Reads (f z) (g z))
    (hc : ∃ u ∈ s, ∃ v ∈ s, g u ≠ g v)
    (h : ∀ y ∈ s, |f x - f y| ≤ ε) : |f x| ≤ ε := by
  obtain ⟨u,hu,v,hv,ne⟩ := hc
  have a := abs_le.mp (h u hu)
  have b := abs_le.mp (h v hv)
  rw [abs_le]
  constructor
  · by_contra! e
    exact ne (((r u).1 (by linarith)).trans ((r v).1 (by linarith)).symm)
  · by_contra! e
    exact ne (((r u).2 (by linarith)).trans ((r v).2 (by linarith)).symm)

theorem hit_bits {p : V → Vec} {x : V} (h : Crosses (bits n p) s)
    (fine : Fine p ε s) (hx : x ∈ s) {i : ℕ} (hi : i < n) : |p x i| ≤ ε :=
  crossed_close (f:=fun v => p v i) (g:=fun v => sign (p v i)) (x:=x)
    (fun _ => reads_sign _) (h _ (mem_bits p hi)) (fun _ hy => fine _ hx _ hy i)

end Read

section Lock

variable {V : Type} {n : ℕ} {s : List V} {ε : ℝ}

def red (p q a b : V → Vec) (x : V) (i : ℕ) :=
  (p x i - a x i) + (q x i - b x i)

def blue (p q a b : V → Vec) (x : V) (i : ℕ) :=
  (q x i - b x i) - (p x i - a x i)

def tied (n : ℕ) (p : V → Vec) (t : V → Dir) :=
  row n fun i x => tieSign (p x i) (t x)

@[simp] theorem length_tied (n : ℕ) (p : V → Vec) (t : V → Dir) :
    (tied n p t).length = n := length_row _ _

def pair (n : ℕ) (p q a b : V → Vec) (t : V → Dir) :=
  bits n (red p q a b) ++ tied n (blue p q a b) t

@[simp] theorem length_pair (n : ℕ) (p q a b : V → Vec) (t : V → Dir) :
    (pair n p q a b t).length = n+n := by simp [pair]

theorem common_tied {p q : V → Vec} {t : V → Dir} {i : ℕ} (hi : i < n)
    (h : FixedBit (fun v => sign (p v i)) (fun v => tieSign (q v i) (t v)) s) :
    Common (bits n p) (tied n q t) s :=
  common_row (f := fun j v => sign (p v j)) (g := fun j v => tieSign (q v j) (t v)) hi h

theorem outside_pair {x y : ℝ} (side : |x| = 1 ∨ |y| = 1) :
    (1/2 ≤ x ∧ 1/2 ≤ x+y) ∨ (x ≤ -(1/2) ∧ x+y ≤ -(1/2)) ∨
    (1/2 ≤ y ∧ 1/2 ≤ y-x) ∨ (y ≤ -(1/2) ∧ y-x ≤ -(1/2)) := by
  rcases side with h|h
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with rfl|rfl
    · by_cases v : -(1/2) ≤ y
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr (Or.inr (Or.inr ⟨by linarith,by linarith⟩))
    · by_cases v : y ≤ 1/2
      · exact Or.inr (Or.inl ⟨by linarith,by linarith⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith⟩))
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with rfl|rfl
    · by_cases v : 1/2 ≤ x
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith⟩))
    · by_cases v : x ≤ -(1/2)
      · exact Or.inr (Or.inl ⟨by linarith,by linarith⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨by linarith,by linarith⟩))

def Tiny (a : V → Vec) (s : List V) := ∀ x ∈ s, ∀ i, |a x i| ≤ 1/8

theorem scalar_lock {x y : ℝ} {g h : V → ℝ} {f : V → K}
    (r : ∀ z, Reads (h z) (f z)) (c : (1/2 ≤ x ∧ 1/2 ≤ y) ∨ (x ≤ -(1/2) ∧ y ≤ -(1/2)))
    (m : ∀ z ∈ s, |g z - x| ≤ 1/32 ∧ |h z - y| ≤ 5/16) :
    FixedBit (fun z => sign (g z)) f s := by
  rcases c with c|c
  · refine ⟨1,fun z hz => ?_⟩
    obtain ⟨a,b⟩ := m z hz
    rw [abs_le] at a b
    exact ⟨(reads_sign _).2 (by linarith), (r z).2 (by linarith)⟩
  · refine ⟨0,fun z hz => ?_⟩
    obtain ⟨a,b⟩ := m z hz
    rw [abs_le] at a b
    exact ⟨(reads_sign _).1 (by linarith), (r z).1 (by linarith)⟩

end Lock

section PairBoundary

variable {V : Type} {n : ℕ} {s : List V} {ε : ℝ}
  {p q a b : V → Vec} {t : V → Dir}

theorem wall_point {x : V} (hx : x ∈ s)
    (w : Wall n p s ∨ Wall n q s) : ∃ i < n, |p x i| = 1 ∨ |q x i| = 1 := by
  rcases w with w|w
  · obtain ⟨i,h,e⟩ := wall_vertex w hx
    exact ⟨i,h,.inl e⟩
  · obtain ⟨i,h,e⟩ := wall_vertex w hx
    exact ⟨i,h,.inr e⟩

theorem pair_lock (he : ε ≤ 1/32) (fp : Fine p ε s) (fq : Fine q ε s)
    (ha : Tiny a s) (hb : Tiny b s) (w : Wall n p s ∨ Wall n q s) :
    s = [] ∨ Common (bits n p ++ bits n q) (pair n p q a b t) s := by
  by_cases nil : s = []
  · exact Or.inl nil
  right
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil s nil
  obtain ⟨i,hi,hi'⟩ := wall_point hx w
  have r : (1/2 ≤ p x i ∧ 1/2 ≤ p x i + q x i) ∨
        (p x i ≤ -(1/2) ∧ p x i + q x i ≤ -(1/2)) →
      Common (bits n p) (bits n (red p q a b)) s := by
    intro hy
    refine common_bits hi (scalar_lock (g:=fun v => p v i) (h:=fun v => red p q a b v i)
      (fun _ => reads_sign _) hy ?_)
    intro v hv
    have l := (fp v hv x hx i).trans he
    have k := (fq v hv x hx i).trans he
    refine ⟨l,?_⟩
    unfold red
    rw [abs_le] at l k ⊢
    constructor <;> linarith [abs_le.mp (ha v hv i),abs_le.mp (hb v hv i)]
  have u : (1/2 ≤ q x i ∧ 1/2 ≤ q x i - p x i) ∨
        (q x i ≤ -(1/2) ∧ q x i - p x i ≤ -(1/2)) →
      Common (bits n q) (tied n (blue p q a b) t) s := by
    intro hy
    refine common_tied hi (scalar_lock (g:=fun v => q v i) (h:=fun v => blue p q a b v i)
      (fun _ => reads_tie _ _) hy ?_)
    intro v hv
    have l := (fp v hv x hx i).trans he
    have k := (fq v hv x hx i).trans he
    refine ⟨k,?_⟩
    unfold blue
    rw [abs_le] at l k ⊢
    constructor <;> linarith [abs_le.mp (ha v hv i),abs_le.mp (hb v hv i)]
  unfold pair
  rcases outside_pair hi' with h|h|h
  · exact (r (.inl h)).appL _ _ (by simp)
  · exact (r (.inr h)).appL _ _ (by simp)
  · exact (u h).appR _ _ (by simp)

theorem pair_off (he : ε ≤ 1/32) (fp : Fine p ε s) (fq : Fine q ε s)
    (ha : Tiny a s) (hb : Tiny b s) (w : Wall n p s ∨ Wall n q s)
    (cross : Crosses (pair n p q a b t) s) : s = [] := by
  rcases pair_lock (t:=t) he fp fq ha hb w with nil|h
  · exact nil
  · exact (h.swap.excludes cross).elim

theorem base_pair {C : Chain V} {d : ℕ} {z : V → Vec}
    (he : ε ≤ 1/32) (dim : Dim C (n+n+d))
    (bdry : On (bd C) fun s => (Wall n p s ∨ Wall n q s) ∧
        Fine p ε s ∧ Fine q ε s ∧ Tiny a s ∧ Tiny b s ∨ Wall d z s)
    (odd : degree ((bits n p ++ bits n q) ++ bits d z) C = 1) :
    degree (pair n p q a b t ++ bits d z) C = 1 := by
  refine Eq.trans (degree_change (by simpa using dim) (r:= (bits n p ++ bits n q) ++ bits d z)
    (by simp [Nat.add_assoc]) ?_) odd
  intro s hs
  rcases bdry s hs with ⟨h,f,g,i,j⟩|h
  · exact (pair_lock he f g i j h).imp_right fun eq => eq.swap.appL _ _ (by simp)
  · exact (common_wall h).imp_right fun eq => eq.appR _ _ (by simp)

end PairBoundary

section Near

variable {V W : Type} {n : ℕ} {s : List V} {ε δ : ℝ} {p q a b : V → Vec}
  {t : V → Dir} {x y z : Vec}

theorem Close.refl (x : Vec) (e : 0 ≤ ε) : Close ε x x := by
  intro i; simpa using e

theorem Close.mono (h : Close ε x y) (e : ε ≤ δ) : Close δ x y :=
  fun i => (h i).trans e

theorem Close.symm (h : Close ε x y) : Close ε y x := by
  intro i; rw [abs_sub_comm]; exact h i

theorem Close.trans (h : Close ε x y) (k : Close δ y z) : Close (ε+δ) x z := by
  intro i
  exact (abs_sub_le _ (y i) _).trans (add_le_add (h i) (k i))

theorem Close.sub {w : Vec} (h : Close ε x y) (k : Close δ z w) :
    Close (ε+δ) (x-z) (y-w) := by
  intro i
  rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (h i) (k i))

theorem Close.add {w : Vec} (h : Close ε x y) (k : Close δ z w) :
    Close (ε+δ) (x+z) (y+w) := by
  intro i
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (h i) (k i))

theorem Close.neg (h : Close ε x y) : Close ε (-x) (-y) := by
  intro i; rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg]; exact h.symm i

theorem Fine.mono (h : Fine p ε s) (e : ε ≤ δ) : Fine p δ s :=
  fun _ hx _ hy => (h _ hx _ hy).mono e

theorem Fine.subVec (h : Fine p ε s) (g : Fine q δ s) :
    Fine (fun x => p x - q x) (ε+δ) s :=
  fun _ hx _ hy => (h _ hx _ hy).sub (g _ hx _ hy)

theorem Fine.addVec (h : Fine p ε s) (g : Fine q δ s) :
    Fine (fun x => p x + q x) (ε+δ) s :=
  fun _ hx _ hy => (h _ hx _ hy).add (g _ hx _ hy)

theorem close_of_coords (e : 0 ≤ ε) (h : InBox n x) (g : InBox n y)
    (f : ∀ i < n, |x i - y i| ≤ ε) : Close ε x y := by
  intro i
  rcases lt_or_ge i n with hi|hi
  · exact f i hi
  · simpa [h.2 _ hi,g.2 _ hi] using e

theorem hit_tied {x : V} (h : Crosses (tied n p t) s) (fine : Fine p ε s)
    (hx : x ∈ s) {i : ℕ} (hi : i < n) : |p x i| ≤ ε :=
  crossed_close (f:=fun v => p v i) (g:=fun v => tieSign (p v i) (t v)) (x:=x)
    (fun _ => reads_tie _ _) (h _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
    (fun _ hy => fine _ hx _ hy i)

theorem pair_hit (fp : Fine p ε s) (fq : Fine q ε s) (fa : Fine a ε s)
    (fb : Fine b ε s) (cross : Crosses (pair n p q a b t) s)
    {x : V} (hx : x ∈ s) {i : ℕ} (hi : i < n) :
    |p x i - a x i| ≤ 4*ε ∧ |q x i - b x i| ≤ 4*ε := by
  have redF : Fine (red p q a b) (ε+ε+(ε+ε)) s :=
    (fp.subVec fa).addVec (fq.subVec fb)
  have blueF : Fine (blue p q a b) (ε+ε+(ε+ε)) s :=
    (fq.subVec fb).subVec (fp.subVec fa)
  unfold pair at cross
  have r := abs_le.mp (hit_bits cross.append_left redF hx hi)
  have u := abs_le.mp (hit_tied cross.append_right blueF hx hi)
  unfold red at r
  unfold blue at u
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith

end Near

section Symmetric

variable {V W : Type} {n : ℕ} {p q a b : V → Vec} {t : V → Dir} {u : V → V}

theorem tied_anti (h : ∀ v, p (u v) = -p v) (ht : ∀ v, t (u v) = opp (t v))
    (n : ℕ) : ∀ f ∈ tied n p t, Anti u f := by
  intro f hf
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
  intro x
  dsimp only
  rw [h, ht, Pi.neg_apply, tie_anti]

theorem pair_symm (hp : ∀ v, p (u v) = q v) (hq : ∀ v, q (u v) = p v)
    (ha : ∀ v, a (u v) = b v) (hb : ∀ v, b (u v) = a v)
    (ht : ∀ v, t (u v) = opp (t v)) (n : ℕ) :
    Equivariant u (pair n p q a b t) := by
  intro f hf
  rcases List.mem_append.mp hf with left|right
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp left
    have h (v) : red p q a b (u v) i = red p q a b v i := by
      unfold red
      rw [hp,hq,ha,hb,add_comm]
    intro x y
    dsimp only
    rw [h,h]
  · have h (v) : blue p q a b (u v) = -blue p q a b v := by
      funext i
      rw [Pi.neg_apply]
      unfold blue
      rw [hp,hq,ha,hb,neg_sub]
    exact (tied_anti h ht n f right).jumps

theorem bits_prod (n d : ℕ) (p : V → Vec) (q : W → Vec) :
    pull (Prod.fst : V × W → V) (bits n p) ++ pull Prod.snd (bits d q)
    = bits n (fun x => p x.1) ++ bits d (fun x => q x.2) := by
  rw [pull_bits,pull_bits];rfl

theorem wall_map {s : List V} {q : W → Vec} (f : V → W) :
    Wall n (q ∘ f) s ↔ Wall n q (s.map f) := by
  simp only [Wall, List.map_eq_nil_iff, List.forall_mem_map, comp_apply]

theorem fine_map {s : List V} {q : W → Vec} {ε : ℝ} (f : V → W) :
    Fine (q ∘ f) ε s ↔ Fine q ε (s.map f) := by
  simp only [Fine,List.forall_mem_map,comp_apply]

theorem inside_map {s : List V} {q : W → Vec} (f : V → W) :
    Inside n (q ∘ f) s ↔ Inside n q (s.map f) := by
  simp only [Inside,List.forall_mem_map,comp_apply]

theorem card_empty_of_source {s : List V} {w : List W} {f : W → V} (h : ∀ z ∈ w, f z ∈ s)
    (he : s = []) : w = [] := by
  subst s
  exact List.eq_nil_iff_forall_not_mem.mpr fun z hz => List.not_mem_nil (h z hz)

theorem Wall.pull {s : List V} {w : List W} {f : W → V} (h : Wall n p s)
    (hw : ∀ z ∈ w, f z ∈ s) : Wall n (p ∘ f) w := by
  rcases h with nil|⟨i,hi,c,hc,r⟩
  · exact Or.inl (card_empty_of_source hw nil)
  · exact Or.inr ⟨i,hi,c,hc,fun _ hz => r _ (hw _ hz)⟩

theorem Fine.pull {ε : ℝ} {s : List V} {w : List W} {f : W → V} (h : Fine p ε s)
    (hw : ∀ z ∈ w, f z ∈ s) : Fine (p ∘ f) ε w :=
  fun _ hx _ hy => h _ (hw _ hx) _ (hw _ hy)

end Symmetric

section Twin

abbrev Twin (V W : Type) := (V × V) × (W × Dir)
variable {V W : Type} {n j i : ℕ}

def leftV (x : Twin V W) := x.1.1
def rightV (x : Twin V W) := x.1.2
def baseV (x : Twin V W) := x.2.1
def dirV (x : Twin V W) := x.2.2
def mirror : Twin V W → Twin V W := Prod.map Prod.swap (Prod.map id opp)

def stage (C : Chain V) (B : Chain W) (j i : ℕ) :=
  boxProd (boxProd C C) (boxProd B (ladder j i))

theorem swap_stage (C : Chain V) (B : Chain W) (j i : ℕ) :
    push mirror (stage C B j i) = boxProd (boxProd C C) (boxProd B (push opp (ladder j i))) := by
  rw [stage,mirror,map_prod,swap_prod,map_prod,push_id]

theorem lower_stage {ε : ℝ} (e : 1 ≤ ε*2^j) (C : Chain V) (B : Chain W) (i : ℕ) :
    Lower mirror (stage C B j) i = boxProd (boxProd C C) (boxProd B (bd (ladder j i))) := by
  cases i with
  | zero => rw [Lower,ladder_zero,bd_single,prod_nil_right,map_zero]
  | succ i => rw [Lower,swap_stage,ladder_step e, map_add, map_add]; rfl

theorem rim_stage {ε : ℝ} (e : 1 ≤ ε*2^j) (C : Chain V) (B : Chain W) (i : ℕ) :
    Rim mirror (stage C B j) i =
       (boxProd (boxProd (bd C) C + boxProd C (bd C)) (boxProd B (ladder j i)) +
        boxProd (boxProd C C) (boxProd (bd B) (ladder j i))) +
       (mass (boxProd C C) * mass (boxProd B (ladder j i))) • atom [] := by
  rw [Rim,lower_stage e, stage,bd_prod,bd_prod C C,bd_prod B, map_add (boxProd (boxProd C C)),
    map_add (boxProd (boxProd C C)),map_smul,prod_nil_right,smul_zero,add_zero,
    map_add (boxProd (V:=V × V)),LinearMap.add_apply,map_smul,LinearMap.smul_apply,
    prod_nil_left,smul_zero,add_zero, ← add_assoc, add_right_comm _ (_ • atom []),
    add_assoc _ _ (boxProd (boxProd C C) _),twice,add_zero]

theorem stage_dim {C : Chain V} {B : Chain W} {d : ℕ} (h : Dim C n) (b : Dim B d)
    (j i : ℕ) : Dim (stage C B j i) (n+n+(i+d)) := by
  rw [Nat.add_comm i d]
  exact (h.prod h).prod (b.prod (ladder_dim j i))

theorem stage_odd {C : Chain V} {B : Chain W} {d : ℕ} {p : V → Vec} {z : W → Vec}
    (h : BoxCycle n p C) (b : BoxCycle d z B) (j : ℕ) :
    degree ((bits n (p ∘ leftV) ++ bits n (p ∘ rightV)) ++
      bits d (z ∘ baseV)) (stage C B j 0) = 1 := by
  let l := bits n p
  let m := bits d z
  have g := degree_prod (h.dim.prod h.dim) (b.dim.prod (ladder_dim j 0))
    (pull Prod.fst l ++ pull Prod.snd l)
    (pull Prod.fst m ++ pull Prod.snd []) (by simp [l]) (by simp [m,pull])
  rw [degree_prod h.dim h.dim _ _ (by simp [l]) (by simp [l]),
    degree_prod b.dim (ladder_dim j 0) _ _ (by simp [m]) (by simp),
    ladder_zero,degree_nil,mass_single] at g
  simp only [l,m,h.odd,b.odd,one_mul] at g
  simp only [pull, List.map_append,List.map_nil,List.append_nil,bits,List.map_map,comp_def] at g
  rw [stage,ladder_zero]
  exact g

end Twin

section Scene

variable {V W : Type} {n d j i : ℕ} {ε : ℝ} {C : Chain V} {B : Chain W}
  {p : V → Vec} {z : W → Vec}

theorem factors {s : List (V × W)} (h : (boxProd C B) s ≠ 0) :
    ∃ u, C u ≠ 0 ∧ ∃ v, B v ≠ 0 ∧ ShuffleOf u v s :=
  prod_on (A:=C) (B:=B)
    (P:=fun t => ∃ u, C u ≠ 0 ∧ ∃ v, B v ≠ 0 ∧ ShuffleOf u v t)
    (fun x hx y hy _ hw => ⟨x,hx,y,hy,hw⟩) _ h

theorem faces_origin {s : List V} (hs : bd C s ≠ 0) : ∃ w, C w ≠ 0 ∧ s ⊆ w :=
  bd_on (C:=C) (P:=fun t => ∃ w, C w ≠ 0 ∧ t ⊆ w)
    (fun w hw _ sub _ => ⟨w,hw,sub.subset⟩) s hs

def Projects (C : Chain V) (f : W → V) (s : List W) : Prop :=
  ∃ u, C u ≠ 0 ∧ ∀ x ∈ s, f x ∈ u

theorem Projects.inside {f : W → V} {s : List W} (h : Projects C f s)
    (hc : On C (Inside n p)) : Inside n (p ∘ f) s := by
  obtain ⟨u,hu,g⟩ := h
  exact fun _ hx => hc u hu _ (g _ hx)

theorem Projects.fine {f : W → V} {s : List W} (h : Projects C f s)
    (hc : On C (Fine p ε)) : Fine (p ∘ f) ε s := by
  obtain ⟨u,hu,g⟩ := h
  exact (hc u hu).pull g

theorem Projects.wall {f : W → V} {s : List W} (h : Projects (bd C) f s)
    (hc : On (bd C) (Wall n p)) : Wall n (p ∘ f) s := by
  obtain ⟨u,hu,g⟩ := h
  exact (hc u hu).pull g

theorem Projects.up {f : W → V} {s : List W} (h : Projects (bd C) f s) :
    Projects C f s := by
  obtain ⟨u,hu,g⟩ := h
  obtain ⟨v,hv,sub⟩ := faces_origin hu
  exact ⟨v,hv,fun _ hx => sub (g _ hx)⟩

theorem Projects.all {f : W → V} {s : List W} {P : V → Prop} (h : Projects C f s)
    (hc : On C (fun w => ∀ v ∈ w, P v)) : ∀ x ∈ s, P (f x) := by
  obtain ⟨u,hu,g⟩ := h
  exact fun _ hx => hc u hu _ (g _ hx)

structure Scene (C : Chain V) (B : Chain W) (j i : ℕ) (s : List (Twin V W)) : Prop where
  l : Projects C leftV s
  r : Projects C rightV s
  b : Projects B baseV s
  t : Projects (ladder j i) dirV s

theorem quad {D : Chain V} {s : List (Twin V W)}
    (hs : (boxProd (boxProd C D) (boxProd B (ladder j i))) s ≠ 0) :
    Projects C leftV s ∧ Projects D rightV s ∧ Projects B baseV s ∧
      Projects (ladder j i) dirV s := by
  obtain ⟨u,hu,v,hv,hw⟩ := factors hs
  obtain ⟨r,hr,t,ht,g⟩ := factors hu
  obtain ⟨a,ha,b,hb,f⟩ := factors hv
  exact ⟨⟨r,hr,fun _ hx => (g.2 _ (hw.2 _ hx).1).1⟩,
    ⟨t,ht,fun _ hx => (g.2 _ (hw.2 _ hx).1).2⟩,
    ⟨a,ha,fun _ hx => (f.2 _ (hw.2 _ hx).2).1⟩,
    ⟨b,hb,fun _ hx => (f.2 _ (hw.2 _ hx).2).2⟩⟩

theorem stage_scene : On (stage C B j i) (Scene C B j i) := by
  intro s hs
  obtain ⟨l,r,b,t⟩ := quad hs
  exact ⟨l,r,b,t⟩

theorem stage_sides (e : 1 ≤ ε * 2^j) (h : BoxCycle n p C) (f : BoxCycle d z B)
    (i : ℕ) : On (Rim mirror (stage C B j) i) fun s =>
      (Wall n (p ∘ leftV) s ∨ Wall n (p ∘ rightV) s) ∧ Scene C B j i s ∨ Wall d (z ∘ baseV) s := by
  rw [rim_stage e,map_add,LinearMap.add_apply]
  refine On.add (On.add (On.add ?_ ?_) ?_) ((On.single (.inr (.inl rfl))).smul _)
  · intro s hs
    obtain ⟨l,r,b,t⟩ := quad hs
    exact .inl ⟨.inl (l.wall h.wall),l.up,r,b,t⟩
  · intro s hs
    obtain ⟨l,r,b,t⟩ := quad hs
    exact .inl ⟨.inr (r.wall h.wall),l,r.up,b,t⟩
  · intro s hs
    obtain ⟨_,_,b,_⟩ := quad hs
    exact .inr (b.wall f.wall)

end Scene

section Coincide

variable {V W U : Type} {n d j i k : ℕ} {ε : ℝ} {C : Chain V} {B : Chain W}
  {p : V → Vec} {z : W → Vec}

def ask (A : W → Dir → Vec) (x : Twin V W) := A (baseV x) (dirV x)
def askOpp (A : W → Dir → Vec) (x : Twin V W) := A (baseV x) (opp (dirV x))

def couple (n : ℕ) (p : V → Vec) (A : W → Dir → Vec) : List (Twin V W → K) :=
  pair n (p ∘ leftV) (p ∘ rightV) (ask A) (askOpp A) dirV

def contrast (k : ℕ) (f : V → Vec) : List (Twin V W → K) :=
  tied k (fun x => f (leftV x) - f (rightV x)) dirV

@[simp] theorem length_couple (n : ℕ) (p : V → Vec) (A : W → Dir → Vec) :
    (couple n p A).length = n+n := length_pair _ _ _ _ _ _

@[simp] theorem length_contrast (k : ℕ) (f : V → Vec) :
    (contrast (W:=W) k f).length = k := length_tied _ _ _

theorem couple_symm (n : ℕ) (p : V → Vec) (A : W → Dir → Vec) :
    Equivariant mirror (couple n p A) := by
  refine pair_symm (p:=p ∘ leftV) (q:=p ∘ rightV) (a:=ask A) (b:=askOpp A)
    (u:=mirror) (t:=dirV) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ (fun _ => rfl) n
  intro v
  change A (baseV v) (opp (opp (dirV v))) = A (baseV v) (dirV v)
  rw [opp_opp]

theorem contrast_anti (k : ℕ) (f : V → Vec) :
    ∀ g ∈ contrast (W:=W) k f, Anti mirror g := by
  refine tied_anti (p:=fun x : Twin V W => f (leftV x) - f (rightV x)) (u:=mirror) (t:=dirV) ?_ (fun _ => rfl) k
  intro x
  exact (neg_sub (f (leftV x)) (f (rightV x))).symm

theorem stage_wall (e : 1 ≤ ε * 2^j)
    (h : BoxCycle n p C) (g : BoxCycle d z B) (fp : On C (Fine p ε)) {A : W → Dir → Vec}
    (small : ∀ i ≤ k, ∀ s, Scene C B j i s → Tiny (ask A) s ∧ Tiny (askOpp A) s)
    (i : ℕ) (hi : i ≤ k) : On (Rim mirror (stage C B j) i) fun s =>
      (Wall n (p ∘ leftV) s ∨ Wall n (p ∘ rightV) s) ∧
        Fine (p ∘ leftV) ε s ∧ Fine (p ∘ rightV) ε s ∧ Tiny (ask A) s ∧
          Tiny (askOpp A) s ∨ Wall d (z ∘ baseV) s := by
  exact (stage_sides e h g i).mono fun s hs =>
    hs.imp_left fun ⟨w,c⟩ => ⟨w,c.l.fine fp,c.r.fine fp,small i hi s c⟩

theorem coincide (e : 1 ≤ ε * 2^j) (he : ε ≤ 1/32)
    (h : BoxCycle n p C) (g : BoxCycle d z B) (fp : On C (Fine p ε)) {A : W → Dir → Vec}
    (small : ∀ i ≤ k, ∀ s, Scene C B j i s → Tiny (ask A) s ∧ Tiny (askOpp A) s)
    (f : V → Vec) (π : Twin V W → U) (b : U → Vec)
    (inv : ∀ x, π (mirror x) = π x) (proj : b ∘ π = z ∘ baseV)
    (P : List U → Prop)
    (carrier : ∀ s, Scene C B j k s → Crosses (couple n p A) s →
      Crosses (contrast k f) s → ∀ t : List (Twin V W), t.Sublist s →
        Inside d b (t.map π) ∧ P (t.map π)) :
    ∃ D, BoxCycle d b D ∧ On D P := by
  have side := stage_wall e h g fp small
  have bv : degree (couple n p A ++ pull π (bits d b)) (stage C B j 0) = 1 := by
    rw [pull_bits,proj]
    have s := side 0 (Nat.zero_le _)
    rw [Rim,Lower,add_zero] at s
    exact base_pair he (by simpa using stage_dim h.dim g.dim j 0) s (stage_odd h g j)
  have main := descend mirror π (stage C B j) (couple n p A) (contrast k f)
    (bits d b) (Wall d b) inv (couple_symm _ _ _) (contrast_anti _ _)
    (fun i _ => by simpa only [length_couple, length_bits] using stage_dim h.dim g.dim j i)
    bv (Or.inl rfl) (wall_sub _ _)
    (fun _ w => (common_wall w).imp_right Common.excludes)
    (by
      intro i hi s hs cr
      rw [length_contrast] at hi
      rw [← wall_map, proj]
      rcases side i hi s hs with ⟨w,hp,hq,ha,hb⟩|w
      · exact Or.inl (pair_off he hp hq ha hb w cr)
      · exact w)
  dsimp only at main
  rw [length_contrast,length_bits] at main
  let D := push π (cuts (couple n p A ++ contrast k f) (stage C B j k))
  have ok : On D (fun s => Inside d b s ∧ P s) := by
    apply push_on
    refine cuts_on _ ?_ ?_
    · intro s hs
      rw [stage_dim h.dim g.dim j k s hs, List.length_append,length_couple,length_contrast]
      omega
    · intro s hs cr t sub _
      exact carrier s (stage_scene _ hs) cr.append_left cr.append_right t sub
  exact ⟨D,⟨main.1,fun s hs => (ok s hs).1,main.2.1,main.2.2⟩,fun s hs => (ok s hs).2⟩

end Coincide

section Pack

variable {n d k : ℕ} {x y u v : Vec} {ε : ℝ}

def pack (d : ℕ) (x y : Vec) (i : ℕ) : ℝ := if i < d then x i else y (i-d)

def front (d : ℕ) (x : Vec) (i : ℕ) : ℝ := if i < d then x i else 0
def rest (d : ℕ) (x : Vec) (i : ℕ) : ℝ := x (d+i)

theorem split_vec (d : ℕ) (x : Vec) : pack d (front d x) (rest d x) = x := by
  funext i
  by_cases h : i < d
  · simp [pack,front,h]
  · simp [pack,rest,h,Nat.add_sub_of_le (not_lt.mp h)]

theorem front_pack (hx : InBox d x) (y : Vec) : front d (pack d x y) = x := by
  funext i
  by_cases h : i < d
  · simp [front,pack,h]
  · simp [front,h,hx.2 _ (not_lt.mp h)]

@[simp] theorem rest_pack (d : ℕ) (x y : Vec) : rest d (pack d x y) = y := by
  funext i; simp [rest,pack]

theorem InBox.pack (hx : InBox d x) (hy : InBox k y) : InBox (d+k) (OddDegree.pack d x y) := by
  constructor
  · intro i
    unfold OddDegree.pack
    split
    · exact hx.1 _
    · exact hy.1 _
  · intro i hi
    rw [OddDegree.pack,if_neg (by omega)]
    exact hy.2 _ (by omega)

theorem InBox.front (hx : InBox n x) (d : ℕ) : InBox d (OddDegree.front d x) := by
  constructor
  · intro i
    unfold OddDegree.front
    split
    · exact hx.1 _
    · simp
  · intro i hi; rw [OddDegree.front,if_neg (not_lt.mpr hi)]

theorem InBox.rest (hx : InBox (d+k) x) : InBox k (OddDegree.rest d x) :=
  ⟨fun _ => hx.1 _,fun _ hi => hx.2 _ (Nat.add_le_add_left hi d)⟩

theorem InBox.neg (hx : InBox n x) : InBox n (-x) := by
  constructor
  · intro i; simpa using hx.1 i
  · intro i hi; simp [hx.2 i hi]

theorem OnSphere.opp {t : Dir} (h : OnSphere k t) : OnSphere k (OddDegree.opp t) := by
  obtain ⟨i,hi,g⟩ := h.2
  exact ⟨h.1.neg,i,hi,by simpa using g⟩

theorem Close.pack (d : ℕ) (hx : Close ε x u) (hy : Close ε y v) :
    Close ε (OddDegree.pack d x y) (OddDegree.pack d u v) := by
  intro i
  unfold OddDegree.pack
  split
  · exact hx _
  · exact hy _

theorem Close.front (d : ℕ) (hx : Close ε x u) :
    Close ε (OddDegree.front d x) (OddDegree.front d u) := by
  intro i
  unfold OddDegree.front
  split
  · exact hx _
  · have e := (abs_nonneg _).trans (hx 0)
    simpa using e

theorem Close.rest (d : ℕ) (hx : Close ε x u) :
    Close ε (OddDegree.rest d x) (OddDegree.rest d u) := fun _ => hx _

def shrink (x : Vec) (i : ℕ) := x i / 8
def joinDir (d : ℕ) (x : Vec) (t : Dir) := shrink (pack d x t.val)

theorem InBox.shrink (h : InBox n x) : InBox n (OddDegree.shrink x) := by
  constructor
  · intro i
    rw [OddDegree.shrink,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 8)]
    linarith [h.1 i]
  · intro i hi; simp [OddDegree.shrink,h.2 _ hi]

theorem shrink_small (h : InBox n x) (i : ℕ) : |shrink x i| ≤ 1/8 := by
  rw [shrink,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 8)]
  linarith [h.1 i]

theorem Close.shrink (h : Close ε x u) :
    Close ε (OddDegree.shrink x) (OddDegree.shrink u) := by
  intro i
  rw [OddDegree.shrink,OddDegree.shrink,← sub_div,abs_div,
      abs_of_pos (by norm_num : (0:ℝ) < 8)]
  linarith [h i,abs_nonneg (x i-u i)]

theorem join_in {t : Dir} (hx : InBox d x) (ht : OnSphere k t) :
    InBox (d+(k+1)) (joinDir d x t) := (hx.pack ht.1).shrink

theorem join_close {t r : Dir} (h : Close ε x u) (a : Close ε t.val r.val) (d : ℕ) :
    Close ε (joinDir d x t) (joinDir d u r) := (h.pack d a).shrink

end Pack

section Rich

variable {V : Type} {d k n : ℕ} {ε δ ρ : ℝ} {x y u v : Vec}

def mid (x y : Vec) (i : ℕ) := (x i + y i) / 2
theorem mid_comm (x y : Vec) : mid x y = mid y x := funext fun _ => by rw [mid,mid,add_comm]

theorem InBox.mid (h : InBox k x) (g : InBox k y) : InBox k (OddDegree.mid x y) := by
  constructor
  · intro i
    rw [OddDegree.mid,abs_le]
    constructor <;> linarith [abs_le.mp (h.1 i),abs_le.mp (g.1 i)]
  · intro i hi; simp [OddDegree.mid,h.2 _ hi,g.2 _ hi]

theorem Close.mid (h : Close ε x u) (g : Close ε y v) :
    Close ε (OddDegree.mid x y) (OddDegree.mid u v) := by
  intro i
  rw [OddDegree.mid,OddDegree.mid,abs_le]
  constructor <;> linarith [abs_le.mp (h i),abs_le.mp (g i)]

theorem Close.mid_left (h : Close (ε+ε) x y) : Close ε x (OddDegree.mid x y) := by
  intro i
  rw [OddDegree.mid,abs_le]
  constructor <;> linarith [abs_le.mp (h i)]

theorem Close.mid_right (h : Close (ε+ε) x y) : Close ε y (OddDegree.mid x y) :=
  mid_comm y x ▸ h.symm.mid_left

/-- A relative cycle over d parameters with k output coordinates, of prescribed
mesh in both factors. Each point of the support obeys R. -/
structure Graph (d k : ℕ) (ε : ℝ) (R : Vec → Vec → Prop)
    (C : Chain (Vec × Vec)) : Prop where
  box : BoxCycle d Prod.fst C
  range : On C (Inside k Prod.snd)
  first : On C (Fine Prod.fst ε)
  second : On C (Fine Prod.snd ε)
  rel : On C fun s => ∀ x ∈ s, R x.1 x.2

def Around (d k : ℕ) (ρ : ℝ) (R : Vec → Vec → Prop) (p z : Vec) :=
  ∀ b u, InBox d b → InBox k u → Close ρ p b → Close ρ z u → R b u

def Rich (d k : ℕ) (R : Vec → Vec → Prop) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 < ε → ∃ C, Graph d k ε (Around d k ρ R) C

def Branch (d k : ℕ) (R : Vec → Vec → Prop) (p z : Vec) :=
  ∃ t, OnSphere k t ∧ R (joinDir d p t) z ∧ R (joinDir d p (opp t)) z

theorem Rich.point {R : Vec → Vec → Prop} (h : Rich 0 k R) :
    ∃ z, InBox k z ∧ R 0 z := by
  obtain ⟨ρ,hρ,a⟩ := h
  obtain ⟨C,g⟩ := a ρ hρ
  have ne : C ≠ 0 := fun e => by have := g.box.odd; simp [e] at this
  obtain ⟨s,hs⟩ := Finsupp.support_nonempty_iff.mpr ne
  replace hs := Finsupp.mem_support_iff.mp hs
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil s (by
    intro eq; have := g.box.dim s hs; simp [eq] at this)
  have p := g.box.inside s hs x hx
  have q := g.range s hs x hx
  have zero : x.1 = 0 := funext fun _ => p.2 _ (Nat.zero_le _)
  refine ⟨x.2,q,?_⟩
  rw [← zero]
  exact g.rel s hs x hx _ _ p q (.refl _ hρ.le) (.refl _ hρ.le)

def joint (f : V → Vec) (x : Twin V Vec) : Vec × Vec :=
  (baseV x, mid (f (leftV x)) (f (rightV x)))

theorem joint_invariant (f : V → Vec) (x : Twin V Vec) :
    joint f (mirror x) = joint f x := Prod.ext rfl (mid_comm _ _)

theorem contrast_close {s : List (Twin V Vec)} {f : V → Vec}
    (he : 0 ≤ ε) (l : Fine (f ∘ leftV) ε s) (r : Fine (f ∘ rightV) ε s)
    (hl : Inside k (f ∘ leftV) s) (hr : Inside k (f ∘ rightV) s)
    (h : Crosses (contrast k f) s) {x : Twin V Vec} (hx : x ∈ s) :
    Close ε (f (leftV x)) (joint f x).2 ∧ Close ε (f (rightV x)) (joint f x).2 := by
  have c : Close (ε+ε) (f (leftV x)) (f (rightV x)) :=
    close_of_coords (add_nonneg he he) (hl x hx) (hr x hx)
      (fun _ hi => hit_tied h (l.subVec r) hx hi)
  exact ⟨c.mid_left,c.mid_right⟩

end Rich

section Branches

abbrev Fork := Twin (Vec × Vec) Vec
variable {d k j i : ℕ} {ε ρ : ℝ} {C : Chain (Vec × Vec)} {s : List Fork}
  {R : Vec → Vec → Prop}

theorem Scene.base (a : Scene C (full j d) j i s) (e : 1 ≤ ε * 2^j) :
    Inside d baseV s ∧ Fine baseV ε s :=
  ⟨a.b.inside (full_cycle _ e).inside,a.b.fine (fun u hu => (full_mesh _ e u hu).2)⟩

theorem Scene.sphere (a : Scene C (full j d) j i s) (e : 1 ≤ ε * 2^j) (hi : i ≤ k) :
    (∀ x ∈ s, OnSphere k (dirV x)) ∧ Fine (Subtype.val ∘ dirV) ε s :=
  ⟨a.t.all (fun u hu => (ladder_mesh e hi u hu).1),
    a.t.fine (fun u hu => (ladder_mesh e hi u hu).2)⟩

theorem Scene.tiny (a : Scene C (full j d) j i s) (e : 1 ≤ ε * 2^j) (hi : i ≤ k) :
    Tiny (ask (joinDir d)) s ∧ Tiny (askOpp (joinDir d)) s := by
  have base := (a.base e).1
  have sphere := (a.sphere e hi).1
  exact ⟨fun x hx => shrink_small ((base x hx).pack (sphere x hx).1),
    fun x hx => shrink_small ((base x hx).pack (sphere x hx).opp.1)⟩

theorem Scene.direction (a : Scene C (full j d) j k s) (e : 1 ≤ ε * 2^j) :
    Fine (ask (joinDir d)) ε s ∧ Fine (askOpp (joinDir d)) ε s := by
  have base := (a.base e).2
  have sphere := (a.sphere e le_rfl).2
  exact ⟨fun _ hx _ hy => join_close (base _ hx _ hy) (sphere _ hx _ hy) _,
    fun _ hx _ hy => join_close (base _ hx _ hy) (sphere _ hx _ hy).neg _⟩

theorem Scene.near (a : Scene C (full j d) j k s) (e : 1 ≤ ε * 2^j) (he : 0 < ε)
    (g : Graph (d+(k+1)) k ε R C)
    (hc : Crosses (couple (d+(k+1)) Prod.fst (joinDir d)) s)
    {x : Fork} (hx : x ∈ s) :
    Close (4*ε) (leftV x).1 (joinDir d (baseV x) (dirV x)) ∧
    Close (4*ε) (rightV x).1 (joinDir d (baseV x) (opp (dirV x))) := by
  have t := (a.sphere e le_rfl).1 _ hx
  have b := (a.base e).1 _ hx
  obtain ⟨fa,fb⟩ := a.direction e
  have r {m : ℕ} (hm : m < d+(k+1)) := pair_hit (a.l.fine g.first) (a.r.fine g.first) fa fb hc hx hm
  exact ⟨close_of_coords (by positivity) (a.l.inside g.box.inside _ hx) (join_in b t)
      (fun _ hi => (r hi).1),
    close_of_coords (by positivity) (a.r.inside g.box.inside _ hx) (join_in b t.opp)
      (fun _ hi => (r hi).2)⟩

theorem Scene.branches (a : Scene C (full j d) j k s) (e : 1 ≤ ε * 2^j) (he : 0 < ε)
    (lim : 4*ε+ρ/2 ≤ ρ) (g : Graph (d+(k+1)) k ε (Around (d+(k+1)) k ρ R) C)
    (hc : Crosses (couple (d+(k+1)) Prod.fst (joinDir d)) s)
    (hz : Crosses (contrast k Prod.snd) s) {x : Fork} (hx : x ∈ s) :
    Around d k (ρ/2) (Branch d k R) (baseV x) (joint Prod.snd x).2 := by
  intro b z hb hz' bp zp
  have t := (a.sphere e le_rfl).1 _ hx
  obtain ⟨l,r⟩ := a.near e he g hc hx
  obtain ⟨u,v⟩ := contrast_close he.le (a.l.fine g.second) (a.r.fine g.second)
    (a.l.inside g.range) (a.r.inside g.range) hz hx
  have eq (w : Dir) : Close (ρ/2) (joinDir d (baseV x) w) (joinDir d b w) :=
    join_close bp (Close.refl _ (by linarith)) _
  have less : ε+ρ/2 ≤ ρ := by linarith
  refine ⟨dirV x,t,?_,?_⟩
  · exact (a.l.all (P:=fun y => Around _ _ _ R y.1 y.2) g.rel x hx) _ _
      (join_in hb t) hz' ((l.trans (eq _)).mono lim) ((u.trans zp).mono less)
  · exact (a.r.all (P:=fun y => Around _ _ _ R y.1 y.2) g.rel x hx) _ _
      (join_in hb t.opp) hz' ((r.trans (eq _)).mono lim) ((v.trans zp).mono less)

end Branches

section Double

variable {d k j i : ℕ} {ε ρ δ : ℝ} {C : Chain (Vec × Vec)} {s : List Fork}
  {R : Vec → Vec → Prop}

def Well (k : ℕ) (ε : ℝ) (R : Vec → Vec → Prop) (s : List (Vec × Vec)) :=
  Inside k Prod.snd s ∧ Fine Prod.fst ε s ∧ Fine Prod.snd ε s ∧ ∀ x ∈ s, R x.1 x.2

theorem Scene.combine (a : Scene C (full j d) j k s) (e : 1 ≤ ε * 2^j) (he : 0 < ε)
    (lim : 4*ε+ρ/2 ≤ ρ) (g : Graph (d+(k+1)) k ε (Around (d+(k+1)) k ρ R) C)
    (hc : Crosses (couple (d+(k+1)) Prod.fst (joinDir d)) s)
    (hz : Crosses (contrast k Prod.snd) s) {t : List Fork} (sub : t.Sublist s) :
    Inside d Prod.fst (t.map (joint Prod.snd)) ∧
      Well k ε (Around d k (ρ/2) (Branch d k R)) (t.map (joint Prod.snd)) := by
  obtain ⟨b,f⟩ := a.base e
  refine ⟨(inside_map _).mp (b.sub sub.subset), (inside_map _).mp ?_,
    (fine_map _).mp (f.sub sub.subset), (fine_map _).mp ?_, ?_⟩
  · intro x hx
    have u := sub.subset hx
    exact (a.l.inside g.range x u).mid (a.r.inside g.range x u)
  · intro x hx y hy
    have u := sub.subset hx
    have v := sub.subset hy
    exact (a.l.fine g.second x u y v).mid (a.r.fine g.second x u y v)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact a.branches e he lim g hc hz (sub.subset hx)

theorem Well.graph {C : Chain (Vec × Vec)} (h : BoxCycle d Prod.fst C)
    (w : On C (Well k ε R)) : Graph d k ε R C :=
  ⟨h,fun _ hs => (w _ hs).1,fun _ hs => (w _ hs).2.1,
    fun _ hs => (w _ hs).2.2.1, fun _ hs => (w _ hs).2.2.2⟩

theorem Graph.mono (g : Graph d k ε R C) (e : ε ≤ δ) : Graph d k δ R C :=
  ⟨g.box,g.range,fun _ hs => (g.first _ hs).mono e, fun _ hs => (g.second _ hs).mono e,g.rel⟩

theorem Rich.branch (h : Rich (d+(k+1)) k R) : Rich d k (Branch d k R) := by
  obtain ⟨ρ,hρ,h⟩ := h
  refine ⟨ρ/2,by positivity,?_⟩
  intro δ hδ
  let ε := min δ (min (ρ/8) (1/32))
  have he : 0 < ε := by unfold ε; positivity
  have le := min_le_left δ (min (ρ/8) (1/32))
  have he' : ε ≤ ρ/8 := (min_le_right _ _).trans (min_le_left _ _)
  have top : ε ≤ 1/32 := (min_le_right _ _).trans (min_le_right _ _)
  have lim : 4*ε+ρ/2 ≤ ρ := by linarith
  obtain ⟨C,g⟩ := h ε he
  obtain ⟨j,hj⟩ := mesh_exists he
  obtain ⟨D,b,w⟩ := coincide (k:=k) (A:=joinDir d) hj top g.box (full_cycle d hj) g.first
    (fun _ hi _ a => a.tiny hj hi) Prod.snd (joint Prod.snd) Prod.fst
    (joint_invariant _) rfl (Well k ε (Around d k (ρ/2) (Branch d k R)))
    (fun _ a hc hz _ sub => a.combine hj he lim g hc hz sub)
  exact ⟨D,(Well.graph b w).mono le⟩

end Double

section JointBox

variable {V W : Type} {n d k : ℕ} {p q : V → Vec} {f : W → Vec}
  {C : Chain V} {B : Chain W}

structure JointBox (n d : ℕ) (p q : V → Vec) (C : Chain V) : Prop where
  dim : Dim C (n+d)
  l : On C (Inside n p)
  r : On C (Inside d q)
  wall : On (bd C) (fun s => Wall n p s ∨ Wall d q s)
  odd : degree (bits n p ++ bits d q) C = 1

theorem BoxCycle.product (h : BoxCycle n p C) (g : BoxCycle d f B) :
    JointBox n d (p ∘ Prod.fst) (f ∘ Prod.snd) (boxProd C B) := by
  refine ⟨h.dim.prod g.dim,prod_on ?_,prod_on ?_,?_,?_⟩
  · intro u hu _ _ _ hw x hx
    exact h.inside u hu _ (hw.2 x hx).1
  · intro _ _ v hv _ hw x hx
    exact g.inside v hv _ (hw.2 x hx).2
  · rw [bd_prod]
    refine On.add (On.add (prod_on ?_) (prod_on ?_)) ((On.single (.inl (.inl rfl))).smul _)
    · intro u hu _ _ _ hw
      exact .inl ((h.wall u hu).pull (fun _ hx => (hw.2 _ hx).1))
    · intro _ _ v hv _ hw
      exact .inr ((g.wall v hv).pull (fun _ hx => (hw.2 _ hx).2))
  · rw [← pull_bits,← pull_bits,degree_prod h.dim g.dim _ _ (by simp) (by simp),
      h.odd,g.odd,one_mul]

theorem split_bits (n d : ℕ) (p : V → Vec) :
    bits (n+d) p = bits n (front n ∘ p) ++ bits d (rest n ∘ p) := by
  unfold bits
  rw [List.range_add,List.map_append,List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    exact funext fun v => by simp [front,List.mem_range.mp hi]

theorem split_wall {s : List V} (h : Wall (n+d) p s) :
    Wall n (front n ∘ p) s ∨ Wall d (rest n ∘ p) s := by
  rcases h with nil|⟨i,hi,c,a,he⟩
  · exact .inl (.inl nil)
  rcases lt_or_ge i n with h|h
  · exact .inl (.inr ⟨i,h,c,a,fun x hx => by simp [front,h,he x hx]⟩)
  · exact .inr (.inr ⟨i-n,by omega,c,a,fun x hx => by
      simp [rest,Nat.add_sub_of_le h,he x hx]⟩)

theorem BoxCycle.split (h : BoxCycle (n+d) p C) :
    JointBox n d (front n ∘ p) (rest n ∘ p) C := by
  refine ⟨h.dim,fun _ hs _ hx => (h.inside _ hs _ hx).front _,
    fun _ hs _ hx => (h.inside _ hs _ hx).rest, fun _ hs => split_wall (h.wall _ hs),?_⟩
  rw [← split_bits,h.odd]

theorem BoxCycle.map (h : BoxCycle n p C) (a : V → W)
    (e : f ∘ a = p) : BoxCycle n f (push a C) := by
  subst p
  refine ⟨h.dim.push _,push_on _ (fun _ hs => (inside_map a).mp (h.inside _ hs)),?_,?_⟩
  · rw [bd_push]
    exact push_on _ fun _ hs => (wall_map a).mp (h.wall _ hs)
  · rw [degree_push,pull_bits,h.odd]

theorem BoxCycle.exists {C : Chain V} (h : BoxCycle n p C) : ∃ s, C s ≠ 0 ∧ ∃ x, x ∈ s := by
  have ne : C ≠ 0 := fun e => by have := h.odd; simp [e] at this
  obtain ⟨s,hs⟩ := Finsupp.support_nonempty_iff.mpr ne
  replace hs := Finsupp.mem_support_iff.mp hs
  exact ⟨s,hs,List.exists_mem_of_ne_nil s (by intro eq; have := h.dim s hs; simp [eq] at this)⟩

end JointBox

section TargetSlice

variable {V W : Type} {n d k : ℕ} {p q f : V → Vec}
  {C : Chain V} {ε δ : ℝ} {s : List V}

def Inner (x : Vec) := ∀ i, |x i| ≤ 1/2
def MovedWall (n : ℕ) (p f : V → Vec) (s : List V) :=
  ∃ i < n, ∃ a : ℝ, |a| = 1 ∧ ∀ v ∈ s, p v i = a ∧ |f v i| ≤ 1/2

theorem MovedWall.lock (h : MovedWall n p f s) :
    Common (bits n p) (bits n (fun v => p v - f v)) s := by
  obtain ⟨i,hi,a,ha,h⟩ := h
  refine common_bits hi ⟨sign a,?_⟩
  intro v hv
  obtain ⟨eq,hh⟩ := h v hv
  dsimp only
  rw [Pi.sub_apply,eq]
  refine ⟨rfl,?_⟩
  rcases (abs_eq zero_le_one).mp ha with rfl|rfl
  · exact ((reads_sign _).2 (by linarith [abs_le.mp hh])).trans
      ((reads_sign _).2 zero_lt_one).symm
  · exact ((reads_sign _).1 (by linarith [abs_le.mp hh])).trans
      ((reads_sign _).1 (by norm_num)).symm

theorem moved_relative (n : ℕ) (p f : V → Vec) :
    Relative (MovedWall n p f) (bits n (fun v => p v - f v)) := by
  refine ⟨?_,fun _ h => h.lock.swap.excludes⟩
  rintro _ ⟨i,hi,x,hx,h⟩ t sub
  exact ⟨i,hi,x,hx,fun _ hy => h _ (sub.subset hy)⟩

theorem JointBox.moved (h : JointBox n d p q C)
    (bound : On C (fun s => ∀ x ∈ s, Inner (f x))) :
    On (bd C) fun s => MovedWall n p f s ∨ Wall d q s := by
  intro s hs
  rcases h.wall s hs with (nil|⟨i,hi,a,hg,r⟩)|w
  · exact .inr (.inl nil)
  · obtain ⟨t,ht,sub⟩ := faces_origin hs
    exact .inl ⟨i,hi,a,hg,fun x hx => ⟨r x hx,bound _ ht _ (sub hx) i⟩⟩
  · exact .inr w

theorem JointBox.slice (h : JointBox n d p q C)
    (bound : On C (fun s => ∀ x ∈ s, Inner (f x)))
    (P : List V → Prop)
    (hit : ∀ s, C s ≠ 0 → Crosses (bits n (fun v => p v - f v)) s →
      ∀ t : List V, t.Sublist s → P t) :
    ∃ D, BoxCycle d q D ∧ On D P := by
  let g := bits n (fun v => p v - f v)
  have w := h.moved bound
  have odd : degree (g ++ bits d q) C = 1 := by
    refine Eq.trans (degree_change (by simpa [g] using h.dim)
      (r:=bits n p ++ bits d q) (by simp [g]) ?_) h.odd
    intro s hs
    rcases w s hs with l|r
    · exact .inr (l.lock.swap.appL _ _ (by simp [g]))
    · exact (common_wall r).imp_right fun e => e.appR _ _ (by simp [g])
  have dim : Dim C (g.length + (bits d q).length) := by simpa [g] using h.dim
  obtain ⟨a,b,c⟩ := slice_cycle dim (moved_relative n p f) (wall_sub _ _) (.inl rfl) w odd
  have master : On (cuts g C) (fun t => Inside d q t ∧ P t) := by
    refine cuts_on _ (fun s hs => by rw [dim s hs]; omega) ?_
    intro s hs cr t sub _
    exact ⟨(h.r _ hs).sub sub.subset,hit s hs cr t sub⟩
  exact ⟨_,⟨by rwa [length_bits] at a, fun _ hs => (master _ hs).1,b,c⟩,
    fun _ hs => (master _ hs).2⟩

theorem near_target (e : 0 ≤ ε) (h : Inside n p s) (g : Inside n f s)
    (pf : Fine (fun v => p v - f v) ε s)
    (hc : Crosses (bits n (fun v => p v - f v)) s) :
    ∀ x ∈ s, Close ε (p x) (f x) :=
  fun _ hx => close_of_coords e (h _ hx) (g _ hx) (fun _ hi => hit_bits hc pf hx hi)

theorem JointBox.target (h : JointBox n d p q C)
    (bound : On C (fun s => ∀ x ∈ s, Inner (f x)))
    (inside : On C (Inside n f)) (fp : On C (Fine p ε)) (ff : On C (Fine f δ))
    (e : 0 ≤ ε+δ) (P : List V → Prop)
    (hit : ∀ s, C s ≠ 0 → (∀ x ∈ s, Close (ε+δ) (p x) (f x)) →
      ∀ t : List V, t.Sublist s → P t) :
    ∃ D, BoxCycle d q D ∧ On D P :=
  h.slice bound P fun s hs hc => hit s hs (near_target e (h.l _ hs) (inside _ hs)
    ((fp _ hs).subVec (ff _ hs)) hc)

end TargetSlice

section Universal

variable {V W : Type} {d n k j : ℕ} {C : Chain (Vec × Vec)} {ε ρ τ : ℝ}
  {f : Vec → Vec} {R : Vec → Vec → Prop}

def Regular (d : ℕ) (f : Vec → Vec) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y, InBox d x → InBox d y →
    Close δ x y → Close ε (f x) (f y)

def Approx (τ : ℝ) (R : Vec → Vec → Prop) (x y : Vec) :=
  ∃ u v, R u v ∧ Close τ u x ∧ Close τ v y

def Many (n k : ℕ) (R : Vec → Vec → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C, Graph n k ε R C

abbrev PullV := (Vec × Vec) × Vec
def inputV (x : PullV) := x.1.1
def outputV (x : PullV) := x.1.2
def argV (x : PullV) := x.2
def readV (x : PullV) := (argV x,outputV x)

theorem prod_left_fine {D : Chain V} {E : Chain W} {g : V → Vec} (a : On D (Fine g ε)) :
    On (boxProd D E) (Fine (g ∘ Prod.fst) ε) :=
  prod_on (fun u hu _ _ _ hw => (a u hu).pull (fun _ hx => (hw.2 _ hx).1))

theorem prod_right_fine {D : Chain V} {E : Chain W} {g : W → Vec} (a : On E (Fine g ε)) :
    On (boxProd D E) (Fine (g ∘ Prod.snd) ε) :=
  prod_on (fun _ _ u hu _ hw => (a u hu).pull (fun _ hx => (hw.2 _ hx).2))

theorem prod_left_all {D : Chain V} {E : Chain W} {P : V → Prop}
    (a : On D (fun s => ∀ x ∈ s, P x)) :
    On (boxProd D E) (fun s => ∀ z ∈ s, P z.1) :=
  prod_on (fun _ hu _ _ _ hw _ hx => a _ hu _ (hw.2 _ hx).1)

theorem move_param (ht : 0 < τ) (he : 0 < ε) (e1 : ε ≤ τ/4) (e2 : ε ≤ ρ)
    (e : 1 ≤ ε * 2^j) (g : Graph n k ε R C)
    (ins : ∀ x, InBox d x → InBox n (f x) ∧ Inner (f x))
    (uc : ∀ x y, InBox d x → InBox d y → Close ρ x y → Close (τ/4) (f x) (f y)) :
    ∃ D, Graph d k ε (Around d k (min ρ τ)
      (fun b z => Approx τ R (f b) z)) D := by
  have box : JointBox n d inputV argV (boxProd C (full j d)) :=
    g.box.product (full_cycle d e)
  have sb : On (boxProd C (full j d)) (Fine argV ε) :=
    prod_right_fine (g:=id) (fun s hs => (full_mesh d e s hs).2)
  have param : On (boxProd C (full j d)) (Fine (f ∘ argV) (τ/4)) :=
    fun s hs _ hx _ hy => uc _ _ (box.r _ hs _ hx) (box.r _ hs _ hy) ((sb s hs _ hx _ hy).mono e2)
  have out : On (boxProd C (full j d)) (Inside k outputV) := prod_left_all (P:=fun x : Vec × Vec => InBox k x.2) g.range
  have mesh : On (boxProd C (full j d)) (Fine outputV ε) := prod_left_fine g.second
  have rel : On (boxProd C (full j d)) (fun s => ∀ x ∈ s, R (inputV x) (outputV x)) :=
    prod_left_all (P:=fun x : Vec × Vec => R x.1 x.2) g.rel
  let P := Well k ε (Around d k (min ρ τ) (fun b z => Approx τ R (f b) z))
  have carrier : ∀ s, (boxProd C (full j d)) s ≠ 0 →
      (∀ x ∈ s, Close (ε+τ/4) (inputV x) ((f ∘ argV) x)) →
        ∀ t : List PullV, t.Sublist s → P (t.map readV) := by
    intro s hs near t sub
    refine ⟨(inside_map _).mp ((out _ hs).sub sub.subset),
      (fine_map _).mp ((sb _ hs).sub sub.subset),(fine_map _).mp ((mesh _ hs).sub sub.subset),?_⟩
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    have hv' := sub.subset hv
    intro b z hb _ hp hq
    refine ⟨inputV v, outputV v, rel _ hs _ hv',?_,hq.mono (min_le_right _ _)⟩
    have u := uc _ _ (box.r _ hs _ hv') hb (hp.mono (min_le_left _ _))
    exact ((near _ hv').trans u).mono (by linarith)
  obtain ⟨D,b,hp⟩ := box.target
    (fun s hs _ hx => (ins _ (box.r s hs _ hx)).2)
    (fun s hs _ hx => (ins _ (box.r s hs _ hx)).1)
    (prod_left_fine g.first) param (by positivity) (fun t => P (t.map readV)) carrier
  exact ⟨_,Well.graph (b.map readV rfl) (push_on _ hp)⟩

theorem Many.pullback (h : Many n k R) (g : Regular d f)
    (ins : ∀ x, InBox d x → InBox n (f x) ∧ Inner (f x)) (ht : 0 < τ) :
    Rich d k (fun b z => Approx τ R (f b) z) := by
  obtain ⟨ρ,hρ,r⟩ := g (τ/4) (by positivity)
  refine ⟨min ρ τ,by positivity,?_⟩
  intro δ hδ
  let ε := min δ (min (τ/4) ρ)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨C,c⟩ := h ε he
  obtain ⟨j,e⟩ := mesh_exists he
  obtain ⟨D,a⟩ := move_param ht he ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) e c ins r
  exact ⟨D,a.mono (min_le_left _ _)⟩

end Universal

section Game

variable {X I : Type} {n d k : ℕ} {R : Vec → Vec → Prop} {τ : ℝ}

def expand (x : Vec) (i : ℕ) := 8*x i

@[simp] theorem expand_shrink (x : Vec) : expand (shrink x) = x := by
  funext i; unfold expand shrink; ring

theorem expand_front {x : Vec} (h : InBox d x) (t : Dir) :
    expand (front d (joinDir d x t)) = x := by
  rw [joinDir,show front d (shrink (pack d x t.val)) = shrink (front d (pack d x t.val)) by
    funext i; by_cases a : i < d <;> simp [front,shrink,a],expand_shrink,front_pack h]

theorem expand_rest (d : ℕ) (x : Vec) (t : Dir) :
    expand (rest d (joinDir d x t)) = t.val := by
  rw [joinDir,show rest d (shrink (pack d x t.val)) = shrink (rest d (pack d x t.val)) from rfl,
    expand_shrink,rest_pack]

/-- The same direction must work for the two continuations at each node.
Later choices may depend on the entire history. -/
def Win (step : I → X → Vec → X) (k : ℕ) (P : X → Prop) : List I → X → Prop
  | [], x => P x
  | i :: l, x => ∃ t, OnSphere k t ∧ Win step k P l (step i x t.val) ∧
      Win step k P l (step i x (-t.val))

theorem Win.mono {step : I → X → Vec → X} {P Q : X → Prop} {l : List I} {x : X}
    (h : Win step k P l x) (m : ∀ x, P x → Q x) : Win step k Q l x := by
  induction l generalizing x with
  | nil => exact m x h
  | cons i l ih =>
    obtain ⟨t,ht,a,b⟩ := h
    exact ⟨t,ht,ih a,ih b⟩

def advance (step : I → X → Vec → X) (i : I) (d : ℕ) (f : Vec → X) (p : Vec) :=
  step i (f (expand (front d p))) (expand (rest d p))

theorem advance_join (step : I → X → Vec → X) (i : I) (f : Vec → X)
    {p : Vec} (hp : InBox d p) (t : Dir) :
    advance step i d f (joinDir d p t) = step i (f p) t.val := by
  rw [advance,expand_front hp,expand_rest]

theorem Rich.imp {S : Vec → Vec → Prop} (h : Rich d k R)
    (m : ∀ b z, InBox d b → R b z → S b z) : Rich d k S := by
  obtain ⟨ρ,hρ,r⟩ := h
  refine ⟨ρ,hρ,?_⟩
  intro ε he
  obtain ⟨C,g⟩ := r ε he
  exact ⟨C,g.box,g.range,g.first,g.second,fun s hs x hx b z hb hz cb cz =>
    m b z hb (g.rel s hs x hx b z hb hz cb cz)⟩

theorem Many.play (h : Many n k R) (ht : 0 < τ)
    (step : I → X → Vec → X) (label : X → Vec)
    (ins : ∀ x, InBox n (label x) ∧ Inner (label x))
    (T : (Vec → X) → Prop) (uc : ∀ f, T f → ∀ d, Regular d (label ∘ f))
    (stable : ∀ f, T f → ∀ i d, T (advance step i d f))
    (l : List I) (f : Vec → X) (hf : T f) (d : ℕ) :
    Rich d k (fun b z => Win step k (fun x => Approx τ R (label x) z) l (f b)) := by
  induction l generalizing f d with
  | nil => exact h.pullback (uc f hf d) (fun x _ => ins (f x)) ht
  | cons i l ih =>
    refine (ih _ (stable f hf i d) (d+(k+1))).branch.imp ?_
    rintro b z hb ⟨t,hg,g₁,g₂⟩
    rw [advance_join step i f hb] at g₁ g₂
    exact ⟨t,hg,g₁,g₂⟩

end Game

section Cont

variable {d n k : ℕ} {x y : Vec} {ε : ℝ} {X : Type} [TopologicalSpace X]

def restrict (n : ℕ) (x : Vec) (i : Fin n) := x i.val
def pad (n : ℕ) (x : Fin n → ℝ) (i : ℕ) := if h : i < n then x ⟨i,h⟩ else 0

@[simp] theorem restrict_pad (n : ℕ) (x : Fin n → ℝ) : restrict n (pad n x) = x := by
  funext i; simp [restrict,pad]

theorem pad_restrict (h : InBox n x) : pad n (restrict n x) = x := by
  funext i
  by_cases e : i < n
  · simp [pad,restrict,e]
  · simp [pad,e,h.2 _ (not_lt.mp e)]

theorem continuous_pad (n : ℕ) : Continuous (pad n) := by
  apply continuous_pi
  intro i
  by_cases h : i < n
  · simp only [pad,dif_pos h]; exact continuous_apply _
  · simp only [pad,dif_neg h]; exact continuous_const

theorem continuous_restrict (n : ℕ) : Continuous (restrict n) :=
  continuous_pi fun i => continuous_apply i.val

theorem InBox.restrict_mem (h : InBox n x) :
    restrict n x ∈ Set.Icc (fun _ => -1) (fun _ => 1) :=
  ⟨fun i => (abs_le.mp (h.1 i)).1,fun i => (abs_le.mp (h.1 i)).2⟩

theorem Close.dist (h : Close ε x y) (n : ℕ) :
    Dist.dist (restrict n x) (restrict n y) ≤ ε := by
  rw [dist_pi_le_iff ((abs_nonneg _).trans (h 0))]
  intro i
  rw [Real.dist_eq]
  exact h _

theorem close_of_dist (e : 0 ≤ ε) (hx : InBox n x) (hy : InBox n y)
    (h : dist (restrict n x) (restrict n y) ≤ ε) : Close ε x y := by
  apply close_of_coords e hx hy
  intro i hi
  have r := (dist_pi_le_iff e).mp h ⟨i,hi⟩
  rw [Real.dist_eq] at r
  exact r

theorem regular_cont (d : ℕ) {f : Vec → Vec} (h : Continuous f)
    (b : ∀ x, InBox d x → InBox n (f x)) : Regular d f := by
  let S := Set.Icc (fun _ : Fin d => (-1:ℝ)) (fun _ => (1:ℝ))
  let g := restrict n ∘ (f ∘ pad d)
  have c : Continuous g := (continuous_restrict _).comp (h.comp (continuous_pad d))
  have a : IsCompact S := isCompact_Icc
  intro ε he
  obtain ⟨δ,hd,r⟩ := Metric.uniformContinuousOn_iff_le.mp
    (a.uniformContinuousOn_of_continuous c.continuousOn) ε he
  refine ⟨δ,hd,?_⟩
  intro x y hx hy ne
  have z := r _ hx.restrict_mem _ hy.restrict_mem (ne.dist d)
  simp only [g, comp_apply,pad_restrict hx,pad_restrict hy] at z
  exact close_of_dist he.le (b x hx) (b y hy) z

theorem continuous_front (d : ℕ) : Continuous (front d) := by
  apply continuous_pi
  intro i
  by_cases h : i < d
  · simp only [front,if_pos h]; exact continuous_apply _
  · simp only [front,if_neg h]; exact continuous_const

theorem continuous_rest (d : ℕ) : Continuous (rest d) :=
  continuous_pi fun i => continuous_apply (d+i)

theorem continuous_expand : Continuous expand := by
  apply continuous_pi
  intro i
  exact continuous_const.mul (continuous_apply i)

end Cont

section Tree

variable {X I : Type} [TopologicalSpace X] {d n k : ℕ} {R : Vec → Vec → Prop} {τ : ℝ}

theorem advance_cont {step : I → X → Vec → X} (cs : ∀ i, Continuous (uncurry (step i)))
    (f : Vec → X) (hf : Continuous f) (i : I) (d : ℕ) :
    Continuous (advance step i d f) := by
  have hl := hf.comp (continuous_expand.comp (continuous_front d))
  have hr := continuous_expand.comp (continuous_rest d)
  exact (cs i).comp (hl.prodMk hr)

/-- Any finite sequence of continuous splitting rules admits a binary tree
in which every final state hits the same approximate output of the correspondence.
The allowed split directions form the boundary of a (k+1)-cube. -/
theorem Many.win (h : Many n k R) (ht : 0 < τ)
    {step : I → X → Vec → X} {label : X → Vec}
    (cs : ∀ i, Continuous (uncurry (step i))) (cl : Continuous label)
    (ins : ∀ x, InBox n (label x) ∧ Inner (label x))
    (l : List I) (start : X) :
    ∃ z, InBox k z ∧ Win step k (fun x => Approx τ R (label x) z) l start := by
  have uc : ∀ f : Vec → X, Continuous f → ∀ d, Regular d (label ∘ f) :=
    fun _ hf d => regular_cont d (cl.comp hf) (fun _ _ => (ins _).1)
  exact (h.play ht step label ins Continuous uc (advance_cont cs) l
    (fun _ => start) continuous_const 0).point

end Tree

section Gram

abbrev Coord (ι : Type) := ι → ℝ
abbrev Gram (ι : Type) := ι → ι → ℝ

variable {ι : Type} [Fintype ι]

def dot (x y : Coord ι) := ∑ i, x i * y i
def sqN (x : Coord ι) := dot x x
def mv (Q : Gram ι) (x : Coord ι) (i : ι) := dot (Q i) x
def qform (Q : Gram ι) (x : Coord ι) := dot x (mv Q x)
def tr (Q : Gram ι) := ∑ i, Q i i
def basis (i : ι) (j : ι) : ℝ := if j = i then 1 else 0
def ident (ι : Type) : Gram ι := basis
def down (Q : Gram ι) (c : ℝ) (u : Coord ι) (i j : ι) := Q i j - c * u i * u j
def Below (Q R : Gram ι) : Prop := ∀ x, qform Q x ≤ qform R x

structure Good (Q : Gram ι) : Prop where
  symm : ∀ i j, Q i j = Q j i
  pos : ∀ x, 0 ≤ qform Q x
  upper : ∀ x, qform Q x ≤ sqN x

variable (Q : Gram ι) (x y z : Coord ι) (c : ℝ)

theorem dot_symm : dot x y = dot y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem dot_add : dot x (y+z) = dot x y + dot x z := by simp [dot,mul_add,sum_add_distrib]

theorem dot_sub : dot x (y-z) = dot x y - dot x z := by simp [dot,mul_sub,sum_sub_distrib]

theorem dot_mul : dot x (c • y) = c * dot x y := by
  simp only [dot, Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem dot_add_l : dot (x+y) z = dot x z + dot y z := by
  rw [dot_symm,dot_add,dot_symm x,dot_symm y]

theorem dot_sub_l : dot (x-y) z = dot x z - dot y z := by
  rw [dot_symm,dot_sub,dot_symm x,dot_symm y]

theorem dot_mul_l : dot (c • x) y = c * dot x y := by
  rw [dot_symm,dot_mul,dot_symm]

@[simp] theorem dot_zero : dot x 0 = 0 := by simp [dot]
@[simp] theorem zero_dot : dot 0 x = 0 := by simp [dot]

@[simp] theorem dot_basis (i : ι) : dot x (basis i) = x i := by
  simp [dot,basis]

@[simp] theorem basis_dot (i : ι) : dot (basis i) x = x i := by rw [dot_symm,dot_basis]

@[simp] theorem sqN_basis (i : ι) : sqN (basis i) = 1 := by simp [sqN,basis,dot]

@[simp] theorem sqN_zero : sqN (0 : Coord ι) = 0 := by simp [sqN]

theorem sqN_nonneg : 0 ≤ sqN x := sum_nonneg fun _ _ => mul_self_nonneg _

theorem sqN_mul : sqN (c • x) = c^2 * sqN x := by
  rw [sqN,dot_mul_l,dot_mul,sqN,pow_two,mul_assoc]

theorem sqN_add : sqN (x+y) = sqN x + 2*dot x y + sqN y := by
  rw [sqN,dot_add_l,dot_add,dot_add,dot_symm y x,sqN,sqN]; ring

theorem sqN_sub : sqN (x-y) = sqN x - 2*dot x y + sqN y := by
  rw [sqN,dot_sub_l,dot_sub,dot_sub,dot_symm y x,sqN,sqN]; ring

theorem sqN_add_le : sqN (x+y) ≤ 2*(sqN x + sqN y) := by
  have h := sqN_nonneg (x-y)
  rw [sqN_sub] at h
  rw [sqN_add]
  linarith

theorem sqN_sub_le : sqN (x-y) ≤ 2*(sqN x + sqN y) := by
  have h := sqN_nonneg (x+y)
  rw [sqN_add] at h
  rw [sqN_sub]
  linarith

theorem mv_add : mv Q (x+y) = mv Q x + mv Q y := funext fun _ => dot_add _ _ _
theorem mv_sub : mv Q (x-y) = mv Q x - mv Q y := funext fun _ => dot_sub _ _ _
theorem mv_mul : mv Q (c • x) = c • mv Q x := funext fun _ => dot_mul _ _ _
@[simp] theorem mv_ident : mv (ident ι) x = x := funext fun _ => basis_dot _ _
@[simp] theorem qform_ident : qform (ident ι) x = sqN x := by rw [qform,mv_ident,sqN]

theorem mv_basis (i j : ι) : mv Q (basis i) j = Q j i := dot_basis _ _
@[simp] theorem qform_basis (i : ι) : qform Q (basis i) = Q i i := by
  rw [qform,basis_dot,mv_basis]

theorem qform_mul : qform Q (c • x) = c^2 * qform Q x := by
  rw [qform,mv_mul,dot_mul_l,dot_mul,qform,pow_two,mul_assoc]

@[simp] theorem tr_ident : tr (ident ι) = Fintype.card ι := by simp [tr,ident,basis]

theorem good_ident : Good (ident ι) := by
  refine ⟨fun i j => ?_,fun v => by rw [qform_ident]; exact sqN_nonneg _,fun v => le_of_eq (qform_ident _)⟩
  simp [ident,basis,eq_comm]

end Gram

section Form

variable {ι : Type} [Fintype ι] {Q R S : Gram ι} {x y : Coord ι}

theorem Good.swap (h : Good Q) (x y : Coord ι) : dot y (mv Q x) = dot x (mv Q y) := by
  simp only [mv,dot,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [h.symm j i]
  ring

theorem Good.add (h : Good Q) (x y : Coord ι) :
    qform Q (x+y) = qform Q x + 2*dot x (mv Q y) + qform Q y := by
  rw [qform,mv_add,dot_add_l,dot_add,dot_add,h.swap x y,qform,qform];ring

theorem Good.sub (h : Good Q) (x y : Coord ι) :
    qform Q (x-y) = qform Q x - 2*dot x (mv Q y) + qform Q y := by
  rw [qform,mv_sub,dot_sub_l,dot_sub,dot_sub,h.swap x y,qform,qform];ring

theorem Good.sub_le (h : Good Q) (x y : Coord ι) :
    qform Q (x-y) ≤ 2*(qform Q x + qform Q y) := by
  have a := h.pos (x+y)
  rw [h.add] at a
  rw [h.sub]
  linarith

theorem Good.diag (h : Good Q) (i : ι) : 0 ≤ Q i i ∧ Q i i ≤ 1 := by
  have z := h.pos (basis i)
  have a := h.upper (basis i)
  rw [qform_basis] at z
  rw [qform_basis,sqN_basis] at a
  exact ⟨z,a⟩

theorem Good.tr_nonneg (h : Good Q) : 0 ≤ tr Q := sum_nonneg fun i _ => (h.diag i).1

theorem Good.tr_le (h : Good Q) : tr Q ≤ Fintype.card ι := by
  simpa [tr] using sum_le_sum (s:=univ) (fun i _ => (h.diag i).2)

theorem Good.norm_mv (h : Good Q) (x : Coord ι) : sqN (mv Q x) ≤ qform Q x := by
  have a := h.pos (x - mv Q x)
  rw [h.sub,← h.swap,← sqN] at a
  linarith [h.upper (mv Q x)]

theorem Good.sq_dot (h : Good Q) (x : Coord ι) (hy : qform Q y ≤ 1) :
    dot x (mv Q y) ^ 2 ≤ qform Q x := by
  let a := dot x (mv Q y)
  have aux := h.pos (x - a • y)
  rw [h.sub,mv_mul,dot_mul,qform_mul] at aux
  change 0 ≤ qform Q x - 2*(a*a) + a^2*qform Q y at aux
  linarith [mul_le_mul_of_nonneg_left hy (sq_nonneg a)]

theorem Good.sq_dot_div (h : Good Q) (x : Coord ι) (hy : 0 < qform Q y) :
    (qform Q y)⁻¹ * dot x (mv Q y)^2 ≤ qform Q x := by
  let a := dot x (mv Q y)
  let b := qform Q y
  have aux := h.pos (x - (a/b) • y)
  rw [h.sub,mv_mul,dot_mul,qform_mul] at aux
  change 0 ≤ qform Q x - 2*(a/b*a) + (a/b)^2*b at aux
  change b⁻¹ * a^2 ≤ qform Q x
  have hb : 0 < b := hy
  field_simp at aux ⊢
  linarith

theorem mv_down (Q : Gram ι) (c : ℝ) (u x : Coord ι) :
    mv (down Q c u) x = mv Q x - (c * dot x u) • u := by
  funext i
  simp only [mv,down,dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    sub_mul,sum_sub_distrib,mul_sum,sum_mul]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem qform_down (Q : Gram ι) (c : ℝ) (u x : Coord ι) :
    qform (down Q c u) x = qform Q x - c * (dot x u)^2 := by
  rw [qform,mv_down,dot_sub,dot_mul,qform];ring

theorem tr_down (Q : Gram ι) (c : ℝ) (u : Coord ι) :
    tr (down Q c u) = tr Q - c * sqN u := by
  simp only [tr,down,sum_sub_distrib,sqN,dot,mul_sum,mul_assoc]

theorem Below.refl (Q : Gram ι) : Below Q Q := fun _ => le_rfl

theorem Below.trans (h : Below Q R) (g : Below R S) : Below Q S :=
  fun x => (h x).trans (g x)

theorem down_below {c : ℝ} (hc : 0 ≤ c) (Q : Gram ι) (u : Coord ι) : Below (down Q c u) Q :=
  fun x => by rw [qform_down]; exact sub_le_self _ (mul_nonneg hc (sq_nonneg _))

theorem Good.down (h : Good Q) {c : ℝ} (hc : 0 ≤ c) (u : Coord ι)
    (e : ∀ x, c * dot x u ^ 2 ≤ qform Q x) : Good (OddDegree.down Q c u) := by
  refine ⟨?_,fun x => by rw [qform_down]; exact sub_nonneg.mpr (e x),
    fun x => (down_below hc Q u x).trans (h.upper x)⟩
  intro i j
  rw [OddDegree.down,OddDegree.down,h.symm i j];ring

end Form

section Eliminate

variable {ι : Type} [Fintype ι] {Q : Gram ι} {κ : ℝ} {i : ι}

def removeAxis (Q : Gram ι) (i : ι) := down Q (Q i i)⁻¹ (mv Q (basis i))

theorem Good.remove (h : Good Q) (e : 0 < Q i i) : Good (removeAxis Q i) := by
  have e' : 0 < qform Q (basis i) := by rwa [qform_basis]
  refine h.down (inv_nonneg.mpr e.le) _ ?_
  intro x
  simpa only [qform_basis] using h.sq_dot_div x e'

theorem Good.remove_trace (h : Good Q) (i : ι) : tr Q ≤ tr (removeAxis Q i) + 1 := by
  have a := (h.diag i).1
  have b := h.norm_mv (basis i)
  rw [qform_basis] at b
  rw [removeAxis,tr_down]
  have l := mul_le_mul_of_nonneg_left b (inv_nonneg.mpr a)
  rcases a.eq_or_lt with e|e
  · rw [← e, inv_zero,zero_mul];linarith
  · rw [inv_mul_cancel₀ e.ne'] at l;linarith

theorem remove_vanish (e : 0 < Q i i) : mv (removeAxis Q i) (basis i) = 0 := by
  rw [removeAxis,mv_down,basis_dot,mv_basis,inv_mul_cancel₀ e.ne',one_smul,sub_self]

theorem Good.remove_form (h : Good Q) (e : 0 < Q i i) (x : Coord ι) (a : ℝ) :
    qform (removeAxis Q i) x ≤ qform Q (a • basis i + x) := by
  have r := h.remove e
  have l := down_below (inv_nonneg.mpr e.le) Q (mv Q (basis i)) (a • basis i + x)
  change qform (removeAxis Q i) _ ≤ _ at l
  have eq : qform (removeAxis Q i) (a • basis i) = 0 := by
    rw [qform,mv_mul,remove_vanish e,smul_zero,dot_zero]
  rw [r.add,r.swap,eq,mv_mul,remove_vanish e,smul_zero,dot_zero] at l
  simpa using l

theorem pivot (g : 0 < κ) (h : κ ≤ tr Q) : ∃ i, κ ≤ ((Fintype.card ι : ℝ)+1) * Q i i := by
  let n := (Fintype.card ι : ℝ)
  have pos : 0 < n+1 := by unfold n; positivity
  by_contra! e
  have he : (n+1) * tr Q ≤ n*κ := by
    unfold tr
    rw [mul_sum]
    simpa [n] using sum_le_sum (s:=univ) (fun i _ => (e i).le)
  linarith [mul_le_mul_of_nonneg_left h pos.le]

theorem pivot_bound {a b q c : ℝ} (hx : 0 < κ) (ha : κ ≤ ((Fintype.card ι : ℝ)+1) * a)
    (he : b^2*a ≤ c*q) :
    b^2 ≤ (((Fintype.card ι : ℝ)+1)*c/κ) * q := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hx]
  calc
    _ ≤ b^2*(((Fintype.card ι : ℝ)+1) * a) :=
      mul_le_mul_of_nonneg_left ha (sq_nonneg _)
    _ = ((Fintype.card ι : ℝ)+1)*(b^2*a) := by ring
    _ ≤ ((Fintype.card ι : ℝ)+1)*(c*q) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

end Eliminate

section Frame

abbrev Frame (ι : Type) (m : ℕ) := Fin m → ι

variable {ι : Type} {m : ℕ} {x y : Vec}

def scatter : {m : ℕ} → Frame ι m → Vec → Coord ι
  | 0, _, _ => 0
  | m+1, f, x => x 0 • basis (f 0) + scatter (m:=m) (Fin.tail f) (rest 1 x)

theorem scatter_cons (i : ι) (f : Frame ι m) (x : Vec) :
    scatter (Fin.cons i f) x = x 0 • basis i + scatter f (rest 1 x) := by
  rw [scatter, Fin.cons_zero, Fin.tail_cons]

@[simp] theorem scatter_neg (f : Frame ι m) (x : Vec) : scatter f (-x) = -scatter f x := by
  induction m generalizing x with
  | zero => rw [scatter,scatter,neg_zero]
  | succ m ih =>
    rw [scatter,scatter,Pi.neg_apply,neg_smul,show rest 1 (-x) = -rest 1 x from rfl,
      ih,neg_add]

theorem continuous_scatter (f : Frame ι m) : Continuous (scatter f) := by
  induction m with
  | zero => rw [show scatter f = fun _ => 0 from funext fun _ => rfl]; exact continuous_const
  | succ m ih =>
    have e : scatter f = fun x => x 0 • basis (f 0) + scatter (Fin.tail f) (rest 1 x) := rfl
    rw [e]
    have a := (ih (Fin.tail f)).comp (continuous_rest 1)
    exact ((continuous_apply 0).smul continuous_const).add a

def growth : ℕ → ℝ
  | 0 => 1
  | n+1 => 2*(1+growth n)

theorem growth_ge (m : ℕ) : 1 ≤ growth m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [growth];linarith

theorem growth_pos (m : ℕ) : 0 < growth m := zero_lt_one.trans_le (growth_ge m)

variable [Fintype ι] {Q : Gram ι} {c κ : ℝ}

theorem scatter_sq (f : Frame ι m) (e : 0 ≤ c) (h : ∀ i < m, x i ^ 2 ≤ c) :
    sqN (scatter f x) ≤ growth m * c := by
  induction m generalizing x with
  | zero => rw [scatter,sqN_zero,growth,one_mul];exact e
  | succ m ih =>
    rw [scatter,growth]
    refine (sqN_add_le _ _).trans ?_
    rw [sqN_mul,sqN_basis,mul_one]
    have a := ih (x:=rest 1 x) (Fin.tail f) (fun i hi => h (1+i) (by omega))
    linarith [h 0 (by omega)]

def Controls (c : ℝ) (Q : Gram ι) (f : Frame ι m) : Prop :=
  ∀ x : Vec, ∀ i < m, x i ^ 2 ≤ c * qform Q (scatter f x)

theorem Controls.tail_le {f : Frame ι m} {i : ι} (h : Good Q) (e : 0 < Q i i)
    (hc : 0 < c) (ctrl : Controls c (removeAxis Q i) f) (x : Vec) :
    sqN (scatter f (rest 1 x)) ≤
      growth m * (c * qform Q (scatter (Fin.cons i f) x)) := by
  refine scatter_sq _ (mul_nonneg hc.le (h.pos _)) ?_
  intro j hj
  rw [scatter_cons]
  exact (ctrl _ _ hj).trans (mul_le_mul_of_nonneg_left (h.remove_form e _ _) hc.le)

end Frame

section Planes

variable {ι : Type} [Fintype ι] {m : ℕ} {Q R : Gram ι} {c κ : ℝ}
  {f : Frame ι m} {i : ι}

theorem Controls.extend (g : 0 < κ) (h : Good Q) (a : κ ≤ ((Fintype.card ι : ℝ)+1) * Q i i)
    (hc : 0 < c) (ctrl : Controls c (removeAxis Q i) f) :
    Controls (max c (((Fintype.card ι : ℝ)+1) * (2*(1+growth m*c)) / κ)) Q
      (Fin.cons i f) := by
  have e : 0 < Q i i := pos_of_mul_pos_right (g.trans_le a) (by positivity)
  intro x j hj
  let w := scatter (Fin.cons i f) x
  cases j with
  | zero =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (h.pos w))
    apply pivot_bound g a
    have t := ctrl.tail_le h e hc x
    have ww : w - scatter f (rest 1 x) = x 0 • basis i := by
      rw [show w = _ from scatter_cons i f x,add_sub_cancel_right]
    have l := h.sub_le w (scatter f (rest 1 x))
    rw [ww,qform_mul,qform_basis] at l
    exact l.trans (by
      have y := (h.upper _).trans t
      change _ ≤ growth m * (c * qform Q w) at y
      linarith)
  | succ j =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (h.pos w))
    have y := ctrl (rest 1 x) j (by omega)
    rw [rest,Nat.one_add] at y
    rw [scatter_cons]
    exact y.trans (mul_le_mul_of_nonneg_left (h.remove_form e _ _) hc.le)

theorem frames (ι : Type) [Fintype ι] (m : ℕ) (g : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ Q : Gram ι, Good Q → (m:ℝ)+κ ≤ tr Q + 1 →
      ∃ f : Frame ι m, Controls c Q f := by
  induction m with
  | zero => exact ⟨1,zero_lt_one,fun _ _ _ => ⟨Fin.elim0,fun _ _ hi => (Nat.not_lt_zero _ hi).elim⟩⟩
  | succ m ih =>
    obtain ⟨c,hc,l⟩ := ih
    refine ⟨max c (((Fintype.card ι:ℝ)+1)*(2*(1+growth m*c))/κ),hc.trans_le (le_max_left _ _),?_⟩
    intro Q h t
    rw [Nat.cast_succ] at t
    obtain ⟨j,hj⟩ := pivot (Q:=Q) g (by linarith [Nat.cast_nonneg (α:=ℝ) m])
    have e : 0 < Q j j := pos_of_mul_pos_right (g.trans_le hj) (by positivity)
    obtain ⟨u,hu⟩ := l _ (h.remove e) (by linarith [h.remove_trace j])
    exact ⟨_, hu.extend g h hj hc⟩

theorem Controls.direction {k : ℕ} {u : Frame ι (k+1)} (ctrl : Controls c R u) (hc : 0 < c)
    (h : Below R Q) {t : Dir} (ht : OnSphere k t) : 1 ≤ c * qform Q (scatter u t.val) := by
  obtain ⟨j,hj,e⟩ := ht.2
  have w := ctrl t.val j hj
  rw [← sq_abs,e,one_pow] at w
  exact w.trans (mul_le_mul_of_nonneg_left (h _) hc.le)

theorem scatter_max (f : Frame ι m) {x : Vec} (h : InBox m x) :
    sqN (scatter f x) ≤ growth m := by
  have t := scatter_sq f zero_le_one (x:=x) (fun i _ => by
    rw [← sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (h.1 i) 2)
  rwa [mul_one] at t

theorem energy_lower {x : Coord ι} {b : ℝ} (hb : 0 < b)
    (e : sqN x ≤ b) (h : 1 ≤ c * qform Q x) :
    1 ≤ c^2*b * sqN (mv Q x) := by
  have k := sqN_nonneg (x - (c*b) • mv Q x)
  rw [sqN_sub,sqN_mul,dot_mul,← qform] at k
  apply le_of_mul_le_mul_right _ hb
  linarith [mul_le_mul_of_nonneg_right h hb.le]

end Planes

section Step

abbrev State (ι : Type) := Coord ι × Gram ι

def rate (m : ℕ) (η : ℝ) := η / (growth m + 1)

variable {ι : Type} [Fintype ι] {m k : ℕ} {Q : Gram ι} {x : Coord ι} {η κ : ℝ}

def launch (ι : Type) : State ι := (0,ident ι)
def toss (s : State ι) (v : Coord ι) : State ι := (s.1 + v,down s.2 1 v)

def velocity (η : ℝ) (f : Frame ι m) (s : State ι) (t : Vec) :=
  mv s.2 (rate m η • scatter f t)

def jump (η : ℝ) (f : Frame ι m) (s : State ι) (t : Vec) :=
  toss s (velocity η f s t)

theorem sqN_neg (v : Coord ι) : sqN (-v) = sqN v := by simp [sqN,dot]

theorem dot_neg (x y : Coord ι) : dot x (-y) = -dot x y := by simp [dot,sum_neg_distrib]

theorem neg_dot (x y : Coord ι) : dot (-x) y = -dot x y := by rw [dot_symm,dot_neg,dot_symm]

end Step

section

variable {ι : Type} {m k : ℕ} {Q : Gram ι} {x : Coord ι} {η κ : ℝ}

theorem down_neg (Q : Gram ι) (c : ℝ) (v : Coord ι) : down Q c (-v) = down Q c v := by
  funext i j
  simp [down]

end

section Step

variable {ι : Type} [Fintype ι] {m k : ℕ} {Q : Gram ι} {x : Coord ι} {η κ : ℝ}

theorem jump_neg (η : ℝ) (f : Frame ι m) (s : State ι) (t : Vec) :
    jump η f s (-t) = toss s (-velocity η f s t) := by
  rw [jump,velocity,scatter_neg,smul_neg,velocity]
  congr 1
  exact funext fun _ => dot_neg _ _

theorem continuous_jump (η : ℝ) (f : Frame ι m) :
    Continuous (uncurry (jump η f)) := by
  have cv : Continuous (fun z : State ι × Vec => velocity η f z.1 z.2) := by
    apply continuous_pi
    intro i
    simp only [velocity, mv, dot,Pi.smul_apply,smul_eq_mul]
    apply continuous_finsetSum
    intro j _
    have a : Continuous (fun z : State ι × Vec => scatter f z.2 j) :=
      (continuous_apply j).comp ((continuous_scatter f).comp continuous_snd)
    fun_prop
  apply Continuous.prodMk
  · exact continuous_fst.fst.add cv
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous fun z : State ι × Vec =>
      z.1.2 i j - 1 * velocity η f z.1 z.2 i * velocity η f z.1 z.2 j
    have ci := (continuous_apply i).comp cv
    have cj := (continuous_apply j).comp cv
    simp only [Function.comp_def] at ci cj
    fun_prop

theorem rate_pos (m : ℕ) (e : 0 < η) : 0 < rate m η :=
  div_pos e (add_pos (growth_pos _) zero_lt_one)

theorem rate_le (m : ℕ) (η : ℝ) : (rate m η)^2 * growth m ≤ η^2 := by
  have p := growth_pos m
  rw [rate,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith

theorem trace_toss (s : State ι) (v : Coord ι) : tr (toss s v).2 = tr s.2 - sqN v := by
  rw [toss, tr_down, one_mul]

theorem toss_below (s : State ι) (v : Coord ι) : Below (toss s v).2 s.2 :=
  down_below zero_le_one _ _

theorem move_sq (η : ℝ) (f : Frame ι m) {t : Vec} (h : InBox m t) :
    sqN (rate m η • scatter f t) ≤ η^2 := by
  rw [sqN_mul]
  exact (mul_le_mul_of_nonneg_left (scatter_max f h) (sq_nonneg _)).trans (rate_le _ _)

theorem step_valid (f : Frame ι m) {s : State ι} {t : Vec}
    (g : Good s.2) (ht : InBox m t) (e : η^2 ≤ 1) :
    sqN (velocity η f s t) ≤ η^2 ∧ Good (jump η f s t).2 := by
  have b := (g.upper _).trans (move_sq η f ht)
  refine ⟨(g.norm_mv _).trans b, g.down zero_le_one _ ?_⟩
  intro x
  rw [one_mul]
  exact g.sq_dot x (b.trans e)

end Step

section Tour

variable {ι : Type} [Fintype ι] {k n : ℕ} {η c κ : ℝ} {s u : State ι}
    {l : List (Frame ι (k+1))} {f : Frame ι (k+1)}

def Travel (η : ℝ) (k : ℕ) : List (Frame ι (k+1)) → State ι → State ι → Prop
  | [], s, u => s = u
  | i::l, s, u => ∃ t, OnSphere k t ∧ Travel η k l (jump η i s t.val) u

theorem Travel.below (h : Travel η k l s u) : Below u.2 s.2 := by
  induction l generalizing s with
  | nil => rw [Travel] at h; rw [h]; exact .refl _
  | cons f l ih =>
    obtain ⟨t,_,a⟩ := h
    exact (ih a).trans (toss_below _ _)

theorem Travel.good (h : Travel η k l s u) (e : η^2 ≤ 1) (g : Good s.2) : Good u.2 := by
  induction l generalizing s with
  | nil => rw [Travel] at h; rwa [← h]
  | cons f l ih =>
    obtain ⟨t,a,r⟩ := h
    exact ih r (step_valid f g a.1 e).2

def drop (k : ℕ) (c η : ℝ) : ℝ := (rate (k+1) η)^2 / (c^2*growth (k+1))

theorem drop_pos (k : ℕ) (hc : 0 < c) (he : 0 < η) : 0 < drop k c η :=
  div_pos (pow_pos (rate_pos _ he) _) (mul_pos (pow_pos hc _) (growth_pos _))

theorem forced_step (ctrl : Controls c u.2 f) (hc : 0 < c) (b : Below u.2 s.2)
    (η : ℝ) {t : Dir} (a : OnSphere k t) : drop k c η ≤ sqN (velocity η f s t.val) := by
  have p := growth_pos (k+1)
  have y := energy_lower p (scatter_max f a.1) (ctrl.direction hc b a)
  rw [velocity,mv_mul,sqN_mul,drop,div_le_iff₀ (by positivity)]
  calc
    _ = (rate (k+1) η)^2 * 1 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left y (sq_nonneg _)).trans (le_of_eq (by ring))

theorem Travel.spent (h : Travel η k l s u) (ctrl : Controls c u.2 f) (hc : 0 < c) :
    (l.count f:ℝ) * drop k c η + tr u.2 ≤ tr s.2 := by
  induction l generalizing s with
  | nil => rw [Travel] at h; simp [h]
  | cons i l ih =>
    have b := h.below
    obtain ⟨t,a,r⟩ := h
    have g := ih r
    rw [jump,trace_toss] at g
    rw [List.count_cons]
    by_cases same : i = f
    · subst i
      simp only [beq_self_eq_true,if_true,Nat.cast_add,Nat.cast_one]
      linarith [forced_step ctrl hc b η a]
    · rw [if_neg (by simpa using same), Nat.add_zero]
      linarith [sqN_nonneg (velocity η i s t.val)]

def tours (F : Type) [Fintype F] : ℕ → List F
  | 0 => []
  | r+1 => univ.toList ++ tours F r

theorem tours_count {F : Type} [Fintype F] [DecidableEq F] (r : ℕ) (f : F) :
    r ≤ (tours F r).count f := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    rw [tours,List.count_append]
    have y : 0 < univ.toList.count f := List.count_pos_iff.mpr (by simp)
    omega

theorem schedule (ι : Type) [Fintype ι] (k : ℕ) (e : 0 < η) (e' : η^2 ≤ 1) (g : 0 < κ) :
    ∃ l : List (Frame ι (k+1)), ∀ s u, Good s.2 → Travel η k l s u → tr u.2 < k+κ := by
  obtain ⟨c,hc,all⟩ := frames ι (k+1) g
  have p := drop_pos k hc e
  obtain ⟨a,ha⟩ := exists_nat_gt (Fintype.card ι / drop k c η)
  refine ⟨tours _ a,?_⟩
  intro s u gs h
  have gu := h.good e' gs
  by_contra! hh
  obtain ⟨f,hf⟩ := all _ gu (by rw [Nat.cast_succ];linarith)
  have y : (a:ℝ) ≤ ((tours _ a).count f:ℝ) := Nat.cast_le.mpr (tours_count a f)
  linarith [h.spent hf hc, (div_lt_iff₀ p).mp ha, mul_le_mul_of_nonneg_right y p.le,
    gs.tr_le,gu.tr_nonneg]

end Tour

section Drift

variable {ι : Type} [Fintype ι] {k N : ℕ} {η κ τ : ℝ} {s : State ι}
    {l : List (Frame ι (k+1))} {P R : State ι → Prop}

/-- A finite binary martingale tree with bounded steps, stopped at P. -/
inductive Drift (η : ℝ) (P : State ι → Prop) : State ι → Prop
  | stop (s : State ι) (g : Good s.2) (p : P s) : Drift η P s
  | node (s : State ι) (v : Coord ι) (g : Good s.2) (size : sqN v ≤ η^2) (ok : Good (toss s v).2)
      (a : Drift η P (toss s v)) (b : Drift η P (toss s (-v))) : Drift η P s

theorem Drift.mono (h : Drift η P s) (m : ∀ x, Good x.2 → P x → R x) : Drift η R s := by
  induction h with
  | stop x g p => exact .stop _ g (m _ g p)
  | node z v g size ok _ _ a b => exact .node z v g size ok a b

theorem Win.drift (w : Win (jump η) k P l s) (e : η^2 ≤ 1) (h : Good s.2)
    (finish : ∀ u, Travel η k l s u → P u → R u) :
    Drift η R s := by
  induction l generalizing s with
  | nil => exact .stop s h (finish s rfl w)
  | cons f l ih =>
    obtain ⟨t,ht,a,b⟩ := w
    obtain ⟨size,ok⟩ := step_valid f h ht.1 e
    refine .node s (velocity η f s t.val) h size ok (ih a ok ?_) ?_
    · exact fun u hu => finish u ⟨t,ht,hu⟩
    · rw [← jump_neg]
      exact ih b (step_valid f h ht.opp.1 e).2 fun u hu => finish u ⟨opp t,ht.opp,hu⟩

theorem sphere_pole : OnSphere 0 pole := by
  have h : setLast 0 (0,1) ≠ 0 := fun e =>
    one_ne_zero ((last_eq (n:=0) ((0:Vec),1)).symm.trans (congrFun e 0))
  rw [OnSphere,pole,toDir_val h]
  refine ⟨⟨?_,?_⟩,0,by decide,by simp⟩
  · intro i
    by_cases hi : i = 0
    · subst i; simp
    · rw [last_ne _ hi]; simp
  · intro i hi; rw [last_ne _ (by omega)]; rfl

theorem continue_drift (g : Good s.2) (e : 0 < η) (e' : η^2 ≤ 1) (h : 0 < κ) :
    Drift η (fun u => tr u.2 < κ) s := by
  obtain ⟨l,ok⟩ := schedule ι 0 e e' h
  have w (l : List (Frame ι (0+1))) (x : State ι) : Win (jump η) 0 (fun _ => True) l x := by
    induction l generalizing x with
    | nil => exact True.intro
    | cons _ _ ih => exact ⟨pole,sphere_pole,ih _,ih _⟩
  exact (w l s).drift e' g (fun u h' _ => by simpa using ok s u g h')

theorem Many.walk {R : Vec → Vec → Prop} (h : Many N k R) (ht : 0 < τ)
    {label : State ι → Vec} (cl : Continuous label)
    (ins : ∀ x, InBox N (label x) ∧ Inner (label x)) (e : 0 < η) (e' : η^2 ≤ 1) :
    ∃ z, InBox k z ∧
      Drift η (fun s => Approx τ R (label s) z ∧ tr s.2 < k+1) (launch ι) := by
  obtain ⟨l,ok⟩ := schedule ι k e e' zero_lt_one
  obtain ⟨z,hz,w⟩ := h.win ht (continuous_jump η) cl ins l (launch ι)
  exact ⟨z,hz,w.drift e' good_ident fun s y a => ⟨a,ok _ s good_ident y⟩⟩

end Drift

section Law

structure Law (X : Type) where
  avg : (X → ℝ) → ℝ
  const : ∀ a, avg (fun _ => a) = a
  add : ∀ f g, avg (fun x => f x + g x) = avg f + avg g
  scale : ∀ a f, avg (fun x => a * f x) = a * avg f
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → avg f ≤ avg g

namespace Law
variable {X Y I : Type} (L : Law X) {a b : ℝ} {f g : X → ℝ}

theorem congr (h : ∀ x, f x = g x) : L.avg f = L.avg g := congrArg _ (funext h)

theorem neg (f : X → ℝ) : L.avg (fun x => -f x) = -L.avg f := by
  simpa using L.scale (-1) f

theorem sub (f g : X → ℝ) : L.avg (fun x => f x - g x) = L.avg f - L.avg g := by
  simp only [sub_eq_add_neg,L.add,L.neg]

theorem right (f : X → ℝ) (a : ℝ) : L.avg (fun x => f x*a) = L.avg f*a := by
  simp only [mul_comm _ a,L.scale]

theorem div (f : X → ℝ) (a : ℝ) : L.avg (fun x => f x/a) = L.avg f/a := by
  simp only [div_eq_mul_inv,L.right]

theorem sum (s : Finset I) (p : I → X → ℝ) :
    L.avg (fun x => ∑ i ∈ s, p i x) = ∑ i ∈ s, L.avg (p i) := by
  induction s using Finset.induction_on with
  | empty => simp [L.const]
  | @insert i s hi ih => simp only [sum_insert hi,L.add,ih]

theorem le (h : ∀ x, f x ≤ a) : L.avg f ≤ a := (L.mono h).trans_eq (L.const _)
theorem ge (h : ∀ x, a ≤ f x) : a ≤ L.avg f := (L.const _).symm.trans_le (L.mono h)

theorem abs_le (h : ∀ x, |f x| ≤ a) : |L.avg f| ≤ a :=
  _root_.abs_le.mpr ⟨L.ge fun x => (_root_.abs_le.mp (h x)).1,
    L.le fun x => (_root_.abs_le.mp (h x)).2⟩

def Carries (P : X → Prop) := ∀ f g : X → ℝ, (∀ x, P x → f x ≤ g x) → L.avg f ≤ L.avg g

variable {L} {P Q : X → Prop}

theorem Carries.mono (h : L.Carries P) (m : ∀ x, P x → Q x) : L.Carries Q :=
  fun f g a => h f g (fun x hx => a x (m x hx))

theorem Carries.le (h : L.Carries P) (m : ∀ x, P x → f x ≤ a) : L.avg f ≤ a :=
  (h f (fun _ => a) m).trans_eq (L.const _)

theorem Carries.ge (h : L.Carries P) (m : ∀ x, P x → a ≤ f x) : a ≤ L.avg f :=
  (L.const _).symm.trans_le (h (fun _ => a) f m)

theorem Carries.exists_lt (h : L.Carries P) (m : L.avg f < a) :
    ∃ x, P x ∧ f x < a := by
  by_contra! ne
  exact m.not_ge (h.ge ne)

def pure (x : X) : Law X where
  avg f := f x
  const _ := rfl
  add _ _ := rfl
  scale _ _ := rfl
  mono h := h x

def mix (L R : Law X) : Law X where
  avg f := (L.avg f + R.avg f)/2
  const a := by rw [L.const,R.const];ring
  add f g := by rw [L.add,R.add];ring
  scale a f := by rw [L.scale,R.scale];ring
  mono h := by linarith [L.mono h,R.mono h]

def map (L : Law X) (u : X → Y) : Law Y where
  avg f := L.avg (f ∘ u)
  const a := L.const a
  add f g := L.add (f ∘ u) (g ∘ u)
  scale a f := L.scale a (f ∘ u)
  mono h := L.mono fun x => h (u x)

theorem Carries.mix {R : Law X} (h : L.Carries P) (r : R.Carries P) :
    (L.mix R).Carries P := by
  intro f g a
  change (L.avg f + R.avg f)/2 ≤ (L.avg g + R.avg g)/2
  linarith [h f g a,r f g a]

theorem Carries.map {Q : Y → Prop} (h : L.Carries P) {u : X → Y} (m : ∀ x, P x → Q (u x)) :
    (L.map u).Carries Q := fun _ _ a => h _ _ (fun x hx => a _ (m x hx))

end Law

end Law

section Optional

variable {ι : Type} [Fintype ι] {s : State ι} {v : Coord ι} {η : ℝ}
    {P : State ι → Prop}

def Super (η : ℝ) (a : State ι → ℝ) := ∀ (s : State ι) (v : Coord ι),
  Good s.2 → sqN v ≤ η^2 → Good (toss s v).2 →
    (a (toss s v) + a (toss s (-v)))/2 ≤ a s

def Fair (η : ℝ) (s : State ι) (L : Law (State ι)) :=
  ∀ a : State ι → ℝ, Super η a → L.avg a ≤ a s

theorem Fair.parent {L R : Law (State ι)} (g : Good s.2) (e : sqN v ≤ η^2)
    (ok : Good (toss s v).2) (l : Fair η (toss s v) L) (r : Fair η (toss s (-v)) R) :
    Fair η s (L.mix R) := by
  intro a h
  change (L.avg a + R.avg a)/2 ≤ a s
  linarith [l a h,r a h,h s v g e ok]

theorem Drift.law (h : Drift η P s) :
    ∃ L : Law (State ι), L.Carries (fun y => Good y.2 ∧ P y) ∧ Fair η s L := by
  induction h with
  | stop s g p =>
    exact ⟨Law.pure s, fun _ _ le => le s ⟨g,p⟩,fun _ _ => le_rfl⟩
  | node s v g e ok _ _ a b =>
    obtain ⟨L,hL,l⟩ := a
    obtain ⟨R,hR,r⟩ := b
    exact ⟨_,hL.mix hR,.parent g e ok l r⟩

def cost (x : Coord ι) (s : State ι) := sqN (s.1-x) + tr s.2

theorem cost_super (x : Coord ι) (η : ℝ) : Super η (cost x) := by
  intro s v _ _ _
  rw [cost,cost,cost,trace_toss,trace_toss,sqN_neg]
  change (sqN (s.1+v-x)+(tr s.2-sqN v)+(sqN (s.1+-v-x)+(tr s.2-sqN v)))/2 ≤ _
  rw [show s.1+v-x = s.1-x+v by abel,show s.1+-v-x = s.1-x-v by abel,sqN_add,sqN_sub _ v]
  exact le_of_eq (by ring)

theorem Fair.cost_le {L : Law (State ι)} (h : Fair η s L) (ok : L.Carries (fun z => Good z.2)) :
    L.avg (fun z => sqN (z.1-s.1)) ≤ tr s.2 := by
  have e := h _ (cost_super s.1 η)
  change _ ≤ sqN (s.1-s.1)+tr s.2 at e
  rw [sub_self,sqN_zero,zero_add] at e
  exact le_trans (ok _ _ (fun _ hz => le_add_of_nonneg_right hz.tr_nonneg)) e

abbrev Duo (ι : Type) := State ι × State ι

def shift (p : Duo ι) := sqN (p.2.1 - p.1.1)

theorem Drift.extend_law {b : ℝ} (h : Drift η (fun t => P t ∧ tr t.2 < b) s)
    (e : 0 < η) (e' : η^2 ≤ 1) :
    ∃ L : Law (Duo ι), L.Carries (fun y => P y.1 ∧ Good y.2.2 ∧ tr y.2.2 < η) ∧
      Fair η s (L.map Prod.snd) ∧ L.avg shift ≤ b := by
  induction h with
  | stop s g p =>
    obtain ⟨L,ok,r⟩ := (continue_drift g e e' e).law
    refine ⟨L.map (fun y => (s,y)),ok.map (fun _ h => ⟨p.1,h⟩),?_,?_⟩
    · exact fun a ha => r a ha
    · exact (r.cost_le (ok.mono fun _ h => h.1)).trans p.2.le
  | node s v g ev ok _ _ a d =>
    obtain ⟨L,hL,l,c⟩ := a
    obtain ⟨R,hR,r,u⟩ := d
    refine ⟨L.mix R,hL.mix hR,?_,?_⟩
    · exact fun a ha => Fair.parent g ev ok l r a ha
    · change (L.avg shift + R.avg shift)/2 ≤ b
      linarith

end Optional

section Cloud

variable {ι : Type} [Fintype ι] {k n : ℕ} {η τ : ℝ} {R : Vec → Vec → Prop}

structure Cloud (ι : Type) [Fintype ι] (η : ℝ) (L : Law (State ι)) : Prop where
  fair : Fair η (launch ι) L
  bounds : L.Carries fun y => Good y.2 ∧ tr y.2 < η

theorem Many.cloud (h : Many n k R) (ht : 0 < τ)
    {label : State ι → Vec} (cl : Continuous label)
    (ins : ∀ x, InBox n (label x) ∧ Inner (label x)) (e : 0 < η) (e' : η^2 ≤ 1) :
    ∃ z, InBox k z ∧ ∃ L : Law (Duo ι),
      L.Carries (fun y => Approx τ R (label y.1) z) ∧
      Cloud ι η (L.map Prod.snd) ∧ L.avg shift ≤ k+1 := by
  obtain ⟨z,hz,w⟩ := h.walk ht cl ins e e'
  obtain ⟨L,ok,r,u⟩ := w.extend_law e e'
  exact ⟨z,hz,L,ok.mono (fun _ h => h.1),⟨r,ok.map (fun _ h => h.2)⟩,u⟩

end Cloud

section Trace

variable {ι : Type} [Fintype ι] {Q : Gram ι}

theorem dot_sq (x y : Coord ι) : (dot x y)^2 ≤ sqN x * sqN y := by
  simpa only [dot,sqN,pow_two] using sum_mul_sq_le_sq_mul_sq univ x y

theorem Good.cross (h : Good Q) (x y : Coord ι) :
    (dot x (mv Q y))^2 ≤ qform Q x * qform Q y := by
  rcases (h.pos y).eq_or_lt with e|e
  · have l : sqN (mv Q y) ≤ 0 := (h.norm_mv y).trans_eq e.symm
    rw [← e,mul_zero]
    exact (dot_sq x _).trans (mul_nonpos_of_nonneg_of_nonpos (sqN_nonneg _) l)
  · rw [← div_le_iff₀ e, div_eq_inv_mul]
    exact h.sq_dot_div _ e

theorem Good.norm_trace (h : Good Q) (x : Coord ι) :
    sqN (mv Q x) ≤ tr Q * qform Q x := by
  rw [tr,sum_mul]
  refine sum_le_sum ?_
  intro i _
  simpa only [basis_dot,qform_basis,pow_two] using h.cross (basis i) x

theorem Good.quad_trace (h : Good Q) (x : Coord ι) :
    qform Q x ≤ sqN x * tr Q := by
  rcases (h.pos x).eq_or_lt with e|e
  · rw [← e];exact mul_nonneg (sqN_nonneg _) h.tr_nonneg
  apply le_of_mul_le_mul_right _ e
  rw [← pow_two,mul_assoc]
  exact (dot_sq x (mv Q x)).trans (mul_le_mul_of_nonneg_left (h.norm_trace _) (sqN_nonneg _))

theorem small_fourth {v : Coord ι} {η : ℝ} (x : Coord ι) (e : sqN v ≤ η^2) :
    (dot x v)^4 ≤ (η^2 * sqN x) * (dot x v)^2 := by
  have t := (dot_sq x v).trans (mul_le_mul_of_nonneg_left e (sqN_nonneg _))
  have le : dot x v ^ 2 ≤ η ^ 2 * sqN x := by simpa only [mul_comm] using t
  rw [show 4 = 2+2 by decide,pow_add]
  exact mul_le_mul_of_nonneg_right le (sq_nonneg _)

end Trace

section Cosine

open Real

theorem exp_neg_above (x : ℝ) : 1-x ≤ exp (-x) := by
  linarith [add_one_le_exp (-x)]

theorem exp_neg_below {x : ℝ} (e : 0 ≤ x) : exp (-x) ≤ 1-x+x^2 := by
  have b := add_one_le_exp x
  have p : 0 < x+1 := by linarith
  rw [exp_neg]
  rw [← one_div]
  refine (one_div_le_one_div_of_le p b).trans ?_
  rw [div_le_iff₀ p]
  linarith [pow_nonneg e 3]

theorem cos_upper_pos {x : ℝ} (e : 0 ≤ x) : cos x ≤ 1-x^2/2+x^4 := by
  have f := mul_le_mul_of_nonneg_left (sin_ge_sub_cube e) e
  linarith [sq_nonneg (x-sin x),sin_sq_add_cos_sq x,sq_nonneg (1-cos x),pow_nonneg e 4]

theorem cos_upper (x : ℝ) : cos x ≤ 1-x^2/2+x^4 := by
  rcases le_total 0 x with e|e
  · exact cos_upper_pos e
  · simpa [show (-x)^4 = x^4 by ring] using cos_upper_pos (neg_nonneg.mpr e)

theorem cos_fourth (x : ℝ) : |cos x - exp (-(x^2/2))| ≤ x^4 := by
  rw [abs_le]
  constructor
  · linarith [exp_neg_below (show 0 ≤ x^2/2 by positivity),
      one_sub_sq_div_two_le_cos (x:=x),show (0:ℝ) ≤ x^4 by positivity]
  · linarith [cos_upper x,exp_neg_above (x^2/2)]

theorem damp_le {x : ℝ} (hx : 0 ≤ x) : exp (-(x/2)) ≤ 1 :=
  exp_le_one_iff.mpr (by linarith)

theorem atten_err {x a : ℝ} (hx : 0 ≤ x) (ha : |a| ≤ 1) :
    |a - a * exp (-(x/2))| ≤ x/2 := by
  rw [show a - a * exp (-(x/2)) = a * (1 - exp (-(x/2))) by ring]
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (damp_le hx))]
  calc
    _ ≤ 1 * (1 - exp (-(x/2))) := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr (damp_le hx))
    _ ≤ _ := by linarith [exp_neg_above (x/2)]

end Cosine

section Harmonic

open Real

structure Osc (f : ℝ → ℝ) : Prop where
  bound : ∀ x, |f x| ≤ 1
  mean : ∀ x y, (f (x+y) + f (x-y))/2 = f x * cos y

theorem osc_cos : Osc cos := by
  refine ⟨abs_cos_le_one,fun x y => ?_⟩
  rw [cos_add,cos_sub];ring

theorem osc_sin : Osc sin := by
  refine ⟨abs_sin_le_one,fun x y => ?_⟩
  rw [sin_add,sin_sub];ring

theorem Osc.neg {f : ℝ → ℝ} (h : Osc f) : Osc (fun x => -f x) := by
  refine ⟨fun x => by rw [abs_neg]; exact h.bound x,fun x y => ?_⟩
  linarith [h.mean x y]

variable {ι : Type} [Fintype ι] {s : State ι} {v : Coord ι} {η : ℝ} {f : ℝ → ℝ}

def potential (f : ℝ → ℝ) (r : Coord ι) (s : State ι) :=
  f (dot r s.1) * exp (-(qform s.2 r/2))

def penalty (η : ℝ) (r : Coord ι) (s : State ι) :=
  η^2 * sqN r * qform s.2 r

theorem Osc.pair (h : Osc f) (r : Coord ι) (s : State ι) (v : Coord ι) :
    (potential f r (toss s v) + potential f r (toss s (-v)))/2 - potential f r s =
      (f (dot r s.1) * exp (-(qform (toss s v).2 r/2))) *
        (cos (dot r v) - exp (-((dot r v)^2/2))) := by
  have a : exp (-(qform s.2 r / 2)) =
      exp (-(qform (toss s v).2 r / 2)) * exp (-((dot r v)^2/2)) := by
    rw [← exp_add]
    congr 1
    rw [toss,qform_down]
    ring
  have b : (toss s (-v)).2 = (toss s v).2 := down_neg _ _ _
  unfold potential
  rw [a,b,show (toss s v).1 = s.1 + v from rfl,
    show (toss s (-v)).1 = s.1 - v from (sub_eq_add_neg _ _).symm,
    dot_add,dot_sub,← add_mul,mul_div_right_comm,h.mean]
  ring

theorem Osc.gain (h : Osc f) (r : Coord ι) (e : sqN v ≤ η^2)
    (ok : Good (toss s v).2) :
    (potential f r (toss s v) + potential f r (toss s (-v)))/2 - potential f r s ≤
      η^2 * sqN r * (dot r v)^2 := by
  rw [h.pair]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (exp_pos _)]
  have a := mul_le_one₀ (h.bound (dot r s.1)) (exp_pos _).le (damp_le (ok.pos r))
  exact (mul_le_of_le_one_left (abs_nonneg _) a).trans
    ((cos_fourth _).trans (small_fourth _ e))

theorem penalty_pay (η : ℝ) (r : Coord ι) (s : State ι) (v : Coord ι) :
    (penalty η r (toss s v) + penalty η r (toss s (-v)))/2 =
      penalty η r s - η^2 * sqN r * (dot r v)^2 := by
  simp only [penalty,toss,down_neg,qform_down]
  ring

theorem Osc.super (h : Osc f) (η : ℝ) (r : Coord ι) :
    Super η (fun s => potential f r s + penalty η r s) := by
  intro s v _ e ok
  linarith [h.gain r e ok,penalty_pay η r s v]

end Harmonic

section Wave

open Real
variable {ι : Type} [Fintype ι] {s : State ι} {η : ℝ} {f : ℝ → ℝ} {L : Law (State ι)}

def noise (a : ℝ) := a^2 + a/2

theorem noise_pos (r : Coord ι) : 0 ≤ noise (sqN r) :=
  add_nonneg (sq_nonneg _) (div_nonneg (sqN_nonneg _) (by norm_num))

theorem Osc.final (h : Osc f) (r : Coord ι) (η : ℝ) (s : State ι)
    (g : Good s.2) (t : tr s.2 < η) :
    f (dot r s.1) ≤ potential f r s + penalty η r s + η * sqN r / 2 := by
  have b := atten_err (g.pos r) (h.bound (dot r s.1))
  have a := (g.quad_trace r).trans (mul_le_mul_of_nonneg_left t.le (sqN_nonneg _))
  have c : 0 ≤ penalty η r s := mul_nonneg (mul_nonneg (sq_nonneg _) (sqN_nonneg _)) (g.pos _)
  unfold potential
  linarith [(abs_le.mp b).2]

theorem Cloud.bound (h : Cloud ι η L) (e : 0 < η) (u : η ≤ 1)
    (wave : Osc f) (r : Coord ι) :
    L.avg (fun s => f (dot r s.1)) ≤ f 0 * exp (-(sqN r/2)) + η * noise (sqN r) := by
  have a := h.fair _ (wave.super η r)
  have b := h.bounds (fun s => f (dot r s.1))
    (fun s => potential f r s + penalty η r s + η*sqN r/2)
    (fun _ gs => wave.final r η _ gs.1 gs.2)
  rw [L.add,L.const] at b
  refine b.trans ((add_le_add_left a _).trans ?_)
  simp only [potential,penalty,launch,dot_zero,qform_ident,noise]
  have z : η^2 ≤ η := by nlinarith
  linarith [mul_le_mul_of_nonneg_right z (sq_nonneg (sqN r))]

theorem Cloud.wave (h : Cloud ι η L) (e : 0 < η) (u : η ≤ 1)
    (a : Osc f) (r : Coord ι) :
    |L.avg (fun s => f (dot r s.1)) - f 0 * exp (-(sqN r/2))| ≤ η * noise (sqN r) := by
  have b := h.bound e u a.neg r
  rw [L.neg] at b
  rw [abs_le];constructor <;> linarith [h.bound e u a r]

end Wave

section Spectrum

open Real
variable {ι : Type} [Fintype ι] {f g : Coord ι → ℝ} {η : ℝ} {L : Law (State ι)}

def reflect (d : ι → Bool) (x : Coord ι) (i : ι) := if d i then -x i else x i

theorem reflect_norm (d : ι → Bool) (x : Coord ι) : sqN (reflect d x) = sqN x := by
  refine sum_congr rfl ?_
  intro i _
  unfold reflect;split <;> simp

theorem reflect_dot (d : ι → Bool) (x y : Coord ι) :
    dot x (reflect d y) = dot (reflect d x) y := by
  refine sum_congr rfl ?_
  intro i _
  unfold reflect;split <;> ring

inductive Trig : (Coord ι → ℝ) → Prop
  | cos (r : Coord ι) : Trig (fun x => Real.cos (dot r x))
  | sin (r : Coord ι) : Trig (fun x => Real.sin (dot r x))
  | add {f g : Coord ι → ℝ} : Trig f → Trig g → Trig (fun x => f x + g x)
  | scale (a : ℝ) {f : Coord ι → ℝ} : Trig f → Trig (fun x => a*f x)

theorem Trig.const (a : ℝ) : Trig (fun _ : Coord ι => a) := by
  simpa using Trig.scale a (Trig.cos (0:Coord ι))

theorem Trig.sub (h : Trig f) (k : Trig g) : Trig (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using h.add (k.scale (-1))

theorem Trig.div (h : Trig f) (a : ℝ) : Trig (fun x => f x / a) := by
  simpa only [div_eq_inv_mul] using h.scale a⁻¹

theorem Trig.mul_cos (h : Trig f) (s : Coord ι) :
    Trig (fun x => f x * Real.cos (dot s x)) := by
  induction h with
  | cos r =>
    convert ((Trig.cos (r+s)).add (Trig.cos (r-s))).div 2 using 1
    funext x
    rw [dot_add_l,dot_sub_l,cos_add,cos_sub];ring
  | sin r =>
    convert ((Trig.sin (r+s)).add (Trig.sin (r-s))).div 2 using 1
    funext x
    rw [dot_add_l,dot_sub_l,sin_add,sin_sub];ring
  | add _ _ a b => simpa only [add_mul] using a.add b
  | scale a _ b => simpa only [mul_assoc] using b.scale a

theorem Trig.mul_sin (h : Trig f) (s : Coord ι) :
    Trig (fun x => f x * Real.sin (dot s x)) := by
  induction h with
  | cos r =>
    convert ((Trig.sin (r+s)).sub (Trig.sin (r-s))).div 2 using 1
    funext x
    rw [dot_add_l,dot_sub_l,sin_add,sin_sub];ring
  | sin r =>
    convert ((Trig.cos (r-s)).sub (Trig.cos (r+s))).div 2 using 1
    funext x
    rw [dot_add_l,dot_sub_l,cos_sub,cos_add];ring
  | add _ _ a b => simpa only [add_mul] using a.add b
  | scale a _ b => simpa only [mul_assoc] using b.scale a

theorem Trig.mul (h : Trig f) (k : Trig g) : Trig (fun x => f x * g x) := by
  induction k with
  | cos r => exact h.mul_cos r
  | sin r => exact h.mul_sin r
  | add _ _ a b => simpa only [mul_add] using a.add b
  | scale a _ b => simpa only [mul_left_comm a] using b.scale a

theorem Trig.prod {J : Type} (u : Finset J) (p : J → Coord ι → ℝ)
    (h : ∀ j, Trig (p j)) : Trig (fun x => ∏ j ∈ u, p j x) := by
  induction u using Finset.induction_on with
  | empty => simpa using Trig.const (ι:=ι) 1
  | @insert j u hj ih => simpa only [prod_insert hj] using (h j).mul ih

end Spectrum

section Balance

variable {ι : Type} [Fintype ι] {f g : Coord ι → ℝ}

def Balanced (f : Coord ι → ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ {η : ℝ}, 0 < η → η ≤ 1 → ∀ {L : Law (State ι)},
    Cloud ι η L → ∀ d, |L.avg (fun s => f (reflect d s.1)) - L.avg (fun s => f s.1)| ≤ η*c

theorem Osc.balanced {u : ℝ → ℝ} (h : Osc u) (r : Coord ι) :
    Balanced (fun x => u (dot r x)) := by
  refine ⟨2*noise (sqN r), mul_nonneg (by norm_num) (noise_pos _), ?_⟩
  intro η e a L b d
  have l := b.wave e a h (reflect d r)
  have g := b.wave e a h r
  simp only [reflect_dot,reflect_norm] at l ⊢
  rw [abs_le] at l g ⊢
  constructor <;> linarith

theorem Balanced.add (p : Balanced f) (q : Balanced g) : Balanced (fun x => f x + g x) := by
  obtain ⟨c,hc,b⟩ := p
  obtain ⟨d,hd,u⟩ := q
  refine ⟨c+d,add_nonneg hc hd,?_⟩
  intro η e a L l w
  rw [L.add,L.add,add_sub_add_comm,mul_add]
  exact (abs_add_le _ _).trans (add_le_add (b e a l w) (u e a l w))

theorem Balanced.scale (p : Balanced f) (a : ℝ) : Balanced (fun x => a*f x) := by
  obtain ⟨c,hc,b⟩ := p
  refine ⟨|a| * c,mul_nonneg (abs_nonneg _) hc,?_⟩
  intro η e u L l w
  rw [L.scale,L.scale,← mul_sub,abs_mul,mul_left_comm η]
  exact mul_le_mul_of_nonneg_left (b e u l w) (abs_nonneg _)

theorem Trig.balanced (h : Trig f) : Balanced f := by
  induction h with
  | cos r => exact osc_cos.balanced r
  | sin r => exact osc_sin.balanced r
  | add _ _ a b => exact a.add b
  | scale c _ a => exact a.scale c

def SmallFor (P : ℝ → Prop) := ∃ δ : ℝ, 0 < δ ∧ ∀ η, 0 < η → η ≤ δ → P η

theorem SmallFor.and {P Q : ℝ → Prop} (h : SmallFor P) (g : SmallFor Q) :
    SmallFor (fun η => P η ∧ Q η) := by
  obtain ⟨d,hd,a⟩ := h
  obtain ⟨e,he,b⟩ := g
  exact ⟨min d e,lt_min hd he,fun _ h u =>
    ⟨a _ h (le_min_iff.mp u).1,b _ h (le_min_iff.mp u).2⟩⟩

theorem SmallFor.imp {P Q : ℝ → Prop} (h : SmallFor P) (k : ∀ η, P η → Q η) : SmallFor Q := by
  obtain ⟨d,hd,a⟩ := h
  exact ⟨d,hd,fun η e u => k η (a η e u)⟩

theorem SmallFor.finite {J : Type} [Fintype J] {P : ℝ → J → Prop}
    (h : ∀ j, SmallFor (fun η => P η j)) : SmallFor (fun η => ∀ j, P η j) := by
  have a (s : Finset J) : SmallFor (fun η => ∀ j ∈ s, P η j) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert j s hj ih =>
      refine ((h j).and ih).imp ?_
      intro η z i hi
      rcases mem_insert.mp hi with rfl|hu
      · exact z.1
      · exact z.2 i hu
  simpa using a univ

theorem SmallFor.take {P : ℝ → Prop} (h : SmallFor P) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ P η := by
  obtain ⟨d,hd,a⟩ := h
  exact ⟨min d 1,lt_min hd zero_lt_one,min_le_right _ _,
    a _ (lt_min hd zero_lt_one) (min_le_left _ _)⟩

theorem small_mul (c : ℝ) {r : ℝ} (hr : 0 < r) :
    SmallFor (fun η => 0 < η ∧ η ≤ 1 ∧ η*c ≤ r) := by
  have p : 0 < |c|+1 := by positivity
  refine ⟨min 1 (r/(|c|+1)),by positivity,?_⟩
  intro η h he
  obtain ⟨hy,hz⟩ := le_min_iff.mp he
  exact ⟨h,hy,(mul_le_mul_of_nonneg_left (show c ≤ |c|+1 by linarith [le_abs_self c]) h.le).trans
    ((le_div_iff₀ p).mp hz)⟩

end Balance

section Amplify

open Real

def amp : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x => (3*amp n x - amp n x*amp n x*amp n x)/2

theorem amp_neg (m : ℕ) (x : ℝ) : amp m (-x) = -amp m x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [amp,amp,ih];ring

theorem amp_unit (m : ℕ) {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1) : x ≤ amp m x ∧ amp m x ≤ 1 := by
  induction m with
  | zero => exact ⟨le_rfl,b⟩
  | succ m ih =>
    let y := amp m x
    have p : 0 ≤ y := a.trans ih.1
    have q : y ≤ 1 := ih.2
    have inc : 0 ≤ y*(1-y)*(1+y) :=
      mul_nonneg (mul_nonneg p (sub_nonneg.mpr q)) (by linarith)
    have rem : 0 ≤ (1-y)^2*(2+y) := mul_nonneg (sq_nonneg _) (by linarith)
    change x ≤ (3*y-y*y*y)/2 ∧ (3*y-y*y*y)/2 ≤ 1
    exact ⟨ih.1.trans (show y ≤ _ by linarith), by linarith⟩

theorem amp_abs (m : ℕ) {x : ℝ} (h : |x| ≤ 1) : |amp m x| ≤ 1 := by
  rcases le_total 0 x with e|e
  · obtain ⟨a,b⟩ := amp_unit m e (le_of_abs_le h)
    rw [abs_of_nonneg (e.trans a)]
    exact b
  · obtain ⟨a,b⟩ := amp_unit m (neg_nonneg.mpr e) (neg_le_abs x |>.trans h)
    rw [← abs_neg,← amp_neg,abs_of_nonneg ((neg_nonneg.mpr e).trans a)]
    exact b

theorem amp_growth {δ x : ℝ} (a : 0 < δ) (l : δ ≤ x) (h : x ≤ 1) (m : ℕ) :
    1-δ ≤ amp m x ∨ (m:ℝ)*δ^2/2 ≤ amp m x := by
  induction m with
  | zero => right; rw [amp,Nat.cast_zero,zero_mul,zero_div];exact a.le.trans l
  | succ m ih =>
    let y := amp m x
    obtain ⟨p,q⟩ := amp_unit m (a.le.trans l) h
    have b : δ ≤ y := l.trans p
    have c : y ≤ 1 := q
    have d : 0 ≤ y := a.le.trans b
    have growth : amp (m+1) x = y + y*(1-y)*(1+y)/2 := by
      change (3*y-y*y*y)/2 = _
      ring
    rw [growth]
    by_cases k : 1-δ ≤ y
    · exact Or.inl (k.trans (le_add_of_nonneg_right (div_nonneg
        (mul_nonneg (mul_nonneg d (sub_nonneg.mpr c)) (by linarith)) (by norm_num))))
    · have z := ih.resolve_left k
      have u : δ*δ*1 ≤ y*(1-y)*(1+y) :=
        mul_le_mul (mul_le_mul b (by linarith) a.le d) (by linarith) zero_le_one
          (mul_nonneg d (by linarith))
      rw [Nat.cast_succ]
      right
      change (m:ℝ)*δ^2/2 ≤ y at z
      linarith

theorem amp_exists {δ : ℝ} (e : 0 < δ) :
    ∃ m : ℕ, ∀ x : ℝ, δ ≤ x → x ≤ 1 → 1-δ ≤ amp m x := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2 / δ^2)
  refine ⟨m,fun x a b => (amp_growth e a b m).resolve_right ?_⟩
  have g := (amp_unit m (e.le.trans a) b).2
  linarith [(div_lt_iff₀ (sq_pos_of_pos e)).mp hm]

theorem amp_trig {ι : Type} [Fintype ι] (i : ι) (m : ℕ) :
    Trig (fun x : Coord ι => amp m (sin (x i))) := by
  induction m with
  | zero => simpa only [amp,basis_dot] using Trig.sin (basis i)
  | succ m h => exact ((h.scale 3).sub ((h.mul h).mul h)).div 2

end Amplify

section BitsProb

open Real

def chance (m : ℕ) (b : Bool) (x : ℝ) : ℝ :=
  if b then (1+amp m (sin x))/2 else (1-amp m (sin x))/2

theorem chance_sum (m : ℕ) (x : ℝ) : ∑ b, chance m b x = 1 := by
  rw [Fintype.sum_bool]
  simp only [chance,if_true,Bool.false_eq_true,if_false]
  ring

theorem chance_nonneg (m : ℕ) (b : Bool) (x : ℝ) : 0 ≤ chance m b x := by
  have h := abs_le.mp (amp_abs m (abs_sin_le_one x))
  unfold chance;split <;> linarith

theorem chance_le (m : ℕ) (b : Bool) (x : ℝ) : chance m b x ≤ 1 := by
  have h := abs_le.mp (amp_abs m (abs_sin_le_one x))
  unfold chance;split <;> linarith

theorem chance_reflect (m : ℕ) (x : ℝ) (b : Bool) :
    chance m true (if b then x else -x) = chance m b x := by
  cases b <;> simp [chance,amp_neg,sub_eq_add_neg]

variable {ι J : Type} [Fintype J]

def prob (m : ℕ) (e : J → ι) (w : J → Bool) (x : Coord ι) :=
  ∏ j, chance m (w j) (x (e j))

theorem prob_nonneg (m : ℕ) (e : J → ι) (w : J → Bool) (x : Coord ι) :
    0 ≤ prob m e w x := prod_nonneg fun _ _ => chance_nonneg _ _ _

theorem prob_sum [DecidableEq J] (m : ℕ) (e : J → ι) (x : Coord ι) :
    ∑ w : J → Bool, prob m e w x = 1 := by
  have h := Fintype.prod_sum (κ:=fun _ : J => Bool) (fun i b => chance m b (x (e i)))
  simpa only [chance_sum,prod_const_one,prob] using h.symm

theorem prob_marginal [DecidableEq J] (m : ℕ) (e : J → ι) (x : Coord ι)
    (j : J) (u : Bool → ℝ) :
    ∑ w : J → Bool, prob m e w x * u (w j) =
      ∑ b, chance m b (x (e j)) * u b := by
  let f (i : J) (b : Bool) := chance m b (x (e i)) * if i=j then u b else 1
  have h (w : J → Bool) : (∏ i, f i (w i)) = prob m e w x * u (w j) := by
    simp only [f,prod_mul_distrib,prob]
    rw [prod_ite_eq' _ j (fun i => u (w i)),if_pos (mem_univ _)]
  have a (i : J) : (∑ b, f i b) = if i=j then (∑ b, chance m b (x (e j))*u b) else 1 := by
    by_cases t : i=j
    · subst i;simp [f]
    · simp only [f,t,if_false,mul_one,chance_sum]
  have r := Fintype.prod_sum (κ:=fun _ : J => Bool) f
  simp only [a,h] at r
  rw [← r,prod_ite_eq' _ j (fun _ => ∑ b, chance m b (x (e j))*u b),if_pos (mem_univ _)]

theorem prob_reflect (m : ℕ) {e : J → ι} (inj : Injective e) (w : J → Bool) (x : Coord ι) :
    prob m e (fun _ => true) (reflect (Function.extend e (fun j => !(w j)) (fun _ => false)) x) =
      prob m e w x := by
  refine prod_congr rfl ?_
  intro i _
  rw [reflect,inj.extend_apply]
  cases w i <;> simp [chance,amp_neg,sub_eq_add_neg]

theorem prob_trig [Fintype ι] (m : ℕ) (e : J → ι) : Trig (prob m e (fun _ => true)) := by
  refine Trig.prod _ (fun i x => chance m true (x (e i))) ?_
  intro i
  exact ((Trig.const 1).add (amp_trig (e i) m)).div 2

end BitsProb

section WordMass

variable {ι J A : Type} [Fintype ι] [Fintype J] [DecidableEq J] [Fintype A]

theorem from_uniform {a : A → ℝ} {b c : ℝ} (total : ∑ i, a i = 1)
    (h : ∀ i, |a i - b| ≤ c) (small : Fintype.card A * c ≤ 1/4)
    (B : Finset A) (few : 4 * B.card ≤ Fintype.card A) : ∑ i ∈ B, a i ≤ 3/8 := by
  have pos : 0 < (Fintype.card A:ℝ) := by
    by_contra! np
    have he : (Fintype.card A : ℝ) = 0 := le_antisymm np (by positivity)
    have ho : Fintype.card A = 0 := Nat.cast_eq_zero.mp he
    have nil := Finset.card_eq_zero.mp (Finset.card_univ.trans ho)
    rw [nil,Finset.sum_empty] at total
    exact zero_ne_one total
  have close (i : A) : (Fintype.card A:ℝ) * a i ≤ 3/2 := by
    have u : (∑ _ : A, a i) ≤ ∑ j : A, (a j + 2*c) := by
      refine sum_le_sum fun j _ => ?_
      linarith [abs_le.mp (h i),abs_le.mp (h j)]
    rw [sum_const,sum_add_distrib,total,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at u
    linarith
  have b' : (4:ℝ) * B.card ≤ Fintype.card A := by exact_mod_cast few
  apply le_of_mul_le_mul_left _ pos
  rw [mul_sum]
  refine (sum_le_sum (s:=B) (fun i _ => close i)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  linarith

def Unbiased (m : ℕ) (e : J → ι) (η : ℝ) :=
  ∀ L : Law (State ι), Cloud ι η L → ∀ B : Finset (J → Bool),
    4*B.card ≤ Fintype.card (J → Bool) →
    L.avg (fun s => ∑ w ∈ B, prob m e w s.1) ≤ 3/8

theorem prob_uniform (m : ℕ) {e : J → ι} (inj : Injective e) :
    SmallFor (Unbiased m e) := by
  obtain ⟨c,_,a⟩ := (prob_trig m e).balanced
  refine (small_mul ((Fintype.card (J → Bool):ℝ)*c) (by norm_num : (0:ℝ) < 1/4)).imp ?_
  rintro η ⟨p,t,y⟩ L h B few
  let A := fun w => L.avg (fun s => prob m e w s.1)
  have total : ∑ w, A w = 1 := by
    unfold A
    rw [← L.sum _ (fun w s => prob m e w s.1)]
    simp only [prob_sum,L.const]
  have close (w : J → Bool) : |A w - A (fun _ => true)| ≤ η*c := by
    have g := a p t h (Function.extend e (fun j => !(w j)) (fun _ => false))
    simp only [prob_reflect m inj] at g
    exact g
  rw [L.sum B (fun w s => prob m e w s.1)]
  exact from_uniform total close (by linarith) B few

end WordMass

section Fejer

open Real

def freq (i j : ℕ) : ℝ := 2*((i:ℝ)-j)

def kernelF (m : ℕ) (x : ℝ) :=
  ∑ i ∈ range m, ∑ j ∈ range m, cos (freq i j * x)

theorem kernelF_sq (m : ℕ) (x : ℝ) :
    kernelF m x = (∑ i ∈ range m, cos (2*i*x))^2 + (∑ i ∈ range m, sin (2*i*x))^2 := by
  have h (u : ℕ → ℝ) : (∑ i ∈ range m,u i)^2 =
      ∑ i ∈ range m, ∑ j ∈ range m, u i * u j := by
    rw [sq,sum_mul]
    exact sum_congr rfl fun i _ => mul_sum _ _ _
  rw [h (fun i => cos (2*i*x)), h (fun i => sin (2*i*x)),← sum_add_distrib]
  unfold kernelF
  refine sum_congr rfl ?_
  intro i _
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  rw [freq, mul_sub,sub_mul,cos_sub]

theorem kernelF_pos (m : ℕ) (x : ℝ) : 0 ≤ kernelF m x := by
  rw [kernelF_sq];positivity

theorem sin_times (x : ℝ) (i : ℕ) : |sin (i*x)| ≤ i*|sin x| := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ,add_mul,one_mul,sin_add,add_mul,one_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))

theorem cos_peak {x : ℝ} {s i : ℕ} (hs : 0 < s) (hi : 2*i ≤ s) (z : |sin x| ≤ 1/s) :
    1/2 ≤ cos (2*i*x) := by
  have e : 0 < (s:ℝ) := by exact_mod_cast hs
  have u : (2:ℝ)*i ≤ s := by exact_mod_cast hi
  have h := (sin_times x i).trans (mul_le_mul_of_nonneg_left z (Nat.cast_nonneg _))
  have g : |sin ((i:ℝ)*x)| ≤ 1/2 := by
    refine h.trans ?_
    rw [← mul_div_assoc,div_le_iff₀ e]
    linarith
  have b := pow_le_pow_left₀ (abs_nonneg _) g 2
  rw [sq_abs] at b
  rw [mul_assoc,cos_two_mul']
  linarith [sin_sq_add_cos_sq (i*x)]

theorem kernelF_peak {s : ℕ} {x : ℝ} (hs : 0 < s) (z : |sin x| ≤ 1/s) :
    (s:ℝ)^2 / 16 ≤ kernelF (s/2+1) x := by
  let m := s/2+1
  have b : (s:ℝ) ≤ 2*m := by exact_mod_cast (show s ≤ 2*m by unfold m;omega)
  have h : (∑ _ ∈ range m, (1:ℝ)/2) ≤ ∑ i ∈ range m, cos (2*i*x) := by
    refine sum_le_sum ?_
    intro i hi
    have hi' : i < s/2+1 := mem_range.mp hi
    exact cos_peak hs (by omega) z
  rw [sum_const,card_range,nsmul_eq_mul] at h
  have a : (s:ℝ)/4 ≤ ∑ i ∈ range m, cos (2*i*x) := by linarith
  rw [kernelF_sq]
  apply le_add_of_le_of_nonneg _ (sq_nonneg _)
  exact le_trans (le_of_eq (show (s:ℝ)^2 /16 = ((s:ℝ)/4)^2 by ring))
    (pow_le_pow_left₀ (by positivity) a 2)

end Fejer

section DecayG

open Real

theorem exp_freq {i j : ℕ} (h : j ≤ i) : exp (-(freq i j ^ 2 /2)) ≤ (1/2:ℝ)^(i-j) := by
  let d := i-j
  have e : (d:ℝ) ≤ 2*(d:ℝ)^2 := by
    cases d with
    | zero => simp
    | succ r => rw [Nat.cast_succ];nlinarith [Nat.cast_nonneg (α:=ℝ) r]
  have b : exp (-1) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le b (i-j))
  rw [← exp_nat_mul,exp_le_exp,freq,← Nat.cast_sub h]
  change -((2*(d:ℝ))^2/2) ≤ (d:ℝ)*(-1)
  linarith

theorem geom_subset {U : Finset ℕ} {m : ℕ} {p : ℕ → ℕ}
    (bound : ∀ i ∈ U, p i < m) (inj : Set.InjOn p U) :
    (∑ j ∈ U, (1/2:ℝ)^(p j)) ≤ 2 := by
  have sub : U.image p ⊆ range m := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (bound j hj)
  rw [← sum_image (f:=fun j => (1/2:ℝ)^j) inj]
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
  have h := geom_sum_mul (1/2:ℝ) m
  linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) m]

theorem freq_sum {i m : ℕ} (hi : i < m) :
    ∑ j ∈ range m, exp (-(freq i j ^ 2 /2)) ≤ 4 := by
  rw [← sum_filter_add_sum_filter_not _ (fun j => j ≤ i)]
  have l : (∑ j ∈ (range m).filter (fun j => j ≤ i), exp (-(freq i j ^ 2 /2))) ≤ 2 := by
    refine le_trans ?_ (geom_subset (m:=m) (U:=(range m).filter (fun j => j ≤ i)) (p:=fun j => i-j) (fun j _ => by omega) ?_)
    · exact sum_le_sum fun _ hj => exp_freq (mem_filter.mp hj).2
    · intro a ha b hb h
      have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      dsimp at h
      omega
  have r : (∑ j ∈ (range m).filter (fun j => ¬ j ≤ i), exp (-(freq i j ^ 2 /2))) ≤ 2 := by
    refine le_trans ?_ (geom_subset (m:=m) (U:=(range m).filter (fun j => ¬ j ≤ i)) (p:=fun j => j-i) ?_ ?_)
    · refine sum_le_sum ?_
      intro j hj
      rw [show freq i j ^ 2 = freq j i ^ 2 by unfold freq;ring]
      exact exp_freq (le_of_not_ge (mem_filter.mp hj).2)
    · intro j hj;have := mem_range.mp (mem_filter.mp hj).1;omega
    · intro a ha b hb h
      have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      dsimp at h;omega
  linarith

end DecayG

section SmallBall

open Real

variable {ι : Type} [Fintype ι] {L : Law (State ι)} {η : ℝ}

theorem wave_point (h : Cloud ι η L) (e : 0 < η) (u : η ≤ 1) (a : ι) (c : ℝ) :
    L.avg (fun y => cos (c*y.1 a)) ≤ exp (-(c^2/2)) + η * noise (c^2) := by
  have l := h.bound e u osc_cos (c • basis a)
  simpa only [dot_mul_l,basis_dot,sqN_mul,sqN_basis,cos_zero,one_mul,mul_one] using l

def totalNoise (m : ℕ) := ∑ i ∈ range m, ∑ j ∈ range m, noise ((freq i j)^2)

theorem kernelF_mean (h : Cloud ι η L) (e : 0 < η) (u : η ≤ 1) (a : ι) (m : ℕ) :
    L.avg (fun y => kernelF m (y.1 a)) ≤ 4*m + η * totalNoise m := by
  let f := fun i j (y : State ι) => cos (freq i j * y.1 a)
  unfold kernelF totalNoise
  rw [L.sum (range m) (fun i y => ∑ j ∈ range m, f i j y)]
  rw [show 4*(m:ℝ) = ∑ _ ∈ range m, (4:ℝ) by simp [mul_comm],mul_sum,← sum_add_distrib]
  refine sum_le_sum ?_
  intro i hi
  rw [L.sum _ (f i),mul_sum]
  refine (sum_le_sum (s:=range m) (fun j _ => wave_point h e u a (freq i j))).trans ?_
  rw [sum_add_distrib]
  exact add_le_add_left (freq_sum (mem_range.mp hi)) _

def fringe (s : ℕ) (x : ℝ) : ℝ := if |sin x| ≤ 1/s then 1 else 0

theorem fringe_pos (s : ℕ) (x : ℝ) : 0 ≤ fringe s x := by
  unfold fringe;split <;> norm_num

theorem fringe_peak {s : ℕ} (hs : 0 < s) (x : ℝ) :
    (s:ℝ)^2/16 * fringe s x ≤ kernelF (s/2+1) x := by
  unfold fringe
  split
  · rename_i e
    rw [mul_one]
    exact kernelF_peak hs e
  · rw [mul_zero]
    exact kernelF_pos _ _

def LittleFringe (ι : Type) [Fintype ι] (s : ℕ) (η : ℝ) :=
  ∀ L : Law (State ι), Cloud ι η L → ∀ a : ι, L.avg (fun y => fringe s (y.1 a)) ≤ 64/s

theorem small_ball (ι : Type) [Fintype ι] {s : ℕ} (hs : 8 ≤ s) :
    SmallFor (LittleFringe ι s) := by
  let m := s/2+1
  have a : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have b : 0 < (m:ℝ) := by unfold m;positivity
  refine (small_mul (totalNoise m) b).imp ?_
  rintro η ⟨e,u,r⟩ L h i
  have p := L.mono (f:=fun y => (s:ℝ)^2/16 * fringe s (y.1 i))
    (g:=fun y => kernelF m (y.1 i)) (fun y => fringe_peak (by omega) _)
  rw [L.scale] at p
  have g := p.trans (kernelF_mean h e u i m)
  have j : 5 * (m:ℝ) ≤ 4 * (s:ℝ) := by exact_mod_cast (show 5*m ≤ 4*s by unfold m;omega)
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ)^2/16 by positivity)
  rw [show (s:ℝ)^2/16 * (64/s) = 4*s by field_simp;ring]
  linarith

end SmallBall

section Mistake

open Real

def signed (b : Bool) (x : ℝ) := if b then x else -x
def miss (a : ℝ) (s : ℕ) (x : ℝ) (b : Bool) : ℝ := if 1 ≤ a*s*signed b x then 0 else 1

theorem miss_bit (a : ℝ) (s : ℕ) (x : ℝ) (b : Bool) :
    0 ≤ miss a s x b ∧ miss a s x b ≤ 1 := by
  unfold miss;split <;> norm_num

variable {s m : ℕ} {x y : ℝ} {b : Bool}

theorem miss_less {x y : ℝ} {a a' : ℝ}
    (h : 1 ≤ a*s*signed b x → 1 ≤ a'*s*signed b y) :
    miss a' s y b ≤ miss a s x b := by
  by_cases u : 1 ≤ a*s*signed b x
  · simp only [miss,if_pos u,if_pos (h u),le_refl]
  · rw [show miss a s x b = 1 from if_neg u]
    exact (miss_bit _ _ _ _).2

theorem miss_near (hs : 0 < s) (h : |y - sin x / 2| ≤ 1/(8*s)) :
    miss 8 s y b ≤ miss 2 s (sin x) b := by
  have pos : 0 < (s:ℝ) := by exact_mod_cast hs
  have u := (le_div_iff₀ (by positivity : 0 < 8*(s:ℝ))).mp h
  have v := mul_le_mul_of_nonneg_left (le_abs_self (y-sin x/2)) pos.le
  have w := mul_le_mul_of_nonneg_left (neg_le_abs (y-sin x/2)) pos.le
  apply miss_less
  cases b <;> simp only [signed,Bool.false_eq_true,if_true,if_false] <;> intro g <;> linarith

def Sharp (s m : ℕ) :=
  ∀ x : ℝ, 1/s ≤ x → x ≤ 1 → 1-1/s ≤ amp m x

theorem small_wrong (hs : 0 < s) (h : Sharp s m) (hx : 1/(s:ℝ) < |sin y|)
    (bad : signed b (sin y) < 0) : chance m b y ≤ 1/s := by
  have pos : 0 < (s:ℝ) := by exact_mod_cast hs
  have g := h _ hx.le (abs_sin_le_one _)
  have q : 0 ≤ 1/(s:ℝ) := by positivity
  cases b with
  | false =>
    have hi : 0 < sin y := neg_neg_iff_pos.mp bad
    rw [abs_of_pos hi] at g
    change (1-amp m (sin y))/2 ≤ _
    linarith
  | true =>
    rw [abs_of_neg (show sin y < 0 from bad),amp_neg] at g
    change (1+amp m (sin y))/2 ≤ _
    linarith

theorem miss_zero (hs : 0 < s) (hx : 1/(s:ℝ) < signed b (sin y))
    (small : 4*(s:ℝ)^2*(y-x)^2 < 1) : miss 2 s (sin x) b = 0 := by
  have p : 0 < (s:ℝ) := by exact_mod_cast hs
  have z : 2*(s:ℝ)*|y-x| < 1 := by
    have e : (2*(s:ℝ)*|y-x|)^2 < 1 := by rw [mul_pow,sq_abs];linarith
    nlinarith
  have a := abs_le.mp (abs_sin_sub_sin_le y x)
  have t := (div_lt_iff₀ p).mp hx
  rw [miss,if_pos]
  cases b <;> simp only [signed,Bool.false_eq_true,if_true,if_false] at t ⊢
  · linarith [mul_le_mul_of_nonneg_left a.1 p.le]
  · linarith [mul_le_mul_of_nonneg_left a.2 p.le]

theorem flip_average (hs : 0 < s) (h : Sharp s m) (x y : ℝ) :
    ∑ b, chance m b y * miss 2 s (sin x) b ≤
      fringe s y + 1/s + 4*(s:ℝ)^2*(y-x)^2 := by
  have p : 0 < (s:ℝ) := by exact_mod_cast hs
  have u : 0 ≤ 1/(s:ℝ) := by positivity
  have a : 0 ≤ 4*(s:ℝ)^2*(y-x)^2 := by positivity
  have all : (∑ b, chance m b y * miss 2 s (sin x) b) ≤ 1 :=
    (sum_le_sum (s:=univ) (fun b _ => mul_le_of_le_one_right (chance_nonneg _ _ _)
      (miss_bit 2 s (sin x) b).2)).trans_eq (chance_sum _ _)
  by_cases low : |sin y| ≤ 1/s
  · rw [fringe,if_pos low];linarith
  by_cases shift : 4*(s:ℝ)^2*(y-x)^2 < 1
  · have far := lt_of_not_ge low
    rw [Fintype.sum_bool]
    rcases lt_or_ge (sin y) 0 with hy|hy
    · have ne := small_wrong (b:=true) hs h far hy
      rw [abs_of_neg hy] at far
      rw [miss_zero (b:=false) hs far shift,mul_zero,add_zero]
      exact (mul_le_of_le_one_right (chance_nonneg _ _ _) (miss_bit _ _ _ _).2).trans
        (by linarith [fringe_pos s y])
    · have ne := small_wrong (b:=false) hs h far (by
        rw [abs_of_nonneg hy] at far
        exact neg_neg_of_pos (u.trans_lt far))
      rw [abs_of_nonneg hy] at far
      rw [miss_zero (b:=true) hs far shift,mul_zero,zero_add]
      exact (mul_le_of_le_one_right (chance_nonneg _ _ _) (miss_bit _ _ _ _).2).trans
        (by linarith [fringe_pos s y])
  · linarith [fringe_pos s y]

end Mistake

section Hamming

open Real
variable {ι J : Type} [Fintype ι] [Fintype J] {m s : ℕ} {η : ℝ} {e : J → ι}

def wrong (s : ℕ) (e : J → ι) (w : J → Bool) (x : Coord ι) :=
  ∑ j, miss 2 s (sin (x (e j))) (w j)

end Hamming

section

open Real
variable {ι J : Type} [Fintype J] {m s : ℕ} {η : ℝ} {e : J → ι}

theorem wrong_nonneg (s : ℕ) (e : J → ι) (w : J → Bool) (x : Coord ι) :
    0 ≤ wrong s e w x := sum_nonneg fun _ _ => (miss_bit _ _ _ _).1

end

section Hamming

open Real
variable {ι J : Type} [Fintype ι] [Fintype J] {m s : ℕ} {η : ℝ} {e : J → ι}

theorem restrict_sq (le : Injective e) (x y : Coord ι) :
    ∑ j, (y (e j) - x (e j))^2 ≤ sqN (y-x) := by
  let a : ι → ℝ := fun i => (y i-x i)^2
  have l : ∑ i ∈ univ.image e, a i ≤ ∑ i, a i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  rw [sum_image le.injOn] at l
  simpa only [a,pow_two,Pi.sub_apply,sqN,dot] using l

variable [DecidableEq J]

theorem avg_wrong (hs : 0 < s) (ha : Sharp s m) (he : Injective e) (x y : Coord ι) :
    ∑ w, prob m e w y * wrong s e w x ≤
      (∑ j, fringe s (y (e j))) + Fintype.card J * (1/s:ℝ) + 4*(s:ℝ)^2*sqN (y-x) := by
  simp only [wrong,mul_sum]
  rw [sum_comm]
  have h (j : J) : ∑ w, prob m e w y * miss 2 s (sin (x (e j))) (w j) ≤
      fringe s (y (e j)) + 1/s + 4*(s:ℝ)^2*(y (e j) - x (e j))^2 := by
    rw [prob_marginal _ _ _ j (miss 2 s (sin (x (e j))))]
    exact flip_average hs ha _ _
  refine (sum_le_sum (s:=univ) (fun j _ => h j)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (restrict_sq he x y) (by positivity)) _

def avgMiss (m s : ℕ) (e : J → ι) (y : Duo ι) :=
  ∑ w, prob m e w y.2.1 * wrong s e w y.1.1

end Hamming

section

open Real
variable {ι J : Type} [Fintype ι] [Fintype J] {m s : ℕ} {η : ℝ} {e : J → ι}

theorem budget_bound {M : ℝ} {k : ℕ} (hs : 8 ≤ s) (hm : 0 < M)
    (size : (Fintype.card J:ℝ) ≤ 16 * (s:ℝ)^4 * M)
    (hd : (k:ℝ)+1 ≤ 512 * M) :
    Fintype.card J * (64/(s:ℝ)) + Fintype.card J * (1/(s:ℝ)) +
       4*(s:ℝ)^2*((k:ℝ)+1) ≤ 2048 * (s:ℝ)^3 * M := by
  have a : 8 ≤ (s:ℝ) := by exact_mod_cast hs
  have p : 0 < (s:ℝ) := by linarith
  have t : 8*(s:ℝ)^2*M ≤ s^3*M := by
    rw [show (s:ℝ)^3 = s*(s:ℝ)^2 by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a (sq_nonneg _)) hm.le
  have b : Fintype.card J * (65/(s:ℝ)) ≤ 1040 * (s:ℝ)^3 * M := by
    refine (mul_le_mul_of_nonneg_right size (by positivity : (0:ℝ) ≤ 65/s)).trans ?_
    exact le_of_eq (by field_simp;ring)
  rw [← mul_add,← add_div,show (64:ℝ)+1 = 65 by norm_num]
  linarith [mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ 4*(s:ℝ)^2 by positivity),
    show 0 ≤ (s:ℝ)^3 * M by positivity]

end

section Hamming

open Real
variable {ι J : Type} [Fintype ι] [Fintype J] {m s : ℕ} {η : ℝ} {e : J → ι}
variable [DecidableEq J]

theorem expected_wrong {M : ℝ} {k : ℕ} {L : Law (Duo ι)}
    (hs : 8 ≤ s) (hm : 0 < M) (ha : Sharp s m) (he : Injective e)
    (size : (Fintype.card J:ℝ) ≤ 16 * (s:ℝ)^4 * M) (hd : (k:ℝ)+1 ≤ 512 * M)
    (law : Cloud ι η (L.map Prod.snd)) (sm : LittleFringe ι s η)
    (sh : L.avg shift ≤ k+1) :
    L.avg (avgMiss m s e) ≤ 2048 * (s:ℝ)^3 * M := by
  refine le_trans (L.mono (f:=avgMiss m s e)
    (g:=fun p => (∑ j, fringe s (p.2.1 (e j))) + Fintype.card J * (1/s:ℝ) +
      4*(s:ℝ)^2*shift p) (fun p => avg_wrong (by omega) ha he p.1.1 p.2.1)) ?_
  rw [L.add,L.add,L.const,L.scale,L.sum _ (fun j p => fringe s (p.2.1 (e j)))]
  refine le_trans ?_ (budget_bound hs hm size hd)
  have a : (∑ j, L.avg (fun p => fringe s (p.2.1 (e j)))) ≤ ∑ _ : J, 64/(s:ℝ) :=
    sum_le_sum fun j _ => sm _ law (e j)
  rw [sum_const,card_univ,nsmul_eq_mul] at a
  exact add_le_add (add_le_add_left a _) (mul_le_mul_of_nonneg_left sh (by positivity))

end Hamming

section

variable {ι J : Type} [Fintype J] [DecidableEq J] {m s : ℕ} {η : ℝ} {e : J → ι}

theorem escape_bound (m s : ℕ) (e : J → ι) (B : Finset (J → Bool)) (p : Duo ι)
    (a : ℝ) (h : ∀ w, w ∉ B → a ≤ wrong s e w p.1.1) :
    a - a * (∑ w ∈ B, prob m e w p.2.1) ≤ avgMiss m s e p := by
  let q := fun w => prob m e w p.2.1
  have less (w : J → Bool) :
      a*q w - (if w ∈ B then a*q w else 0) ≤ q w * wrong s e w p.1.1 := by
    have y : 0 ≤ q w := prob_nonneg _ _ _ _
    split
    · rw [sub_self]
      exact mul_nonneg y (wrong_nonneg _ _ _ _)
    · rename_i ne
      rw [sub_zero,mul_comm]
      exact mul_le_mul_of_nonneg_left (h _ ne) y
  have u := sum_le_sum (s:=univ) (fun w _ => less w)
  rw [sum_sub_distrib,← sum_filter, filter_mem_eq_inter, univ_inter,
    ← mul_sum,← mul_sum] at u
  have t : ∑ w, q w = 1 := prob_sum _ _ _
  rwa [t,mul_one] at u

end

section Escape

variable {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq J] {m s : ℕ} {η : ℝ} {e : J → ι}

theorem escape {M : ℝ} {k : ℕ} {L : Law (Duo ι)} {P : Duo ι → Prop}
    (hs : 8 ≤ s) (hm : 0 < M) (ha : Sharp s m) (he : Injective e)
    (size : (Fintype.card J:ℝ) ≤ 16 * (s:ℝ)^4 * M) (hd : (k:ℝ)+1 ≤ 512 * M)
    (law : Cloud ι η (L.map Prod.snd)) (sm : LittleFringe ι s η)
    (sh : L.avg shift ≤ k+1) (sup : L.Carries P)
    (uni : Unbiased m e η) (B : Finset (J → Bool))
    (few : 4 * B.card ≤ Fintype.card (J → Bool)) :
    ∃ p, P p ∧ ∃ w, w ∉ B ∧ wrong s e w p.1.1 ≤ 4096 * (s:ℝ)^3 * M := by
  by_contra! no
  have a := expected_wrong hs hm ha he size hd law sm sh
  have b : L.avg (fun p => ∑ w ∈ B, prob m e w p.2.1) ≤ 3/8 := uni _ law B few
  let v := 4096*(s:ℝ)^3*M
  have g : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have pv : 0 < v := by unfold v; positivity
  have h := sup (fun p => v - v * (∑ w ∈ B, prob m e w p.2.1)) (avgMiss m s e)
    (fun p hp => escape_bound m s e B p v (fun w hw => (no _ hp _ hw).le))
  rw [L.sub,L.const,L.scale] at h
  have l : L.avg (avgMiss m s e) ≤ v/2 := by unfold v; linarith
  linarith [mul_le_mul_of_nonneg_left b pv.le]

end Escape

section Waist

open Real
variable {N k s : ℕ} {M τ : ℝ} {R : Vec → Vec → Prop}

def label (x : State (Fin N)) : Vec := pad N fun i => sin (x.1 i)/2

theorem label_cont (N : ℕ) : Continuous (label (N:=N)) := by
  refine (continuous_pad _).comp (continuous_pi ?_)
  intro i
  exact (continuous_sin.comp ((continuous_apply i).comp continuous_fst)).div_const _

theorem label_val (x : State (Fin N)) (i : Fin N) :
    label x i.val = sin (x.1 i)/2 := by simp [label,pad,i.isLt]

theorem label_inner (x : State (Fin N)) : InBox N (label x) ∧ Inner (label x) := by
  have a : Inner (label x) := by
    intro i
    by_cases h : i < N
    · change |label x (⟨i,h⟩ : Fin N).val| ≤ _
      rw [label_val,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact div_le_div_of_nonneg_right (abs_sin_le_one _) (by norm_num)
    · simp [label,pad,h]
  exact ⟨⟨fun i => (a i).trans (by norm_num),fun i hi => by simp [label,pad,not_lt.mpr hi]⟩,a⟩

def faults {J : Type} [Fintype J] (s : ℕ) (e : J → Fin N) (w : J → Bool) (p : Vec) :=
  ∑ j, miss 8 s (p (e j).val) (w j)

theorem faults_near {J : Type} [Fintype J] {p : Vec} {x : State (Fin N)}
    (a : 0 < s) (e : J → Fin N) (w : J → Bool)
    (h : Close (1/(8*s)) p (label x)) : faults s e w p ≤ wrong s e w x.1 := by
  refine sum_le_sum ?_
  intro j _
  have l := h (e j).val
  rw [label_val] at l
  exact miss_near a l

/-- A common output works against every member of a fixed finite family of
queries, even if the query and its forbidden words are specified after the
output is chosen. Only an approximate fiber of the correspondence is used. -/
theorem Many.waist (h : Many N k R) (ht : 0 < τ) (hs : 8 ≤ s)
    (hm : 0 < M) (hd : (k:ℝ)+1 ≤ 512*M)
    {I : Type} [Fintype I] (J : I → Type) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (e : ∀ i, J i → Fin N) (he : ∀ i, Injective (e i)) :
    ∃ z, InBox k z ∧ ∀ i : I, (Fintype.card (J i):ℝ) ≤ 16 * (s:ℝ)^4 * M →
      ∀ B : Finset (J i → Bool), 4 * B.card ≤ Fintype.card (J i → Bool) →
        ∃ p v, R p v ∧ Close τ v z ∧ ∃ w, w ∉ B ∧
          faults s (e i) w p ≤ 4096*(s:ℝ)^3*M := by
  have pos : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  obtain ⟨m,hm'⟩ := amp_exists (show (0:ℝ) < 1/s by positivity)
  have ha : Sharp s m := hm'
  have au : SmallFor (fun η => ∀ i : I, Unbiased m (e i) η) :=
    SmallFor.finite (fun i => prob_uniform m (he i))
  obtain ⟨η,hη,y,sm,u⟩ := ((small_ball (Fin N) hs).and au).take
  have st := lt_min ht (show (0:ℝ) < 1/(8*s) by positivity)
  obtain ⟨z,hz,L,ok,cloud,sh⟩ :=
    h.cloud st (label_cont N) label_inner hη (by nlinarith)
  refine ⟨z,hz,?_⟩
  intro i hi B few
  obtain ⟨x,⟨p,v,r,a,b⟩,w,hw,err⟩ := escape hs hm ha (he i) hi hd cloud sm sh ok (u i) B few
  exact ⟨p,v,r,b.mono (min_le_left _ _),w,hw,
    (faults_near (by omega) (e i) w (a.mono (min_le_right _ _))).trans err⟩

end Waist

section Moment

variable {ι : Type} [Fintype ι] {n L : ℕ} {x y : Coord ι} {ε : ℝ}

def marks (i : ι) : ℝ := ((Fintype.equivFin ι i).val:ℝ) / (Fintype.card ι + 1 : ℝ)

theorem mark_mem (i : ι) : 0 ≤ marks i ∧ marks i ≤ 1 := by
  unfold marks
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  have e : ((Fintype.equivFin ι i).val:ℝ) < Fintype.card ι :=
    Nat.cast_lt.mpr (Fintype.equivFin ι i).isLt
  linarith

theorem mark_inj : Injective (marks (ι:=ι)) := by
  intro i j e
  have ne : (Fintype.card ι + 1 : ℝ) ≠ 0 := by positivity
  unfold marks at e
  apply (Fintype.equivFin ι).injective
  exact Fin.ext (Nat.cast_injective (R:=ℝ) ((div_left_inj' ne).mp e))

def moment (x : Coord ι) (j : ℕ) := ∑ i, x i * (marks i)^j
def scaleC (ι : Type) [Fintype ι] : ℝ := 2*((Fintype.card ι:ℝ)+1)
def code (n : ℕ) (x : Coord ι) (j : ℕ) :=
  if j < n then moment x j / scaleC ι else 0
def UnitW (x : Coord ι) := ∀ i, 0 ≤ x i ∧ x i ≤ 1
def Gap (ε : ℝ) (x y : Coord ι) := ∀ i, |x i - y i| ≤ ε
def Sparse (L : ℕ) (x : Coord ι) := ∃ S : Finset ι, S.card ≤ L ∧ ∀ i, i ∉ S → x i = 0

theorem code_pos (ι : Type) [Fintype ι] : 0 < scaleC ι := by unfold scaleC; positivity

theorem code_cont (n : ℕ) : Continuous (code (ι:=ι) n) := by
  apply continuous_pi
  intro j
  by_cases h : j < n
  · simp only [code,if_pos h,moment]
    apply Continuous.div_const
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  · simp only [code,if_neg h];exact continuous_const

theorem code_gap (n : ℕ) (e : 0 ≤ ε) (a : Gap ε x y) :
    Close ε (code n x) (code n y) := by
  intro j
  unfold code
  split
  · rw [← sub_div,abs_div,abs_of_pos (code_pos _),div_le_iff₀ (code_pos _),
      moment,moment,← sum_sub_distrib]
    have b (i) : |x i * marks i ^ j - y i * marks i ^ j| ≤ ε := by
      rw [← sub_mul,abs_mul,abs_of_nonneg (pow_nonneg (mark_mem i).1 j)]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (pow_le_one₀ (mark_mem i).1 (mark_mem i).2)).trans (a _)
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => b i))).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul,scaleC]
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)) e]
  · simpa using e

theorem code_inner (n : ℕ) (a : UnitW x) : Inner (code n x) := by
  intro j
  unfold code
  split
  · rw [abs_div,abs_of_pos (code_pos _),div_le_iff₀ (code_pos _)]
    have b (i) : |x i * marks i ^ j| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (a _).1 (pow_nonneg (mark_mem i).1 j))]
      exact mul_le_one₀ (a _).2 (pow_nonneg (mark_mem i).1 j)
        (pow_le_one₀ (mark_mem i).1 (mark_mem i).2)
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => b i))).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul,scaleC];linarith
  · simp

theorem code_in (n : ℕ) (a : UnitW x) : InBox n (code n x) :=
  ⟨fun i => (code_inner n a i).trans (by norm_num),fun _ hi => if_neg (not_lt.mpr hi)⟩

end Moment

section ReadMoment

variable {ι : Type} [Fintype ι] {n L : ℕ}

def suppress (i j : ι) (x : Coord ι) (k : ι) :=
  (x k * (marks k - marks j)) / (marks i - marks j)

def lowerMoment (i j : ι) (z : Vec) (k : ℕ) :=
  (z (k+1) - z k * marks j) / (marks i - marks j)

theorem lower_cont (i j : ι) : Continuous (lowerMoment i j) := by
  apply continuous_pi
  intro k
  exact ((continuous_apply (k+1)).sub ((continuous_apply k).mul continuous_const)).div_const _

theorem lower_eq (i j : ι) (x : Coord ι) (l : ℕ) :
    lowerMoment i j (moment x) l = moment (suppress i j x) l := by
  rw [lowerMoment,moment,moment,moment,sum_mul,← sum_sub_distrib,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl ?_
  intro k _
  rw [suppress,pow_succ];ring

def ReadsOn (S : Finset ι) (i : ι) (g : Vec → ℝ) :=
  ∀ x : Coord ι, (∀ j, j ≠ i → j ∉ S → x j = 0) →
    ∀ z : Vec, (∀ l ≤ S.card, z l = moment x l) → g z = x i

theorem read_exists (S : Finset ι) (i : ι) (hi : i ∉ S) :
    ∃ g : Vec → ℝ, Continuous g ∧ ReadsOn S i g := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun z => z 0,continuous_apply _,?_⟩
    intro x a z e
    dsimp only
    rw [e _ (Nat.zero_le _),moment,sum_eq_single_of_mem i (mem_univ i)]
    · simp
    · intro j _ ne; rw [a j ne (notMem_empty _),zero_mul]
  | @insert j S hj ih =>
    have ij : i ≠ j := fun e => hi (e.symm ▸ mem_insert_self _ _)
    have ne := sub_ne_zero.mpr (mark_inj.ne ij)
    obtain ⟨g,c,r⟩ := ih (fun e => hi (mem_insert_of_mem e))
    refine ⟨g ∘ lowerMoment i j,c.comp (lower_cont _ _),?_⟩
    intro x a z e
    have b : ∀ u, u ≠ i → u ∉ S → suppress i j x u = 0 := by
      intro u hu hs
      by_cases eq : u = j
      · rw [eq];simp [suppress]
      · rw [suppress,a _ hu (by simp [eq,hs]),zero_mul,zero_div]
    have ee : ∀ l ≤ S.card, lowerMoment i j z l = moment (suppress i j x) l := by
      intro l hl
      rw [← lower_eq, lowerMoment, lowerMoment]
      rw [e _ (by rw [card_insert_of_notMem hj]; omega),
        e _ (by rw [card_insert_of_notMem hj];omega)]
    rw [comp_apply,r _ b _ ee,suppress,mul_div_cancel_right₀ _ ne]

theorem lookup_exists (n : ℕ) (i : ι) (S : Finset ι) (card : S.card < n) :
    ∃ g : Vec → ℝ, Continuous g ∧
      ∀ x : Coord ι, (∀ j, j ∉ S → x j = 0) → g (code n x) = x i := by
  obtain ⟨g,c,h⟩ := read_exists (S.erase i) i (notMem_erase _ _)
  refine ⟨fun z => g (fun l => z l * scaleC ι),
    c.comp (continuous_pi fun l => (continuous_apply l).mul continuous_const),?_⟩
  intro x hx
  refine h _ (fun j hj h' => hx j (by simpa [hj] using h')) _ ?_
  intro l hl
  have p := lt_of_le_of_lt (hl.trans card_erase_le) card
  rw [code,if_pos p,div_mul_cancel₀ _ (code_pos _).ne']

end ReadMoment

section Decoder

variable {ι : Type} [Fintype ι] {L n : ℕ}
def width (L : ℕ) := 2*L+1

theorem two_lookups (i : ι) (L : ℕ) (S T : Finset ι) :
    ∃ g : Vec → ℝ, Continuous g ∧
      (S.card ≤ L → T.card ≤ L → ∀ x : Coord ι,
       (∀ j, j ∉ S ∪ T → x j = 0) → g (code (width L) x) = x i) := by
  by_cases h : S.card ≤ L ∧ T.card ≤ L
  · obtain ⟨g,c,a⟩ := lookup_exists (width L) i (S∪T) (by
      unfold width; have := card_union_le S T;omega)
    exact ⟨g,c,fun _ _ => a⟩
  · exact ⟨fun _ => 0,continuous_const,fun a b => (h ⟨a,b⟩).elim⟩

/-- Interpolate on each union of two possible supports. The true support
as a row gives a lower bound and as a column gives the same upper bound. -/
theorem coord_inverse (i : ι) (L : ℕ) :
    ∃ g : Vec → ℝ, Continuous g ∧
      ∀ x : Coord ι, Sparse L x → g (code (width L) x) = x i := by
  choose f h using two_lookups i L
  let F := (univ : Finset (Finset ι)).filter (fun S => S.card ≤ L)
  have ne : F.Nonempty := ⟨∅,by simp [F]⟩
  let a (S : Finset ι) (z : Vec) := F.inf' ne fun T => f S T z
  have cont (S) : Continuous (a S) :=
    Continuous.finset_inf'_apply (f:=f S) ne (fun T _ => (h S T).1)
  refine ⟨fun z => F.sup' ne (fun S => a S z),
    Continuous.finset_sup'_apply (f:=a) ne (fun S _ => cont S),?_⟩
  rintro x ⟨U,hu,s⟩
  have u : U ∈ F := mem_filter.mpr ⟨mem_univ _,hu⟩
  apply le_antisymm
  · refine sup'_le _ _ ?_
    intro S hs
    refine inf'_le_of_le _ u ?_
    exact le_of_eq ((h S U).2 (mem_filter.mp hs).2 hu x fun j hj =>
      s _ (fun e => hj (mem_union_right _ e)))
  · refine le_sup'_of_le _ u ?_
    refine le_inf' _ _ ?_
    intro T ht
    exact le_of_eq ((h U T).2 hu (mem_filter.mp ht).2 x fun j hj =>
      s _ (fun e => hj (mem_union_left _ e))).symm

def unpack (L : ℕ) (z : Vec) (i : ι) := (coord_inverse i L).choose z

theorem unpack_ct (L : ℕ) : Continuous (unpack (ι:=ι) L) :=
  continuous_pi fun i => (coord_inverse i L).choose_spec.1

theorem unpack_code {x : Coord ι} (a : Sparse L x) : unpack L (code (width L) x) = x :=
  funext fun i => (coord_inverse i L).choose_spec.2 x a

theorem uniform_vector (n : ℕ) {f : Vec → Coord ι} (h : Continuous f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y, InBox n x → InBox n y →
      Close δ x y → Gap ε (f x) (f y) := by
  let S := Set.Icc (fun _ : Fin n => (-1:ℝ)) (fun _ => (1:ℝ))
  have c := h.comp (continuous_pad n)
  have a : IsCompact S := isCompact_Icc
  obtain ⟨δ,hd,r⟩ := Metric.uniformContinuousOn_iff_le.mp
    (a.uniformContinuousOn_of_continuous c.continuousOn) ε he
  refine ⟨δ,hd,?_⟩
  intro x y hx hy ne i
  have z := (dist_pi_le_iff he.le).mp (r _ hx.restrict_mem _ hy.restrict_mem (ne.dist n)) i
  simpa only [comp_apply,pad_restrict hx,pad_restrict hy,Real.dist_eq] using z

theorem code_separation (ι : Type) [Fintype ι] (L : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : Coord ι, Sparse L x → Sparse L y → UnitW x → UnitW y →
      Close (δ+δ) (code (width L) x) (code (width L) y) → Gap ε x y := by
  obtain ⟨d,p,b⟩ := uniform_vector (width L) (unpack_ct (ι:=ι) L) e
  refine ⟨d/2,by positivity,?_⟩
  intro x y sx sy hx hy c
  simpa only [unpack_code sx,unpack_code sy] using
    b _ _ (code_in _ hx) (code_in _ hy) (c.mono (by linarith))

end Decoder

section Spread

variable {V ι : Type} [Fintype ι] {s u : List V} {lab : V → ι}
  {x y : V × Coord ι} {ε δ a b : ℝ}

structure Places (lab : V → ι) (s : List V) (x : V × Coord ι) : Prop where
  base : x.1 ∈ s
  unit : UnitW x.2
  total : ∑ i, x.2 i = 1
  held : ∀ i, x.2 i ≠ 0 → ∃ z ∈ s, lab z = i

theorem Places.mono (h : Places lab s x) (sub : s ⊆ u) : Places lab u x :=
  ⟨sub h.base,h.unit,h.total,fun i hi => by
    obtain ⟨z,hz,e⟩ := h.held i hi
    exact ⟨z,sub hz,e⟩⟩

theorem Places.sparse (h : Places lab s x) : Sparse s.length x.2 := by
  refine ⟨s.toFinset.image lab,card_image_le.trans (List.toFinset_card_le _),?_⟩
  intro i hi
  by_contra e
  obtain ⟨z,hz,rfl⟩ := h.held i e
  exact hi (mem_image_of_mem _ (List.mem_toFinset.mpr hz))

def apex (lab : V → ι) (v : V) := (v,basis (lab v))
def dock (i : ι) (x : V × Coord ι) := (x.1,basis i)
def drag (i : ι) (p : (V × Coord ι) × ℝ) : V × Coord ι :=
  (p.1.1,fun j => (1-p.2)*p.1.2 j + p.2*basis i j)

end Spread

section

variable {V ι : Type} {s u : List V} {lab : V → ι}
  {x y : V × Coord ι} {ε δ a b : ℝ}

theorem basis_unit (i : ι) : UnitW (basis i) := by
  intro j
  unfold basis
  split <;> simp

end

section Spread

variable {V ι : Type} [Fintype ι] {s u : List V} {lab : V → ι}
  {x y : V × Coord ι} {ε δ a b : ℝ}

theorem basis_total (i : ι) : ∑ j, basis i j = 1 := by simp [basis]

theorem place_basis {v u : V} (a : v ∈ s) (b : u ∈ s) :
    Places lab s (u,basis (lab v)) := by
  refine ⟨b,basis_unit _,basis_total _,?_⟩
  intro i hi
  exact ⟨v,a,by by_contra h;exact hi (if_neg (Ne.symm h))⟩

theorem Places.drag {v : V} (h : Places lab s x) (hv : v ∈ s)
    (ha : 0 ≤ a ∧ a ≤ 1) : Places lab s (OddDegree.drag (lab v) (x,a)) := by
  simp only [OddDegree.drag]
  refine ⟨h.base,?_,?_,?_⟩
  · intro j
    have p := basis_unit (lab v) j
    have q := h.unit j
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) q.1) (mul_nonneg ha.1 p.1),
      by nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr q.2),
        mul_nonneg ha.1 (sub_nonneg.mpr p.2)]⟩
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, basis_total, h.total]; ring
  · intro j hj
    by_cases e : j = lab v
    · exact ⟨v,hv,e.symm⟩
    exact h.held j (fun eq => hj (by simp [basis,e,eq]))

end Spread

section

variable {V ι : Type} {s u : List V} {lab : V → ι}
  {x y : V × Coord ι} {ε δ a b : ℝ}

theorem drag_bound (i : ι) (h : Gap δ x.2 y.2) (uy : UnitW y.2)
    (ha : 0 ≤ a ∧ a ≤ 1) (hab : |a-b| ≤ ε) :
    Gap (δ+ε) (drag i (x,a)).2 (drag i (y,b)).2 := by
  intro j
  have p := basis_unit i j
  have q := uy j
  have r : |basis i j - y.2 j| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  simp only [drag]
  rw [show (1-a)*x.2 j + a*basis i j - ((1-b)*y.2 j + b*basis i j)
    = (1-a)*(x.2 j-y.2 j) + (a-b)*(basis i j-y.2 j) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ha.2)]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (by linarith [ha.1])).trans (h _))
    ((mul_le_of_le_one_right (abs_nonneg _) r).trans hab)

end

section Cylinder

variable {V ι : Type} {s : List V} {lab : V → ι} {v : V}
  {B : Chain (V × Coord ι)} {n j : ℕ} {ε δ : ℝ}

def fill (lab : V → ι) (j : ℕ) (v : V) (B : Chain (V × Coord ι)) :=
  push (drag (lab v)) (boxProd B (half j)) + cone (apex lab v) (push (dock (lab v)) B)

theorem drag_zero (i : ι) : (drag (V:=V) i ∘ fun x => (x,0)) = id := by
  ext x <;> simp [drag]

theorem drag_one (i : ι) : (drag (V:=V) i ∘ fun x => (x,1)) = dock i := by
  ext x <;> simp [drag,dock]

theorem fill_boundary (lab : V → ι) (j : ℕ) (v : V) (h : bd B = 0)
    (e : B [] = 0) : bd (fill lab j v B) = B := by
  rw [fill,map_add,bd_cone,bd_push,bd_push,bd_prod,h,(dim_half _).no_mass (by decide),
    mul_zero,zero_smul,add_zero,map_zero,map_zero,map_zero,LinearMap.zero_apply,
    zero_add,add_zero,bd_half,map_add,prod_point _ e,prod_point _ e,map_add,
    push_comp,push_comp,drag_zero,drag_one,push_id,add_assoc,twice,add_zero]

theorem fill_dim (lab : V → ι) (j : ℕ) (v : V) (h : Dim B n) :
    Dim (fill lab j v B) (n+1) := by
  refine Dim.add ((h.prod (dim_half _)).push _) (cone_on _ ?_)
  intro s hs
  rw [List.length_cons,(h.push _) s hs]

variable [Fintype ι]
structure Tiled (lab : V → ι) (s : List V) (δ : ℝ) (u : List (V × Coord ι)) : Prop where
  roots : ∀ x ∈ u, Places lab s x
  narrow : ∀ x ∈ u, ∀ y ∈ u, Gap δ x.2 y.2

theorem Tiled.mono {t : List V} {u : List (V × Coord ι)}
    (h : Tiled lab s δ u) (a : s ⊆ t) : Tiled lab t δ u :=
  ⟨fun _ hx => (h.roots _ hx).mono a,h.narrow⟩

theorem fill_tiled (h : On B (Tiled lab s δ)) (hv : v ∈ s)
    (d : 0 ≤ δ) (e : 0 ≤ ε) (a : 1 ≤ ε * 2^j) :
    On (fill lab j v B) (Tiled lab s (δ+ε)) := by
  refine On.add (push_on _ ?_) (cone_on _ ?_)
  · refine prod_on ?_
    intro l hl t ht u hu
    obtain ⟨c,r⟩ := small_seg j (a:=0) (b:=1) zero_le_one (by simpa using a) t ht
    have k := h l hl
    constructor
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      obtain ⟨f,g⟩ := hu.2 _ hy
      exact (k.roots _ f).drag hv (c _ g)
    · intro x hx y hy
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
      obtain ⟨p1,p2⟩ := hu.2 _ hp
      obtain ⟨q1,q2⟩ := hu.2 _ hq
      exact drag_bound _ (k.narrow _ p1 _ q1) (k.roots _ q1).unit (c _ p2) (r _ p2 _ q2)
  · refine push_on _ ?_
    intro l hl
    have c (x) (hx : x ∈ apex lab v :: l.map (dock (lab v))) :
        Places lab s x ∧ x.2 = basis (lab v) := by
      rcases List.mem_cons.mp hx with rfl|h'
      · exact ⟨place_basis hv hv,rfl⟩
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h'
      exact ⟨place_basis hv ((h l hl).roots _ hy).base,rfl⟩
    refine ⟨fun x hx => (c x hx).1,?_⟩
    intro x hx y hy i
    rw [(c x hx).2,(c y hy).2,sub_self,abs_zero]
    exact add_nonneg d e

end Cylinder

section RefineCell

variable {V ι : Type} (lab : V → ι) (j : ℕ) {n : ℕ} {ε : ℝ} {C : Chain V}

/-- Resolve the weight coordinates in a simplex without introducing
any new projected vertices. One cylinder per dimension suffices. -/
def tile : ℕ → Chain V →ₗ[K] Chain (V × Coord ι)
  | 0 => extend (fun _ => atom [])
  | k+1 =>
    let prev := tile k
    extend fun s =>
      match s with
      | [] => 0
      | v::t => if k = 0 then atom [apex lab v] else
          fill lab j v (prev (bd (atom (v::t))))

@[simp] theorem tile_empty (s : List V) :
    tile lab j 0 (atom s) = atom [] := by rw [tile,extend_atom]
@[simp] theorem tile_single (v : V) :
    tile lab j 1 (atom [v]) = atom [apex lab v] := by simp [tile]
theorem tile_cons (n : ℕ) (v : V) (s : List V) :
    tile lab j (n+2) (atom (v::s)) =
     fill lab j v (tile lab j (n+1) (bd (atom (v::s)))) := by
  rw [tile,extend_atom]
  simp

def Length (C : Chain V) (n : ℕ) : Prop := On C (fun s => s.length = n)

theorem Length.faces (h : Length C (n+1)) : Length (bd C) n :=
  (show Dim C n from h).bd

theorem Length.nonempty (h : Length C (n+1)) : C [] = 0 :=
  not_ne_iff.mp fun e => Nat.zero_ne_add_one _ (h [] e)

theorem tile_length (h : Length C n) : Length (tile lab j n C) n := by
  induction n generalizing C with
  | zero =>
    refine On.transform h _ ?_
    intro s _
    rw [tile_empty]
    exact On.single rfl
  | succ k ih =>
    refine On.transform h _ ?_
    intro s hs
    cases s with
    | nil => simp at hs
    | cons v t =>
      cases k with
      | zero =>
        have e : t = [] := List.eq_nil_of_length_eq_zero (Nat.add_right_cancel hs)
        rw [e,tile_single];exact On.single rfl
      | succ k =>
        rw [tile_cons]
        exact fill_dim lab j v (n:=k) (ih (Length.faces (On.single hs)))

theorem tile_boundary (h : Length C n) :
    bd (tile lab j n C) = tile lab j (n-1) (bd C) := by
  induction n generalizing C with
  | zero =>
    refine compare_on C (bd.comp (tile lab j 0)) ((tile lab j (0-1)).comp bd) ?_
    intro s hs
    simp [List.eq_nil_of_length_eq_zero (h s hs)]
  | succ k ih =>
    refine compare_on C (bd.comp (tile lab j (k+1))) ((tile lab j k).comp bd) ?_
    intro s hs
    have len := h s hs
    simp only [LinearMap.comp_apply]
    cases s with
    | nil => simp at len
    | cons v t =>
      cases k with
      | zero =>
        have e : t = [] := List.eq_nil_of_length_eq_zero (Nat.add_right_cancel len)
        simp [e]
      | succ k =>
        rw [tile_cons]
        have a := Length.faces (C:=atom (v::t)) (n:=k+1) (On.single len)
        exact fill_boundary lab j v (by rw [ih a,bd_bd,map_zero]) (tile_length lab j a).nonempty

variable [Fintype ι] {lab j}
theorem tile_tiled (e : 0 ≤ ε) (h : 1 ≤ ε * 2^j) (s : List V) (l : s.length = n) :
    On (tile lab j n (atom s)) (Tiled lab s (n*ε)) := by
  induction n generalizing s with
  | zero =>
    rw [tile_empty]
    exact On.single ⟨by simp,by simp⟩
  | succ k ih =>
    cases s with
    | nil => simp at l
    | cons v t =>
      cases k with
      | zero =>
        have b : t = [] := List.eq_nil_of_length_eq_zero (Nat.add_right_cancel l)
        rw [b,tile_single]
        apply On.single
        constructor
        · intro x hx;rw [List.mem_singleton.mp hx];exact place_basis (by simp) (by simp)
        · intro x hx y hy i
          simp [List.mem_singleton.mp hx,List.mem_singleton.mp hy,e]
      | succ k =>
        rw [tile_cons,Nat.cast_succ,add_mul,one_mul]
        refine fill_tiled ?_ (by simp) (by positivity) e h
        refine On.transform (faces_sub (v::t)) _ ?_
        intro u hu
        exact (ih u (Nat.add_right_cancel (hu.2.trans l))).mono
          fun _ ha => ha.mono hu.1.subset

end RefineCell

section Deform

variable {V ι : Type} (lab : V → ι) (j : ℕ) {n : ℕ} {ε : ℝ} {C : Chain V}

def forgetTile (n : ℕ) : Chain V →ₗ[K] Chain V :=
  (push Prod.fst).comp (tile lab j n)

theorem forget_bd (h : Length C n) :
    bd (forgetTile lab j n C) = forgetTile lab j (n-1) (bd C) := by
  rw [forgetTile,LinearMap.comp_apply,bd_push,tile_boundary _ _ h]
  rfl

def deform : ℕ → Chain V →ₗ[K] Chain V
  | 0 => 0
  | k+1 =>
    let prev := deform k
    extend fun s =>
      match s with
      | [] => 0
      | v::t => cone v (forgetTile lab j (k+1) (atom (v::t)) +
          atom (v::t) + prev (bd (atom (v::t))))

theorem deform_cons (k : ℕ) (v : V) (t : List V) :
    deform lab j (k+1) (atom (v::t)) = cone v (forgetTile lab j (k+1) (atom (v::t)) +
          atom (v::t) + deform lab j k (bd (atom (v::t)))) := by
  rw [deform,extend_atom]

theorem deform_eq (h : Length C n) :
    bd (deform lab j n C) = forgetTile lab j n C + C + deform lab j (n-1) (bd C) := by
  induction n generalizing C with
  | zero =>
    refine compare_on C (bd.comp (deform lab j 0))
      (forgetTile lab j 0 + LinearMap.id + (deform lab j (0-1)).comp bd) ?_
    intro t ht
    simp [List.eq_nil_of_length_eq_zero (h t ht),deform,forgetTile]
  | succ m ih =>
    refine compare_on C (bd.comp (deform lab j (m+1)))
      (forgetTile lab j (m+1) + LinearMap.id + (deform lab j m).comp bd) ?_
    intro t ht
    have len := h t ht
    cases t with
    | nil => simp at len
    | cons v t =>
      have hm : Length (atom (v::t)) (m+1) := On.single len
      simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.id_apply]
      rw [deform_cons,bd_cone,map_add bd,map_add bd,forget_bd _ _ hm,ih hm.faces,bd_bd,
        map_zero,add_zero,Nat.add_sub_cancel,twice,map_zero,add_zero]

end Deform

section Preserve

variable {V ι : Type} [Fintype ι] {lab : V → ι} {j n : ℕ} {ε : ℝ} {C : Chain V}
  {p : V → Vec}

theorem deform_sub (e : 0 ≤ ε) (a : 1 ≤ ε * 2^j) (s : List V) (l : s.length = n) :
    On (deform lab j n (atom s)) (fun u => u.length = n+1 ∧ u ⊆ s) := by
  induction n generalizing s with
  | zero => rw [deform,LinearMap.zero_apply];exact On.zero _
  | succ m ih =>
    cases s with
    | nil => simp at l
    | cons v t =>
      rw [deform_cons]
      have w : On (forgetTile lab j (m+1) (atom (v::t))) (fun u => u.length = m+1 ∧ u ⊆ v::t) := by
        refine push_on _ ?_
        intro u hu
        refine ⟨(List.length_map _).trans (tile_length lab j (n:=m+1) (On.single l) u hu),?_⟩
        intro x hx
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
        exact ((tile_tiled (lab:=lab) e a _ l u hu).roots _ hz).base
      have b : On (deform lab j m (bd (atom (v::t)))) (fun u => u.length = m+1 ∧ u ⊆ v::t) := by
        refine On.transform (faces_sub _) _ ?_
        intro s hs
        refine (ih s (Nat.add_right_cancel (hs.2.trans l))).mono ?_
        exact fun _ h => ⟨h.1,List.Subset.trans h.2 hs.1.subset⟩
      refine cone_on _ ?_
      intro u hu
      obtain ⟨f,g⟩ := ((w.add (On.single ⟨l,List.Subset.refl _⟩)).add b) u hu
      exact ⟨by rw [List.length_cons,f],List.cons_subset.mpr ⟨List.mem_cons_self,g⟩⟩

theorem tile_box (lab : V → ι) (h : BoxCycle n p C) (hn : 0 < n)
    (e : 0 ≤ ε) (a : 1 ≤ ε * 2^j) :
    BoxCycle n (p ∘ Prod.fst) (tile lab j (n+1) C) := by
  have w : Length C (n+1) := h.dim
  refine ⟨tile_length lab j w,?_,?_,?_⟩
  · refine On.transform (On.and w h.inside) _ ?_
    rintro s ⟨hs,l⟩
    -- Use only vertices of this old simplex.
    exact (tile_tiled e a s hs).mono fun u hu x hx => l _ (hu.roots x hx).base
  · rw [tile_boundary _ _ w,Nat.add_sub_cancel]
    refine On.transform (On.and w.faces h.wall) _ ?_
    rintro s ⟨l,r⟩
    exact (tile_tiled e a s l).mono fun u hu => r.pull (fun _ hx => (hu.roots _ hx).base)
  · have z : degree (bits n p) (deform lab j n (bd C)) = 0 := by
      refine zero_on _ _ ?_
      intro t ht
      obtain ⟨s,hs,u⟩ := On.exists_origin (deform lab j n) ht
      obtain ⟨l,r⟩ := deform_sub (lab:=lab) e a s (h.dim.bd s hs) t u
      have z : Wall n p t := (h.wall s hs).pull (f:=id) (fun _ hx => r hx)
      exact degree_vanish (by simp [l]) ((wall_relative p hn).fixed _ z)
    have hh := congrArg (degree (bits n p)) (deform_eq lab j w)
    rw [degree_bd,map_add,map_add,Nat.add_sub_cancel,z,add_zero,h.odd,forgetTile,
      LinearMap.comp_apply,degree_push,pull_bits] at hh
    exact kcancel.mp hh.symm

end Preserve

section PairChoose

variable {U V W : Type} {n m : ℕ} {p : V → Vec} {q : W → Vec} {C : Chain U}
  {a : U → V} {b : U → W} {P : List V → Prop} {Q : List W → Prop}

def Admits (n : ℕ) (p : V → Vec) (P : List V → Prop) : Prop :=
  ∃ C, BoxCycle n p C ∧ On C P

theorem cycle_admits
    (c : CycleIn (bits n (p ∘ a)) (fun t => Inside n (p ∘ a) t ∧ P (t.map a))
      (Wall n (p ∘ a))) : Admits n p P := by
  obtain ⟨D,d,g,w,o⟩ := c
  rw [length_bits] at d
  have h : BoxCycle n (p ∘ a) D := ⟨d,fun _ ht => (g _ ht).1,w,o⟩
  exact ⟨_,h.map a rfl,push_on a fun _ ht => (g _ ht).2⟩

theorem JointBox.choose (c : JointBox n m (p ∘ a) (q ∘ b) C)
    (hn : 0 < n) (hm : 0 < m)
    (h : On C fun s => (∀ t : List U, t ⊆ s → P (t.map a)) ∨
      (∀ t : List U, t ⊆ s → Q (t.map b))) : Admits n p P ∨ Admits m q Q := by
  refine Or.imp cycle_admits cycle_admits (alternative
    (g:=bits n (p ∘ a)) (h:=bits m (q ∘ b)) (by simpa using c.dim)
    (by simpa) (by simpa) (wall_relative _ hn) (wall_relative _ hm) c.wall c.odd _ _ ?_)
  intro s hs
  rcases h _ hs with l|r
  · exact .inl ⟨(c.l _ hs).sub (List.take_sublist _ _).subset,l _ (List.take_sublist _ _).subset⟩
  · exact .inr ⟨(c.r _ hs).sub (List.drop_sublist _ _).subset,r _ (List.drop_sublist _ _).subset⟩

def Allowed (A : Chain V) (m : ℕ) (δ : ℝ) (P : V → Vec → Prop) (t : List (V × Vec)) :=
  Inside m Prod.snd t ∧ Fine Prod.snd δ t ∧ (∀ x ∈ t, P x.1 x.2) ∧
    ∃ s, A s ≠ 0 ∧ ∀ x ∈ t, x.1 ∈ s

def Can (A : Chain V) (n : ℕ) (p : V → Vec) (m : ℕ) (δ : ℝ) (P : V → Vec → Prop) :=
  Admits n (p ∘ Prod.fst) (Allowed A m δ P)

def Stuck {ι : Type} [Fintype ι] (lab : V → ι) (A : Chain V) (n m : ℕ)
    (δ : ℝ) (P : V → Vec → Prop) (x z : Vec) : Prop :=
  ∃ s, A s ≠ 0 ∧ ∃ w, Places lab s w ∧ z = code (width (n+1)) w.2 ∧
    ∃ v ∈ s, ∃ y, InBox m y ∧ Close δ x y ∧ ¬ P v y

abbrev LinkV (V ι : Type) := (V × Coord ι) × Vec
def firstV {ι : Type} (x : LinkV V ι) : V × Vec := (x.1.1,x.2)
def recordV {ι : Type} [Fintype ι] (n : ℕ) (x : LinkV V ι) : Vec × Vec :=
  (x.2,code (width (n+1)) x.1.2)

end PairChoose

section Board

variable {V ι : Type} [Fintype ι] {lab : V → ι} {A : Chain V} {n m : ℕ}
  {δ ε : ℝ} {P : V → Vec → Prop} {s : List V} {u t : List (LinkV V ι)}

structure Board (lab : V → ι) (s : List V) (n m : ℕ) (δ ε : ℝ) (u : List (LinkV V ι)) : Prop where
  coord : Inside m Prod.snd u
  fine : Fine Prod.snd (min ε δ) u
  loc : ∀ x ∈ u, Places lab s x.1
  spread : Fine (Prod.snd ∘ recordV n) ε u

theorem Board.yes (b : Board lab s n m δ ε u) (h : A s ≠ 0)
    (g : ∀ x ∈ u, P x.1.1 x.2) (sub : t ⊆ u) : Allowed A m δ P (t.map firstV) := by
  refine ⟨(inside_map _).mp (b.coord.sub sub),
    (fine_map _).mp ((b.fine.sub sub).mono (min_le_right _ _)),?_,s,h,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact g _ (sub hy)
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact (b.loc _ (sub hy)).base

theorem Board.no (b : Board lab s n m δ ε u) (h : A s ≠ 0)
    {a : LinkV V ι} (ha : a ∈ u) (g : ¬ P a.1.1 a.2) (sub : t ⊆ u) :
    Well (width (n+1)) ε (Stuck lab A n m δ P) (t.map (recordV n)) := by
  refine ⟨(inside_map _).mp ?_,(fine_map _).mp ((b.fine.sub sub).mono (min_le_left _ _)),
    (fine_map _).mp (b.spread.sub sub),?_⟩
  · intro x hx
    exact code_in _ (b.loc _ (sub hx)).unit
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact ⟨s,h,_,b.loc _ (sub hy),rfl,_,(b.loc _ ha).base,_,b.coord _ ha,
      (b.fine _ (sub hy) _ ha).mono (min_le_right _ _),g⟩

theorem board_for {r : List (V × Coord ι)} {v : List Vec} {η : ℝ}
    (ee : (↑(n+1 : ℕ):ℝ)*η = ε) (e : 0 ≤ ε)
    (w : Tiled lab s (↑(n+1 : ℕ)*η) r) (a : Inside m id v)
    (b : Fine id (min ε δ) v) (p : ShuffleOf r v u) :
    Board lab s n m δ ε u := by
  rw [ee] at w
  exact ⟨fun _ hx => a _ (p.2 _ hx).2,
    fun _ hx _ hy => b _ (p.2 _ hx).2 _ (p.2 _ hy).2,
    fun _ hx => w.roots _ (p.2 _ hx).1,
    fun _ hx _ hy => code_gap _ e (w.narrow _ (p.2 _ hx).1 _ (p.2 _ hy).1)⟩

end Board

section Dilemma

variable {V ι : Type} [Fintype ι] {A : Chain V} {n m : ℕ}
  {δ ε : ℝ} {P : V → Vec → Prop} {p : V → Vec}

theorem stuck_or_can (lab : V → ι) (a : BoxCycle n p A) (hn : 0 < n)
    (hm : 0 < m) (d : 0 < δ) :
    Can A n p m δ P ∨ Many m (width (n+1)) (Stuck lab A n m δ P) := by
  by_cases c : Can A n p m δ P
  · exact .inl c
  refine .inr ?_
  intro ε he
  let η := ε/((n+1:ℕ):ℝ)
  have hη : 0 < η := by unfold η;positivity
  have ee : ((n+1:ℕ):ℝ)*η = ε := mul_div_cancel₀ ε (by positivity)
  obtain ⟨j,hj⟩ := mesh_exists hη
  obtain ⟨r,hr⟩ := mesh_exists (lt_min he d)
  let W := boxProd (tile lab j (n+1) A) (full r m)
  have g : JointBox n m ((p ∘ Prod.fst) ∘ firstV) (Prod.fst ∘ (recordV n)) W :=
    (tile_box lab a hn hη.le hj).product (full_cycle m hr)
  suffices two : Admits n (p ∘ Prod.fst) (Allowed A m δ P) ∨
      Admits m Prod.fst (Well (width (n+1)) ε (Stuck lab A n m δ P)) by
    obtain ⟨C,b,k⟩ := two.resolve_left c
    exact ⟨C,Well.graph b k⟩
  refine g.choose hn hm (prod_on ?_)
  intro t ht v hv u hu
  obtain ⟨s,hs,bit⟩ := On.exists_origin (tile lab j (n+1)) ht
  obtain ⟨x,y⟩ := full_mesh m hr _ hv
  have b := board_for ee he.le (tile_tiled hη.le hj s (a.dim s hs) t bit) x y hu
  by_cases ok : ∀ w ∈ u, P w.1.1 w.2
  · exact .inl (fun _ sub => b.yes hs ok sub)
  push Not at ok
  obtain ⟨w,hw,fail⟩ := ok
  exact .inr (fun _ sub => b.no hs hw fail sub)

theorem Places.large {lab : V → ι} {s : List V} {x : V × Coord ι}
    (a : Places lab s x) : ∃ i, 1 ≤ x.2 i * ((s.length:ℝ)+1) := by
  obtain ⟨S,hS,r⟩ := a.sparse
  have le : (S.card:ℝ) ≤ s.length := by exact_mod_cast hS
  have t : ∑ i ∈ S, x.2 i = 1 := by
    rw [← a.total]
    exact sum_subset (subset_univ _) (fun i _ hi => r _ hi)
  by_contra! none
  have f := sum_le_sum (s:=S) (fun i _ => (none i).le)
  rw [← sum_mul,t,sum_const,nsmul_eq_mul] at f
  linarith

end Dilemma

section CommonTag

variable {V ι : Type} [Fintype ι] {A : Chain V} {n m : ℕ}
  {δ ε : ℝ} {P : V → Vec → Prop} {p : V → Vec}

def Occurs (A : Chain V) (v : V) := ∃ s, A s ≠ 0 ∧ v ∈ s

def Tags (A : Chain V) (lab : V → ι) :=
  ∀ u v, Occurs A u → Occurs A v → lab u = lab v → u = v

theorem tag_set (a : BoxCycle n p A) :
    ∃ U : Finset V, ∃ lab : V → ↥U, Tags A lab := by
  let U := A.support.biUnion (fun s => s.toFinset)
  have ok : ∀ x, Occurs A x → x ∈ U := by
    rintro x ⟨s,hs,hx⟩
    exact mem_biUnion.mpr ⟨s,Finsupp.mem_support_iff.mpr hs,List.mem_toFinset.mpr hx⟩
  obtain ⟨s,hs,x,hx⟩ := a.exists
  let lab (y : V) : ↥U := if h : y ∈ U then ⟨y,h⟩ else ⟨x,ok _ ⟨s,hs,hx⟩⟩
  refine ⟨U,lab,?_⟩
  intro y z hy hz e
  simpa [lab,ok _ hy,ok _ hz] using congrArg Subtype.val e

def Neighbor (A : Chain V) (v u : V) := ∃ s, A s ≠ 0 ∧ v ∈ s ∧ u ∈ s

theorem common_tag {lab : V → ι} (t : Tags A lab) (a : BoxCycle n p A)
    (m : ℕ) (δ : ℝ) (P : V → Vec → Prop) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ z : Vec, ∃ v, Occurs A v ∧
      ∀ x y, Stuck lab A n m δ P x y → Close τ y z →
        ∃ u, Neighbor A v u ∧ ∃ w, InBox m w ∧ Close δ x w ∧ ¬ P u w := by
  let L := ((n+1:ℕ):ℝ)+1
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨τ,hτ,read⟩ := code_separation ι (n+1) (show 0 < 1/(2*L) by positivity)
  refine ⟨τ,hτ,?_⟩
  intro z
  by_cases haveX : ∃ x y, Stuck lab A n m δ P x y ∧ Close τ y z
  · obtain ⟨_,_,⟨s,hs,w,h,rfl,_⟩,near⟩ := haveX
    have ls := a.dim _ hs
    obtain ⟨i,big⟩ := h.large
    rw [ls] at big
    change 1 ≤ w.2 i * L at big
    obtain ⟨v,hv,labv⟩ := h.held i (fun e => by norm_num [e] at big)
    refine ⟨v,⟨s,hs,hv⟩,?_⟩
    rintro x _ ⟨r,hr,f,hf,rfl,u,hu,g⟩ close
    have d := read w.2 f.2 (ls ▸ h.sparse) ((a.dim r hr) ▸ hf.sparse) h.unit hf.unit
      (near.trans close.symm)
    have nz : f.2 i ≠ 0 := by
      intro eq
      have l := (abs_le.mp (d i)).2
      rw [eq,sub_zero,le_div_iff₀ (by positivity)] at l
      linarith
    obtain ⟨y,hy,laby⟩ := hf.held i nz
    have eq := t v y ⟨s,hs,hv⟩ ⟨r,hr,hy⟩ (labv.trans laby.symm)
    exact ⟨u,⟨r,hr,eq.symm ▸ hy,hu⟩,g⟩
  · obtain ⟨s,hs,x,hx⟩ := a.exists
    exact ⟨x,⟨s,hs,hx⟩,fun p q r e => (haveX ⟨p,q,r,e⟩).elim⟩

end CommonTag

section GeometricChoice

variable {V : Type} {A : Chain V} {n m s : ℕ}
  {δ M : ℝ} {P : V → Vec → Prop} {p : V → Vec}

/-- A small set of words, allowed to depend on a vertex, must explain
all failures near it, even with a specified amount of bit damage.
Then a cycle of successes of the original degree exists. -/
theorem BoxCycle.select (a : BoxCycle n p A) (hn : 0 < n)
    (hm : 0 < m) (hd : 0 < δ) (hs : 8 ≤ s) (pos : 0 < M)
    (bound : ((width (n+1):ℕ):ℝ)+1 ≤ 512*M)
    {I : Type} [Fintype I] (J : I → Type) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (e : ∀ i, J i → Fin m) (he : ∀ i, Injective (e i))
    (test : ∀ v, Occurs A v → ∃ i, (Fintype.card (J i):ℝ) ≤ 16*(s:ℝ)^4*M ∧
      ∃ B : Finset (J i → Bool), 4*B.card ≤ Fintype.card (J i → Bool) ∧
      ∀ u, Neighbor A v u → ∀ x y, InBox m y → Close δ x y → ¬ P u y →
      ∀ w, faults s (e i) w x ≤ 4096*(s:ℝ)^3*M → w ∈ B) :
    Can A n p m δ P := by
  obtain ⟨_,lab,t⟩ := tag_set a
  rcases stuck_or_can (P:=P) lab a hn hm hd with done|bad
  · exact done
  obtain ⟨τ,ht,common⟩ := common_tag t a m δ P
  obtain ⟨z,_,all⟩ := bad.waist ht hs pos bound J e he
  obtain ⟨v,hv,atv⟩ := common z
  obtain ⟨i,hi,B,b,r⟩ := test v hv
  obtain ⟨x,y,f,u,w,out,c⟩ := all i hi B b
  obtain ⟨v',h',q,hq,hx,no⟩ := atv x y f u
  exact (out (r _ h' _ _ hq hx no w c)).elim

end GeometricChoice

section Rounding

variable {ι : Type} {f g : Coord ι → ℝ}

def Multi (f : Coord ι → ℝ) : Prop := ∀ (x : Coord ι) (i : ι),
  f x = (1-x i)*f (update x i 0) + x i*f (update x i 1)

theorem Multi.sum {α : Type} {s : Finset α} {h : α → Coord ι → ℝ}
    (a : ∀ u ∈ s, Multi (h u)) : Multi (fun x => ∑ u ∈ s, h u x) := by
  intro x i
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun u hu => a u hu x i

theorem Multi.sub (a : Multi f) (b : Multi g) : Multi (fun x => f x - g x) := by
  intro x i
  dsimp only
  rw [a x i,b x i];ring

theorem Multi.const_mul (r : ℝ) (a : Multi f) : Multi (fun x => r*f x) := by
  intro x i
  dsimp only
  rw [a x i];ring

theorem Multi.eval (j : ι) : Multi (fun x => x j) := by
  intro x i
  dsimp only
  by_cases e : j = i
  · simp [e]
  rw [update_of_ne e,update_of_ne e];ring

theorem Multi.pair (j k : ι) (u : j ≠ k) : Multi (fun x => x j * x k) := by
  intro x i
  dsimp only
  by_cases a : j = i
  · subst j
    rw [update_self,update_self,update_of_ne (Ne.symm u),update_of_ne (Ne.symm u)];ring
  by_cases b : k = i
  · rw [b,update_self,update_self,update_of_ne a,update_of_ne a];ring
  rw [update_of_ne a,update_of_ne a,update_of_ne b,update_of_ne b];ring

theorem Multi.endpoints (h : Multi f) (s : Finset ι) {x : Coord ι} (a : UnitW x) :
    ∃ y, UnitW y ∧ f x ≤ f y ∧ (∀ i ∈ s, y i = 0 ∨ y i = 1) ∧ ∀ i ∉ s, y i = x i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x,a,le_rfl,by simp,fun _ _ => rfl⟩
  | @insert i s hi ih =>
    obtain ⟨y,u,g,r,t⟩ := ih
    have ex : ∃ v : ℝ, (v = 0 ∨ v = 1) ∧ f y ≤ f (update y i v) := by
      have l := h y i
      rcases le_total (f (update y i 0)) (f (update y i 1)) with b|b
      · exact ⟨1,.inr rfl,by nlinarith [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr (u i).2)]⟩
      · exact ⟨0,.inl rfl,by nlinarith [mul_le_mul_of_nonneg_left b (u i).1]⟩
    obtain ⟨v,hv,w⟩ := ex
    refine ⟨update y i v,?_,g.trans w,?_,?_⟩
    · intro j
      by_cases eq : j = i
      · rcases hv with rfl|rfl <;> simp [eq]
      rw [update_of_ne eq];exact u j
    · intro j hj
      rcases mem_insert.mp hj with rfl|b
      · rwa [update_self]
      rw [update_of_ne (show j ≠ i from by rintro rfl;exact hi b)]
      exact r j b
    · intro j hj
      rw [update_of_ne (show j ≠ i from fun e => hj (mem_insert.mpr (.inl e)))]
      exact t _ (fun b => hj (mem_insert_of_mem b))

def binary (U : Finset ι) (i : ι) : ℝ := if i ∈ U then 1 else 0

theorem Multi.round [Fintype ι] (h : Multi f) {x : Coord ι} (a : UnitW x) :
    ∃ U : Finset ι, f x ≤ f (binary U) ∧ ∀ i ∈ U, 0 < x i := by
  let S := univ.filter (fun i => 0 < x i)
  obtain ⟨y,_,b,c,r⟩ := h.endpoints S a
  have z (i : ι) (hi : ¬ 0 < x i) : y i = 0 :=
    (r i (by simp [S,hi])).trans (le_antisymm (le_of_not_gt hi) (a i).1)
  let U := univ.filter (fun i => y i = 1)
  have e : binary U = y := by
    ext i
    by_cases p : 0 < x i
    · rcases c i (by simp [S,p]) with d|d <;> simp [binary,U,d]
    · simp [binary,U,z i p]
  refine ⟨U,by rw [e];exact b,?_⟩
  intro i hi
  by_contra f
  simp [U,z i f] at hi

end Rounding

section RowPay

variable {ι : Type} {D t : ℝ} {S : Finset ι} {x : Coord ι}

def collisions (S : Finset ι) (x : Coord ι) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, x i * x j

def pay (D t : ℝ) (S : Finset ι) (x : Coord ι) : ℝ :=
  D*(7*(∑ i ∈ S, x i) - 8*collisions S x) - t*(∑ i ∈ S, x i)

theorem multi_pay (D t : ℝ) (S : Finset ι) : Multi (pay D t S) := by
  have a : Multi (fun x : Coord ι => ∑ i ∈ S, x i) :=
    Multi.sum (h:=fun i x => x i) (fun i _ => Multi.eval i)
  have b : Multi (collisions S) := by
    refine Multi.sum (h:=fun i x => ∑ j ∈ S.erase i, x i*x j) ?_
    intro i _
    refine Multi.sum (h:=fun j x => x i * x j) ?_
    exact fun j hj => Multi.pair i j (mem_erase.mp hj).1.symm
  exact (Multi.const_mul D ((Multi.const_mul 7 a).sub (Multi.const_mul 8 b))).sub
    (Multi.const_mul t a)

theorem collision_value (S : Finset ι) (x : Coord ι) :
    collisions S x = (∑ i ∈ S, x i)^2 - ∑ i ∈ S, x i*x i := by
  rw [sq,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i hi
  rw [mul_sum,eq_sub_iff_add_eq]
  exact sum_erase_add _ _ hi

def quarter (x : Coord ι) (i : ι) := x i/4

theorem pay_quarter (d : 0 ≤ D) (ht : 0 ≤ t) (hx : UnitW x) (u : ∑ i ∈ S, x i ≤ 1) :
    (5*D*(∑ i ∈ S, x i) - t)/4 ≤ pay D t S (quarter x) := by
  have l : 0 ≤ ∑ i ∈ S, x i := sum_nonneg fun i _ => (hx i).1
  have e : (∑ i ∈ S, quarter x i) = (∑ i ∈ S, x i)/4 := by
    simp only [quarter,div_eq_mul_inv,sum_mul]
  have c : collisions S (quarter x) ≤ (∑ i ∈ S, x i)/16 := by
    rw [collision_value,e]
    have g : 0 ≤ ∑ i ∈ S, quarter x i * quarter x i :=
      sum_nonneg (fun _ _ => mul_self_nonneg _)
    nlinarith [mul_le_of_le_one_left l u]
  rw [pay,e]
  linarith [mul_le_mul_of_nonneg_left c d,mul_le_of_le_one_right ht u]

theorem sum_binary (S U : Finset ι) :
    ∑ i ∈ S, binary U i = ((S ∩ U).card:ℝ) := by
  have e : S.filter (fun i => i ∈ U) = S ∩ U := by ext; simp
  simp only [binary,← sum_filter,e,sum_const,nsmul_eq_mul,mul_one]

theorem pay_binary (d : 0 ≤ D) (t : ℝ) (S U : Finset ι) :
    pay D t S (binary U) ≤ D*(8*(if (S∩U).card = 1 then 1 else 0) - (S∩U).card) -
      t*(S∩U).card := by
  have f (i : ι) : binary U i * binary U i = binary U i := by
    unfold binary
    split <;> simp
  rw [pay,collision_value]
  simp only [f,sum_binary]
  refine sub_le_sub ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ d
  generalize (S ∩ U).card = m
  by_cases h : m = 1
  · norm_num [h]
  rw [if_neg h]
  by_cases z : m = 0
  · norm_num [z]
  have k : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  nlinarith

end RowPay

section TotalPay

variable {ι : Type} [Fintype ι] {D M : ℝ} {t : ℕ → ℝ}
  {S : Finset ℕ} {x : Coord ι} {R : ℕ → Finset ι}

theorem payoff (d : 0 < D) (ht : ∀ v ∈ S, 0 ≤ t v)
    (c : ∑ v ∈ S, t v ≤ D*M) (hx : UnitW x)
    (u : ∀ v ∈ S, ∑ i ∈ R v, x i ≤ 1) (b : M ≤ ∑ v ∈ S, ∑ i ∈ R v, x i) :
    ∃ U : Finset ι, (∀ i ∈ U, 0 < x i) ∧
      D*M ≤ ∑ v ∈ S, pay D (t v) (R v) (binary U) := by
  have multi : Multi (fun y => ∑ v ∈ S, pay D (t v) (R v) y) :=
    Multi.sum (h:=fun v => pay D (t v) (R v)) (fun _ _ => multi_pay _ _ _)
  have can : UnitW (quarter x) :=
    fun i => ⟨div_nonneg (hx i).1 (by norm_num),by unfold quarter;linarith [(hx i).2]⟩
  obtain ⟨U,a,r⟩ := multi.round can
  refine ⟨U,fun i hi => by have := r i hi;unfold quarter at this;linarith,?_⟩
  refine le_trans ?_ a
  refine le_trans ?_ (sum_le_sum (fun v hv => pay_quarter d.le (ht v hv) hx (u v hv)))
  simp only [div_eq_mul_inv,← sum_mul,sum_sub_distrib,← mul_sum]
  linarith [mul_le_mul_of_nonneg_left b d.le]

theorem pay_calc {X Y Z : ℝ} (d : 0 < D) (m : 0 < M) (x : X ≤ 16*M) (y : 0 ≤ Y)
    (z : 0 ≤ Z) (a : D*M ≤ D*(8*X-Y)-Z) : M ≤ 8*X ∧ Y ≤ 128*M ∧ Z ≤ 128*D*M := by
  have u : M ≤ 8*X-Y := (mul_le_mul_iff_right₀ d).mp (by linarith)
  refine ⟨by linarith,by linarith,?_⟩
  linarith [mul_le_mul_of_nonneg_left x d.le,mul_pos d m,mul_nonneg d.le y]

theorem rounded_rows (d : 0 < D) (m : 0 < M) (l : (S.card:ℝ) ≤ 16*M)
    (ht : ∀ v ∈ S, 0 ≤ t v) (c : ∑ v ∈ S, t v ≤ D*M) (hx : UnitW x)
    (u : ∀ v ∈ S, ∑ i ∈ R v, x i ≤ 1) (b : M ≤ ∑ v ∈ S, ∑ i ∈ R v, x i) :
    ∃ U : Finset ι, (∀ i ∈ U, 0 < x i) ∧
      M ≤ 8*((S.filter fun v => (R v ∩ U).card = 1).card:ℝ) ∧
      (∑ v ∈ S, ((R v ∩ U).card:ℝ)) ≤ 128*M ∧
      (∑ v ∈ S, t v * (R v ∩ U).card) ≤ 128*D*M := by
  obtain ⟨U,xu,ok⟩ := payoff d ht c hx u b
  have a := ok.trans (sum_le_sum (fun v _ => pay_binary d.le (t v) (R v) U))
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,← mul_sum,← sum_filter,
    sum_const,nsmul_eq_mul,mul_one] at a
  exact ⟨U,xu,pay_calc d m ((Nat.cast_le.mpr (card_filter_le _ _)).trans l)
    (sum_nonneg fun _ _ => by positivity)
    (sum_nonneg fun v hv => mul_nonneg (ht _ hv) (by positivity)) a⟩

end TotalPay

section Reindex

variable {ι : Type} [Fintype ι] {E : ι → Finset ℕ} {U : Finset ι} {S : Finset ℕ}

def incident (E : ι → Finset ℕ) (v : ℕ) := univ.filter (fun i => v ∈ E i)
def load (E : ι → Finset ℕ) (x : Coord ι) (v : ℕ) := ∑ i ∈ incident E v, x i

def enumU (U : Finset ι) : Fin U.card ≃ ↥U :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm

end Reindex

section

variable {ι : Type} {E : ι → Finset ℕ} {U : Finset ι} {S : Finset ℕ}

theorem enumU_sum {α : Type} [AddCommMonoid α] (U : Finset ι) (f : ι → α) :
    (∑ j, f (enumU U j).val) = ∑ i ∈ U, f i := by
  rw [(enumU U).sum_comp (fun i => f i.val)]
  exact (sum_subtype U (p:=fun i => i ∈ U) (fun _ => Iff.rfl) f).symm

end

section Reindex

variable {ι : Type} [Fintype ι] {E : ι → Finset ℕ} {U : Finset ι} {S : Finset ℕ}

theorem row_enum (E : ι → Finset ℕ) (U : Finset ι) (v : ℕ) :
    (univ.filter (fun j => v ∈ E (enumU U j).val)).card = (incident E v ∩ U).card := by
  have eq : incident E v ∩ U = U.filter (fun i => v ∈ E i) := by
    ext
    simp [incident,and_comm]
  rw [eq,card_filter,card_filter]
  exact enumU_sum U (fun i => if v ∈ E i then 1 else 0)

theorem row_sum (h : ∀ i ∈ U, E i ⊆ S) (t : ℕ → ℝ) :
    (∑ j, ∑ v ∈ E (enumU U j).val, t v) = ∑ v ∈ S, t v*(incident E v ∩ U).card := by
  rw [enumU_sum U (fun i => ∑ v ∈ E i, t v)]
  calc
    _ = ∑ i ∈ U, ∑ v ∈ S, if v ∈ E i then t v else 0 := by
      refine sum_congr rfl ?_
      intro i hi
      rw [← sum_filter]
      have q : S.filter (fun v => v ∈ E i) = E i := by
        ext v
        exact mem_filter.trans (and_iff_right_of_imp (fun x => h i hi x))
      rw [q]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro v _
      have eq : incident E v ∩ U = U.filter (fun i => v ∈ E i) := by ext; simp [incident,and_comm]
      rw [eq,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

theorem row_total (h : ∀ i ∈ U, E i ⊆ S) :
    (∑ j, ((E (enumU U j).val).card:ℝ)) = ∑ v ∈ S, ((incident E v ∩ U).card:ℝ) := by
  simpa using row_sum h (fun _ => 1)

end Reindex

section Sample

variable {s b : ℕ} {M : ℝ} {S : Finset ℕ}
  {R : Finset ℕ → Prop} {bad : Finset (↥S → Fin b → Bool)}

abbrev Word (b : ℕ) := Fin b → Bool
def diffBits (a b' : Word b) : ℝ := (univ.filter fun l => a l ≠ b' l).card

def Covers (s b : ℕ) (M : ℝ) (S : Finset ℕ) (R : Finset ℕ → Prop)
    (bad : Finset (↥S → Word b)) :=
  ∀ (f : ℕ → Word b) (m : ℕ) (B : Fin m → Finset ℕ) (c : Fin m → Word b),
    (∀ a, R (B a)) →
    M ≤ 8 * ((S.filter fun v => (univ.filter fun a : Fin m => v ∈ B a).card = 1).card:ℝ) →
    (∑ a, ((B a).card:ℝ)) ≤ 128*M →
    (∑ a, ∑ v ∈ B a, diffBits (f v) (c a)) ≤ 524288*(s:ℝ)^3*M →
    (fun v : ↥S => f v.val) ∈ bad

/-- Deterministic rounding via a multiaffine bound on repeated incidences.
Every positive group contributes only at vertices in S. -/
theorem Covers.from_load (a : Covers s b M S R bad) (hs : 0 < s)
    (m : 0 < M) (l : (S.card:ℝ) ≤ 16*M) {t : ℕ → ℝ}
    (ht : ∀ v ∈ S, 0 ≤ t v) (c : ∑ v ∈ S, t v ≤ 4096*(s:ℝ)^3*M)
    {ι : Type} [Fintype ι] (E : ι → Finset ℕ) (w : ι → Word b)
    (f : ℕ → Word b) (x : Coord ι) (hx : UnitW x)
    (u : ∀ v ∈ S, load E x v ≤ 1) (r : M ≤ ∑ v ∈ S, load E x v)
    (g : ∀ i, 0 < x i → R (E i) ∧ E i ⊆ S ∧ ∀ v ∈ E i, diffBits (f v) (w i) ≤ t v) :
    (fun v : ↥S => f v.val) ∈ bad := by
  obtain ⟨U,hU,y,z,q⟩ := rounded_rows (R:=incident E) (by positivity) m l ht c hx u r
  have sub (i) (hi : i ∈ U) := (g i (hU i hi)).2.1
  refine a f U.card (fun j => E (enumU U j).val) (fun j => w (enumU U j).val)
    (fun j => (g _ (hU _ (enumU U j).property)).1) ?_ ?_ ?_
  · simp only [row_enum];exact y
  · rwa [row_total sub]
  · refine le_trans (sum_le_sum (fun j _ => sum_le_sum
      (fun v hv => (g _ (hU _ (enumU U j).property)).2.2 _ hv))) ?_
    rw [row_sum sub]
    exact q.trans_eq (by ring)

end Sample

section LiftLoad

variable {ι X : Type} [Fintype ι] [TopologicalSpace X] {E : ι → Finset ℕ}
  {i : ι} {x : Coord ι} {d : ℝ} {v : ℕ}

def bump (i : ι) (d : ℝ) (x : Coord ι) (j : ι) : ℝ := x j + if j = i then d else 0

theorem load_bump (E : ι → Finset ℕ) (i : ι) (d : ℝ) (x : Coord ι) (v : ℕ) :
    load E (bump i d x) v = load E x v + if v ∈ E i then d else 0 := by
  simp [load,bump,sum_add_distrib,incident]

theorem load_mono (E : ι → Finset ℕ) (i : ι) (g : 0 ≤ d) (x : Coord ι) (v : ℕ) :
    load E x v ≤ load E (bump i d x) v := by
  rw [load_bump];split <;> linarith

theorem load_ge (a : UnitW x) (h : v ∈ E i) : x i ≤ load E x v := by
  exact single_le_sum (f:=x) (fun j _ => (a j).1) (mem_filter.mpr ⟨mem_univ i,h⟩)

theorem load_nonneg (E : ι → Finset ℕ) (a : UnitW x) (v : ℕ) : 0 ≤ load E x v :=
  sum_nonneg (fun j _ => (a j).1)

theorem load_cont (E : ι → Finset ℕ) (v : ℕ) : Continuous (fun x => load E x v) :=
  continuous_finsetSum _ fun i _ => continuous_apply i

end LiftLoad

section

variable {ι X : Type} [TopologicalSpace X] {E : ι → Finset ℕ}
  {i : ι} {x : Coord ι} {d : ℝ} {v : ℕ}

theorem bump_cont (i : ι) {f : X → Coord ι} {g : X → ℝ} (c : Continuous f)
    (h : Continuous g) : Continuous (fun y => bump i (g y) (f y)) := by
  apply continuous_pi
  intro j
  unfold bump
  apply Continuous.add ((continuous_apply j).comp c)
  by_cases e : j = i
  · simp only [if_pos e];exact h
  simp only [if_neg e];exact continuous_const

end

section LiftLoad

variable {ι X : Type} [Fintype ι] [TopologicalSpace X] {E : ι → Finset ℕ}
  {i : ι} {x : Coord ι} {d : ℝ} {v : ℕ}

def peak (E : ι → Finset ℕ) (i : ι) (h : (E i).Nonempty) (x : Coord ι) :=
  (E i).sup' h (load E x)

theorem peak_cont (h : (E i).Nonempty) : Continuous (peak E i h) :=
  Continuous.finset_sup'_apply (f:=fun v x => load E x v) h (fun v _ => load_cont E v)

theorem peak_at (h : (E i).Nonempty) (x : Coord ι) :
    ∃ v ∈ E i, peak E i h x = load E x v := exists_mem_eq_sup' h _

theorem le_peak (h : (E i).Nonempty) (x : Coord ι) (hv : v ∈ E i) :
    load E x v ≤ peak E i h x := le_sup' _ hv

def stepUp (E : ι → Finset ℕ) (i : ι) (h : (E i).Nonempty) (x : Coord ι) (w : ℝ) :=
  max 0 (w - peak E i h x)

end LiftLoad

section Advance

variable {ι : Type} [Fintype ι] {E : ι → Finset ℕ} {i : ι}
  {x w : Coord ι} {S : Finset ι}

structure Grew (E : ι → Finset ℕ) (S : Finset ι) (w x : Coord ι) : Prop where
  unit : UnitW x
  cap : ∀ v, load E x v ≤ 1
  legal : ∀ j, 0 < x j → 0 < w j
  hit : ∀ j ∈ S, ∃ v ∈ E j, w j ≤ load E x v

theorem step_cap (a : Grew E S w x) (h : (E i).Nonempty) (hi : w i ≤ 1) (v : ℕ) :
    load E (bump i (stepUp E i h x (w i)) x) v ≤ 1 := by
  rw [load_bump]
  split
  next hv =>
    rw [stepUp,add_max]
    exact max_le (by simpa using a.cap v) (by linarith [le_peak h x hv])
  next => simpa using a.cap v

theorem Grew.insert (a : Grew E S w x) (h : (E i).Nonempty) (hi : w i ≤ 1) :
    Grew E (insert i S) w (bump i (stepUp E i h x (w i)) x) := by
  let d := stepUp E i h x (w i)
  have nd : 0 ≤ d := le_max_left _ _
  have cap := step_cap a h hi
  have eq : bump i d x i = x i + d := by simp [bump]
  have ext (j) (e : j ≠ i) : bump i d x j = x j := by simp [bump,e]
  have nonneg (j) : 0 ≤ bump i d x j := by
    by_cases e : j = i
    · rw [e,eq]; exact add_nonneg (a.unit i).1 nd
    · rw [ext _ e];exact (a.unit _).1
  refine ⟨fun j => ⟨nonneg j,?_⟩,cap,?_,?_⟩
  · by_cases e : j = i
    · subst j
      obtain ⟨v,hv⟩ := h
      exact le_trans (single_le_sum (f:=bump i d x) (fun j _ => nonneg j)
        (show i ∈ incident E v from mem_filter.mpr ⟨mem_univ _,hv⟩)) (cap v)
    · rw [ext _ e];exact (a.unit j).2
  · intro j hj
    by_cases e : j = i
    · subst j
      rw [eq] at hj
      rcases lt_or_ge 0 (x i) with old|z
      · exact a.legal i old
      have r : 0 < d := by linarith
      have ww := (lt_max_iff.mp r).resolve_left (lt_irrefl _)
      obtain ⟨v,hv⟩ := h
      linarith [le_peak ⟨v,hv⟩ x hv,load_nonneg E a.unit v]
    · rw [ext _ e] at hj;exact a.legal _ hj
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj'
    · obtain ⟨v,hv,p⟩ := peak_at h x
      refine ⟨v,hv,?_⟩
      rw [load_bump,if_pos hv,stepUp,p]
      linarith [le_max_right 0 (w j - load E x v)]
    · obtain ⟨v,hv,g⟩ := a.hit _ hj'
      exact ⟨v,hv,g.trans (load_mono E i nd x v)⟩

end Advance

section Greedy

variable {ι X : Type} [Fintype ι] [TopologicalSpace X]

theorem greedy (E : ι → Finset ℕ) (h : ∀ i, (E i).Nonempty)
    (w : X → Coord ι) (c : ∀ i, Continuous (fun x => w x i)) (b : ∀ x i, w x i ≤ 1)
    (S : Finset ι) :
    ∃ f : X → Coord ι, Continuous f ∧ ∀ x, Grew E S (w x) (f x) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0,continuous_const,fun _ => ⟨by intro;simp,
      by intro;simp [load],by intro;simp,by simp⟩⟩
  | @insert i S _ ih =>
    obtain ⟨f,cf,g⟩ := ih
    refine ⟨fun x => bump i (stepUp E i (h i) (f x) (w x i)) (f x),
      bump_cont _ cf ?_,fun x => (g x).insert _ (b x i)⟩
    exact continuous_const.max ((c i).sub ((peak_cont _).comp cf))

theorem sum_load {F S : Finset ℕ} {E : ι → Finset ℕ} {x : Coord ι}
    (a : UnitW x) (s : S ⊆ F) (sub : ∀ i, 0 < x i → E i ⊆ S) :
    ∑ v ∈ S, load E x v = ∑ v ∈ F, load E x v := by
  refine sum_subset s ?_
  intro v _ hv
  refine sum_eq_zero ?_
  intro i hi
  exact le_antisymm (le_of_not_gt fun p => hv (sub i p (mem_filter.mp hi).2)) (a i).1

theorem cont_load {E : ι → Finset ℕ} {f : X → Coord ι}
    (c : Continuous f) (F : Finset ℕ) :
    Continuous (fun x (i : ↥F) => load E (f x) i.val) :=
  continuous_pi fun i => (load_cont E i.val).comp c

end Greedy

section Budget

variable {F : Finset ℕ} {k i j : ℕ}

def budget (F : Finset ℕ) (i : ℕ) : ℝ := F.card / 4^i
def capN (M : ℝ) := ⌊4*M⌋₊
def block (F : Finset ℕ) (i : ℕ) := width (capN (budget F i))
def offset (F : Finset ℕ) (j : ℕ) := ∑ i ∈ range j, block F i
def leftN (F : Finset ℕ) (k j : ℕ) := offset F (k+1) - offset F j

theorem budget_pos (hf : F.Nonempty) (i : ℕ) : 0 < budget F i := by
  have : 0 < F.card := card_pos.mpr hf
  unfold budget;positivity

theorem budget_eq (F : Finset ℕ) (i : ℕ) : budget F i * 4^i = F.card :=
  div_mul_cancel₀ _ (by positivity)

theorem budget_succ (F : Finset ℕ) (i : ℕ) : 4*budget F (i+1) = budget F i := by
  rw [budget,budget,pow_succ]
  field_simp

structure RunTo (F : Finset ℕ) (k : ℕ) : Prop where
  start : F.Nonempty
  floor : ∀ j ≤ k, 1/8 ≤ budget F j
  stop : budget F k < 1/2

theorem choose_end (hf : F.Nonempty) : ∃ k, RunTo F k := by
  have ex : ∃ i, budget F i < 1/2 := by
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (2*(F.card:ℝ)) (show (1:ℝ) < 4 by norm_num)
    exact ⟨i,(div_lt_iff₀ (by positivity)).mpr (by linarith)⟩
  refine ⟨Nat.find ex,hf,?_,Nat.find_spec ex⟩
  intro j h
  cases j with
  | zero =>
    have u : (1:ℝ) ≤ F.card := by exact_mod_cast card_pos.mpr hf
    simp only [budget,pow_zero,div_one]
    linarith
  | succ j =>
    have u := le_of_not_gt (Nat.find_min ex (show j < Nat.find ex by omega))
    linarith [budget_succ F j]

theorem offset_succ (F : Finset ℕ) (j : ℕ) :
    offset F (j+1) = offset F j + block F j := sum_range_succ _ _

theorem offset_mono (F : Finset ℕ) : Monotone (offset F) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [offset_succ]
  exact Nat.le_add_right _ _

theorem left_succ (h : j ≤ k) :
    leftN F k j = block F j + leftN F k (j+1) := by
  have z : offset F (j+1) ≤ offset F (k+1) := offset_mono F (Nat.succ_le_succ h)
  unfold leftN
  rw [offset_succ F j] at z ⊢
  omega

theorem left_pos (F : Finset ℕ) (h : j ≤ k) : 0 < leftN F k j := by
  rw [left_succ h,block,width];omega

theorem RunTo.bound (a : RunTo F k) (u : j ≤ k+1) :
    (leftN F k j:ℝ) ≤ 24*budget F j := by
  induction u using Nat.decreasingInduction with
  | self => simpa [leftN] using (budget_pos a.start (k+1)).le
  | of_succ j hj ih =>
    have l : j ≤ k := by omega
    have f := Nat.floor_le (show 0 ≤ 4*budget F j from
      mul_nonneg (by norm_num) (budget_pos a.start j).le)
    rw [left_succ l,block,width,capN]
    push_cast
    linarith [budget_succ F j,a.floor j l]

theorem RunTo.fit (a : RunTo F k) (u : j ≤ k) :
    (width (leftN F k j + 1):ℝ)+1 ≤ 512*budget F j := by
  rw [width]
  push_cast
  linarith [a.bound (show j ≤ k+1 by omega),a.floor j u]

end Budget

section Normalize

variable {ι : Type} [Fintype ι] {M : ℝ} {x : Coord ι}

def clip (r : ℝ) := max 0 (min 1 r)

theorem clip_unit (r : ℝ) : 0 ≤ clip r ∧ clip r ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem clip_hi {r : ℝ} (h : 1 ≤ r) : clip r = 1 := by
  rw [clip,min_eq_left h,max_eq_right zero_le_one]

theorem clip_pos {r : ℝ} (h : 0 < clip r) : 0 < r :=
  lt_of_lt_of_le ((lt_max_iff.mp h).resolve_left (lt_irrefl _)) (min_le_right _ _)

theorem clip_cont : Continuous clip := continuous_const.max (continuous_const.min continuous_id)

def clampRead (M : ℝ) (z : Vec) (i : ι) := clip (unpack (capN M) z i)

def normalize (M : ℝ) (x : Coord ι) (i : ι) :=
  x i * (M/max M (∑ j, x j))

def decode (M : ℝ) (z : Vec) : Coord ι := normalize M (clampRead M z)

theorem normalize_unit (m : 0 < M) (a : UnitW x) : UnitW (normalize M x) := by
  have l := le_max_left M (∑ j, x j)
  have b := m.trans_le l
  exact fun i => ⟨mul_nonneg (a i).1 (div_nonneg m.le b.le),
    mul_le_one₀ (a i).2 (div_nonneg m.le b.le) ((div_le_one b).mpr l)⟩

theorem normalize_sum (m : 0 < M) (x : Coord ι) : ∑ i, normalize M x i ≤ M := by
  have l := le_max_left M (∑ j, x j)
  unfold normalize
  rw [← sum_mul,mul_div_assoc',div_le_iff₀ (m.trans_le l)]
  exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (le_max_right _ _) m.le)

theorem decode_unit (m : 0 < M) (z : Vec) : UnitW (decode (ι:=ι) M z) :=
  normalize_unit m (fun _ => clip_unit _)

theorem decode_cont (m : 0 < M) : Continuous (decode (ι:=ι) M) := by
  have c (i : ι) : Continuous (fun z => clampRead M z i) :=
    clip_cont.comp ((continuous_apply i).comp (unpack_ct _))
  have d : Continuous (fun z => ∑ i : ι, clampRead M z i) :=
    continuous_finsetSum _ (fun i _ => c i)
  exact continuous_pi fun i => (c i).mul (continuous_const.div (continuous_const.max d)
    (fun _ => (m.trans_le (le_max_left _ _)).ne'))

theorem decode_exact (m : 0 < M) (a : UnitW x) (b : ∑ i, x i ≤ M) (r : Sparse (capN M) x) :
    decode M (code (width (capN M)) x) = x := by
  have w : clampRead M (code (width (capN M)) x) = x := by
    funext i
    rw [clampRead,unpack_code r,clip,min_eq_right (a i).2,max_eq_right (a i).1]
  rw [decode,w]
  funext i
  rw [normalize,max_eq_left b,div_self m.ne',mul_one]

end Normalize

section Shave

variable {ι : Type} [Fintype ι] {x : Coord ι} {M : ℝ}

def shaved (x : Coord ι) (i : ι) := max 0 (x i - 1/4)

end Shave

section

variable {ι : Type} {x : Coord ι} {M : ℝ}

theorem shaved_cont : Continuous (shaved (ι:=ι)) :=
  continuous_pi fun i => continuous_const.max ((continuous_apply i).sub continuous_const)

theorem shaved_le (a : UnitW x) (i : ι) : shaved x i ≤ x i :=
  max_le (a i).1 (by linarith)

theorem shaved_unit (a : UnitW x) : UnitW (shaved x) :=
  fun i => ⟨le_max_left _ _ ,(shaved_le a i).trans (a i).2⟩

end

section Shave

variable {ι : Type} [Fintype ι] {x : Coord ι} {M : ℝ}

theorem shaved_sparse (a : UnitW x) (b : ∑ i, x i ≤ M) : Sparse (capN M) (shaved x) := by
  let S := univ.filter (fun i => 1/4 < x i)
  refine ⟨S,Nat.le_floor ?_,?_⟩
  · have l : ∑ _i ∈ S, (1/4:ℝ) ≤ ∑ i ∈ S, x i :=
      sum_le_sum (fun _ hi => (mem_filter.mp hi).2.le)
    have h := sum_le_sum_of_subset_of_nonneg (f:=x) (subset_univ S) (fun i _ _ => (a i).1)
    rw [sum_const,nsmul_eq_mul] at l
    linarith
  · intro i hi
    have e : x i ≤ 1/4 := le_of_not_gt fun z => hi (mem_filter.mpr ⟨mem_univ _,z⟩)
    exact max_eq_left (sub_nonpos.mpr e)

theorem read_shaved (m : 0 < M) (a : UnitW x) (b : ∑ i, x i ≤ M) :
    decode M (code (width (capN M)) (shaved x)) = shaved x :=
  decode_exact m (shaved_unit a)
    ((sum_le_sum (fun i _ => shaved_le a i)).trans b) (shaved_sparse a b)

theorem feedback (ι : Type) [Fintype ι] (m : 0 < M) :
    ∃ η : ℝ, 0 < η ∧ ∀ (z : Vec) (x : Coord ι), InBox (width (capN M)) z →
      UnitW x → ∑ i, x i ≤ M →
      Close (η+η) z (code (width (capN M)) (shaved x)) →
      ∀ i, 1 ≤ x i → 1/2 ≤ decode M z i := by
  obtain ⟨δ,d,r⟩ := uniform_vector (width (capN M)) (decode_cont (ι:=ι) m)
    (show (0:ℝ) < 1/8 by norm_num)
  refine ⟨δ/2,by positivity,?_⟩
  intro z x hz a b ne i hi
  have t := r _ _ hz (code_in _ (shaved_unit a)) (ne.mono (by linarith)) i
  rw [read_shaved m a b,shaved] at t
  linarith [abs_le.mp t,le_max_right 0 (x i-1/4)]

theorem joint_regular {f : Vec × Vec → Coord ι} (c : Continuous f) (n m : ℕ)
    {η : ℝ} (p : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b x y, InBox n a → InBox n b → InBox m x → InBox m y →
      Close δ a b → Close δ x y → Gap η (f (a,x)) (f (b,y)) := by
  obtain ⟨δ,d,g⟩ := uniform_vector (n+m)
    (c.comp ((continuous_front n).prodMk (continuous_rest n))) p
  refine ⟨δ,d,?_⟩
  intro a b x y ha hb hx hy u v
  simpa only [comp_apply,front_pack ha,front_pack hb,rest_pack] using
    g _ _ (ha.pack hx) (hb.pack hy) (Close.pack n u v)

end Shave

section Levels

variable {F : Finset ℕ} {k i j : ℕ} {x y : Vec}

def tailAt (F : Finset ℕ) (j : ℕ) := rest (offset F j)
def layer (F : Finset ℕ) (j : ℕ) := front (block F j) ∘ tailAt F j
def input (F : Finset ℕ) (j : ℕ) (x : Vec) (v : ℕ) :=
  if h : v ∈ F then decode (budget F j) (layer F j x) (⟨v,h⟩ : ↥F) else 0

theorem layer_cont (F : Finset ℕ) (j : ℕ) : Continuous (layer F j) :=
  (continuous_front _).comp (continuous_rest _)

theorem tail_next (F : Finset ℕ) (j : ℕ) :
    rest (block F j) ∘ tailAt F j = tailAt F (j+1) := by
  funext x i
  simp [tailAt,rest,offset_succ,Nat.add_assoc]

theorem input_val (F : Finset ℕ) (j : ℕ) (x : Vec) (v : ↥F) :
    input F j x v.val = decode (budget F j) (layer F j x) v := by
  simp [input,v.property]

theorem input_cont (hf : F.Nonempty) (j v : ℕ) : Continuous (fun x => input F j x v) := by
  by_cases g : v ∈ F
  · simp only [input,dif_pos g]
    exact (continuous_apply _).comp ((decode_cont (budget_pos hf j)).comp (layer_cont _ _))
  simp only [input,dif_neg g];exact continuous_const

theorem input_nonneg (hf : F.Nonempty) (j : ℕ) (x : Vec) (v : ℕ) : 0 ≤ input F j x v := by
  unfold input
  split
  · exact (decode_unit (budget_pos hf j) _ _).1
  · exact le_rfl

theorem input_sum (hf : F.Nonempty) (j : ℕ) (x : Vec) :
    ∑ v ∈ F, input F j x v ≤ budget F j := by
  rw [sum_subtype F (p:=fun v => v ∈ F) (fun _ => Iff.rfl)]
  simp only [input_val]
  exact normalize_sum (budget_pos hf j) _

def available (F : Finset ℕ) (j : ℕ) (x : Vec) :=
  F.filter fun v => ∀ i < j, 1/4 < input F i x v

theorem available_sub (F : Finset ℕ) (j : ℕ) (x : Vec) : available F j x ⊆ F :=
  filter_subset _ _

theorem available_bound (hf : F.Nonempty) (j : ℕ) (x : Vec) :
    ((available F j x).card:ℝ) ≤ 16*budget F j := by
  cases j with
  | zero =>
    have e : ((available F 0 x).card:ℝ) ≤ F.card :=
      Nat.cast_le.mpr (card_le_card (available_sub _ _ _))
    simp only [budget,pow_zero,div_one];linarith [Nat.cast_nonneg (α:=ℝ) F.card]
  | succ j =>
    have a : ∑ _v ∈ available F (j+1) x, (1/4:ℝ) ≤
        ∑ v ∈ available F (j+1) x, input F j x v :=
      sum_le_sum (fun v hv => ((mem_filter.mp hv).2 j (by omega)).le)
    have b : ∑ v ∈ available F (j+1) x, input F j x v ≤ budget F j :=
      (sum_le_sum_of_subset_of_nonneg (available_sub _ _ _)
        (fun v _ _ => input_nonneg hf j x v)).trans (input_sum hf j x)
    rw [sum_const,nsmul_eq_mul] at a
    linarith [budget_succ F j]

def profile (F : Finset ℕ) (k : ℕ) (x : Vec) (j : Fin (k+1)) := available F j.val x

theorem profile_bound (hf : F.Nonempty) (h : Fin (k+1)) (x : Vec) (j : Fin (k+1)) :
    ((profile F k x j).card:ℝ)*4^j.val ≤ 16*budget F h.val*4^h.val := by
  refine (mul_le_mul_of_nonneg_right (available_bound hf j.val x) (by positivity)).trans_eq ?_
  rw [mul_assoc,mul_assoc,budget_eq,budget_eq]

end Levels

section Access

variable {F : Finset ℕ} {k : ℕ} {x y : Vec} {δ : ℝ}

def Nearby (F : Finset ℕ) (k : ℕ) (x y : Vec) :=
  ∀ j ≤ k, ∀ v ∈ F, |input F j x v - input F j y v| ≤ 1/8

theorem nearby_exists (hf : F.Nonempty) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y, InBox (offset F (k+1)) x → InBox (offset F (k+1)) y →
      Close δ x y → Nearby F k x y := by
  let f (x : Vec) (u : Fin (k+1) × ↥F) := input F u.1.val x u.2.val
  have c : Continuous f := continuous_pi (fun _ => input_cont hf _ _)
  obtain ⟨δ,d,r⟩ := uniform_vector (offset F (k+1)) c (show (0:ℝ) < 1/8 by norm_num)
  exact ⟨δ,d,fun _ _ hx hy h j hj v hv =>
    r _ _ hx hy h (⟨j,by omega⟩,⟨v,hv⟩)⟩

def Eligible (F : Finset ℕ) (x : Vec) (j v : ℕ) :=
  ∀ i < j, 1/2 ≤ input F i x v

def OnDeck (F : Finset ℕ) (x : Vec) (j v : ℕ) :=
  ∀ i < j, 3/8 < input F i x v

theorem Nearby.subset (g : Nearby F k x y) {j : Fin (k+1)} {S : Finset ℕ}
    (h : S ⊆ F) (a : ∀ v ∈ S, OnDeck F y j.val v) : S ⊆ profile F k x j := by
  intro v hv
  refine mem_filter.mpr ⟨h hv,?_⟩
  intro i hi
  linarith [a v hv i hi,abs_le.mp (g i (by omega) v (h hv))]

theorem RunTo.level (a : RunTo F k) (x : Vec) (v : ℕ) :
    ∃ j : Fin (k+1), Eligible F x j.val v ∧ input F j.val x v < 1/2 := by
  have last : input F k x v < 1/2 := by
    by_cases hv : v ∈ F
    · exact lt_of_le_of_lt ((single_le_sum (f:=input F k x)
        (fun z _ => input_nonneg a.start _ _ z) hv).trans (input_sum a.start k x)) a.stop
    simp [input,hv]
  have ex : ∃ i, input F i x v < 1/2 := ⟨k,last⟩
  have b := Nat.find_min' ex last
  exact ⟨⟨Nat.find ex,by omega⟩,fun i hi => le_of_not_gt (Nat.find_min ex hi),Nat.find_spec ex⟩

end Access

section ReadLabels

variable {F S : Finset ℕ} {b s : ℕ} {x y : Vec} {v : ℕ}

abbrev Subsets (F : Finset ℕ) := ↥F.powerset
abbrev ReadBits (b : ℕ) (U : Subsets F) := ↥U.val × Fin b

def nBits (F : Finset ℕ) (b : ℕ) := Fintype.card (↥F × Fin b)
def markBit (F : Finset ℕ) (b : ℕ) := Fintype.equivFin (↥F × Fin b)

theorem nBits_pos (a : F.Nonempty) (p : 0 < b) : 0 < nBits F b := by
  rw [nBits,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
  exact Nat.mul_pos (card_pos.mpr a) p

def embedBit (b : ℕ) (U : Subsets F) (z : ReadBits b U) : Fin (nBits F b) :=
  markBit F b (⟨z.1.val,(mem_powerset.mp U.property) z.1.property⟩,z.2)

theorem embed_inj (b : ℕ) (U : Subsets F) : Injective (embedBit b U) := by
  intro x y e
  have t := (markBit F b).injective e
  exact Prod.ext (Subtype.ext (congrArg (fun z => z.1.val) t)) (congrArg (fun z : ↥F × Fin b => z.2) t)

def tone (F : Finset ℕ) (v : ℕ) (l : Fin b) (y : Vec) : ℝ :=
  if h : v ∈ F then y (markBit F b (⟨v,h⟩,l)).val else 0

theorem tone_cont (F : Finset ℕ) (v : ℕ) (l : Fin b) : Continuous (tone F v l) := by
  unfold tone
  by_cases h : v ∈ F
  · simp only [dif_pos h];exact continuous_apply _
  · simp only [dif_neg h];exact continuous_const

theorem tone_near {δ : ℝ} (d : 0 ≤ δ) (h : Close δ x y) (F : Finset ℕ) (v : ℕ)
    (l : Fin b) : |tone F v l x - tone F v l y| ≤ δ := by
  unfold tone
  split
  · exact h _
  · simpa using d

def tagColor (F : Finset ℕ) (b : ℕ) (y : Vec) (v : ℕ) (l : Fin b) :=
  decide (0 ≤ tone F v l y)

theorem tag_pos (F : Finset ℕ) (b : ℕ) (y : Vec) (v : ℕ) (l : Fin b) :
    0 ≤ signed (tagColor F b y v l) (tone F v l y) := by
  simp only [tagColor,signed,decide_eq_true_eq]
  split <;> linarith

def errorRow (F : Finset ℕ) (s : ℕ) (x : Vec) (f : ℕ → Word b) (v : ℕ) :=
  ∑ l, miss 8 s (tone F v l x) (f v l)

theorem error_pos (F : Finset ℕ) (s : ℕ) (x : Vec) (f : ℕ → Word b) (v : ℕ) :
    0 ≤ errorRow F s x f v := sum_nonneg (fun _ _ => (miss_bit _ _ _ _).1)

def restore (S : Finset ℕ) (w : ↥S × Fin b → Bool) (v : ℕ) : Word b :=
  if h : v ∈ S then fun l => w (⟨v,h⟩,l) else fun _ => false

theorem restore_at (S : Finset ℕ) (w : ↥S × Fin b → Bool) :
    (fun v : ↥S => restore S w v.val) = Equiv.curry _ _ _ w := by
  ext v l
  simp [restore,v.property]

theorem total_error (U : Subsets F) (s : ℕ) (x : Vec) (w : ReadBits b U → Bool) :
    ∑ v ∈ U.val, errorRow F s x (restore U.val w) v = faults s (embedBit b U) w x := by
  rw [sum_subtype U.val (p:=fun v => v ∈ U.val) (fun _ => Iff.rfl),faults,Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro v _
  have hv : v.val ∈ F := (mem_powerset.mp U.property) v.property
  simp [errorRow,restore,tone,hv,v.property,embedBit]

end ReadLabels

section BitCheck

variable {F : Finset ℕ} {b s : ℕ} {x y : Vec} {v : ℕ} {δ : ℝ}

def Compatible (F : Finset ℕ) (s : ℕ) (y : Vec) (v : ℕ) (c : Word b) :=
  ∀ l, 0 < 1 + 16*s*signed (c l) (tone F v l y)

theorem cost_bit {a r : Bool} {p q : ℝ} (e : 16*s*δ ≤ 1) (h : |p-q| ≤ δ)
    (pos : 0 < 1 + 16*s*signed r q) (g : a ≠ r) : miss 8 s p a = 1 := by
  refine if_neg ?_
  intro f
  have d : 0 ≤ 16*(s:ℝ) := by positivity
  have lo := mul_le_mul_of_nonneg_left (abs_le.mp h).1 d
  have hi := mul_le_mul_of_nonneg_left (abs_le.mp h).2 d
  cases a <;> cases r <;> simp only [signed,Bool.false_eq_true,if_false,if_true,
    ne_eq,not_true_eq_false,not_false_eq_true] at g f pos <;> first | contradiction | linarith

theorem Compatible.bound {c : Word b} (g : Compatible F s y v c)
    (d : 0 ≤ δ) (e : 16*s*δ ≤ 1) (h : Close δ x y) (f : ℕ → Word b) :
    diffBits (f v) c ≤ errorRow F s x f v := by
  rw [diffBits,card_filter,Nat.cast_sum]
  refine sum_le_sum ?_
  intro l _
  split
  next ne =>
    rw [cost_bit e (tone_near d h _ _ _) (g l) ne,Nat.cast_one]
  next => rw [Nat.cast_zero];exact (miss_bit _ _ _ _).1

end BitCheck

section Smooth

variable {X ι : Type} [TopologicalSpace X] {P Q A B : X → Prop}

/-- Two thresholds with a continuous test between them. -/
def Smooth (P Q : X → Prop) :=
  ∃ w : X → ℝ, Continuous w ∧ ∀ x, w x ≤ 1 ∧ (P x → w x = 1) ∧ (0 < w x → Q x)

theorem Smooth.and (h : Smooth P Q) (g : Smooth A B) :
    Smooth (fun x => P x ∧ A x) (fun x => Q x ∧ B x) := by
  obtain ⟨f,cf,a⟩ := h
  obtain ⟨l,cl,b⟩ := g
  refine ⟨_,cf.min cl,fun x => ⟨(min_le_left _ _).trans (a x).1,?_,?_⟩⟩
  · rintro ⟨u,v⟩
    rw [(a x).2.1 u,(b x).2.1 v,min_self]
  · intro hx
    exact ⟨(a x).2.2 (lt_min_iff.mp hx).1,(b x).2.2 (lt_min_iff.mp hx).2⟩

theorem Smooth.change (h : Smooth P Q) (a : ∀ x, A x → P x) (b : ∀ x, Q x → B x) :
    Smooth A B := by
  obtain ⟨f,c,u⟩ := h
  exact ⟨f,c,fun x => ⟨(u x).1,(u x).2.1 ∘ a x,b x ∘ (u x).2.2⟩⟩

theorem Smooth.forall_mem {p q : X → ι → Prop} (S : Finset ι)
    (h : ∀ i ∈ S, Smooth (fun x => p x i) (fun x => q x i)) :
    Smooth (fun x => ∀ i ∈ S, p x i) (fun x => ∀ i ∈ S, q x i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,continuous_const,by simp⟩
  | @insert i S _ ih =>
    have a := h i (mem_insert_self _ _)
    have b := ih (fun j hj => h j (mem_insert_of_mem hj))
    simpa only [forall_mem_insert] using a.and b

theorem Smooth.all [Fintype ι] {p q : X → ι → Prop}
    (h : ∀ i, Smooth (fun x => p x i) (fun x => q x i)) :
    Smooth (fun x => ∀ i, p x i) (fun x => ∀ i, q x i) := by
  simpa only [mem_univ,forall_true_left] using
    Smooth.forall_mem (p:=p) (q:=q) univ (fun i _ => h i)

theorem Smooth.value {g : X → ℝ} (c : Continuous g)
    (f : ∀ x, P x → 1 ≤ g x) (h : ∀ x, 0 < g x → Q x) : Smooth P Q :=
  ⟨_,clip_cont.comp c,fun x => ⟨(clip_unit _).2,
    fun hx => clip_hi (f x hx),fun hx => h x (clip_pos hx)⟩⟩

end Smooth

section Soften

variable {F : Finset ℕ} {b k : ℕ}

abbrev Table (k : ℕ) := Fin (k+1) → Finset ℕ
abbrev Rule (k : ℕ) := Fin (k+1) → Table k → Finset ℕ → Prop

def Ready (F : Finset ℕ) (S : Table k) (x : Vec) :=
  ∀ j, ∀ v ∈ S j, Eligible F x j.val v

def Potential (F : Finset ℕ) (S : Table k) (x : Vec) :=
  ∀ j, ∀ v ∈ S j, OnDeck F x j.val v

def Same (F E : Finset ℕ) (c : Word b) (y : Vec) :=
  ∀ v ∈ E, tagColor F b y v = c

def Fits (F : Finset ℕ) (s : ℕ) (E : Finset ℕ) (c : Word b) (y : Vec) :=
  ∀ v ∈ E, Compatible F s y v c

theorem smooth_avail (hf : F.Nonempty) (j v : ℕ) :
    Smooth (fun x : Vec × Vec => Eligible F x.1 j v) (fun x => OnDeck F x.1 j v) := by
  simp only [Eligible,OnDeck,← mem_range]
  refine Smooth.forall_mem _ ?_
  intro i _
  refine Smooth.value (g:=fun z => 8*input F i z.1 v - 3)
    ((continuous_const.mul ((input_cont hf i v).comp continuous_fst)).sub continuous_const)
    (fun x a => ?_) (fun x a => ?_) <;> linarith

theorem smooth_table (hf : F.Nonempty) (S : Table k) :
    Smooth (fun x : Vec × Vec => Ready F S x.1) (fun x => Potential F S x.1) := by
  unfold Ready Potential
  refine Smooth.all fun j => Smooth.forall_mem (S j) ?_
  exact fun v _ => smooth_avail hf _ v

theorem smooth_tone (F : Finset ℕ) (s v : ℕ) (c : Word b) :
    Smooth (fun x : Vec × Vec => tagColor F b x.2 v = c)
      (fun x => Compatible F s x.2 v c) := by
  have h (l : Fin b) : Smooth (fun x : Vec × Vec => tagColor F b x.2 v l = c l)
      (fun x => 0 < 1 + 16*s*signed (c l) (tone F v l x.2)) := by
    have z : Continuous (fun x : Vec × Vec => signed (c l) (tone F v l x.2)) := by
      cases c l
      · simp only [signed,Bool.false_eq_true,if_false];exact ((tone_cont _ _ _).comp continuous_snd).neg
      · simp only [signed,if_true];exact (tone_cont _ _ _).comp continuous_snd
    refine Smooth.value (g:=fun x => 1 + 16*s*signed (c l) (tone F v l x.2))
      (continuous_const.add (continuous_const.mul z)) ?_ (fun _ a => a)
    intro x e
    rw [← e]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (tag_pos _ _ _ _ _))
  exact (Smooth.all (p:=fun (x : Vec × Vec) l => tagColor F b x.2 v l = c l)
    (q:=fun (x : Vec × Vec) l => 0 < 1 + 16*s*signed (c l) (tone F v l x.2)) h).change
      (fun _ a => congrFun a) (fun _ a => a)

theorem smooth_color (F : Finset ℕ) (s : ℕ) (E : Finset ℕ) (c : Word b) :
    Smooth (fun x : Vec × Vec => Same F E c x.2) (fun x => Fits F s E c x.2) := by
  unfold Same Fits
  exact Smooth.forall_mem E fun v _ => smooth_tone _ _ v _

end Soften

section Ticket

variable {F : Finset ℕ} {b k s : ℕ} {R : Rule k} {h : Fin (k+1)}

def Legal (R : Rule k) := ∀ h S E, R h S E → E.Nonempty ∧ E ⊆ S h
def Expands (R : Rule k) :=
  ∀ h S T E, (∀ i, S i ⊆ T i) → R h S E → R h T E
def Rare (s b : ℕ) (F : Finset ℕ) (R : Rule k) :=
  ∀ (h : Fin (k+1)) (S : Table k) M, (0:ℝ) < M → (∀ j, S j ⊆ F) →
    (∀ j : Fin (k+1), ((S j).card:ℝ)*4^j.val ≤ 16*M*4^h.val) →
      ∃ bad : Finset (↥(S h) → Word b), 4*bad.card ≤ Fintype.card (↥(S h) → Word b) ∧
        Covers s b M (S h) (R h S) bad

abbrev Ticket (F : Finset ℕ) (b : ℕ) (R : Rule k) (h : Fin (k+1)) :=
  {t : (Fin (k+1) → Subsets F) × Subsets F × Word b //
    R h (fun j => (t.1 j).val) t.2.1.val}

def primary (t : Ticket F b R h) := t.val.2.1.val
def colorOf (t : Ticket F b R h) := t.val.2.2
def proposal (t : Ticket F b R h) (j : Fin (k+1)) := (t.val.1 j).val

theorem proposed (t : Ticket F b R h) :
    R h (proposal t) (primary t) ∧ (∀ j, proposal t j ⊆ F) :=
  ⟨t.property,fun j => mem_powerset.mp (t.val.1 j).property⟩

theorem has_ticket {S : Table k} {E : Finset ℕ} (a : Legal R) (l : ∀ j, S j ⊆ F)
    (r : R h S E) (c : Word b) :
    ∃ t : Ticket F b R h, proposal t = S ∧ primary t = E ∧ colorOf t = c := by
  have e : E ⊆ F := (a _ _ _ r).2.trans (l h)
  exact ⟨⟨(fun i => ⟨S i,mem_powerset.mpr (l i)⟩,⟨E,mem_powerset.mpr e⟩,c),r⟩,rfl,rfl,rfl⟩

abbrev Shares (F : Finset ℕ) (b : ℕ) (R : Rule k) (h : Fin (k+1)) :=
  Vec × Vec → Coord (Ticket F b R h)

structure Allocation (s : ℕ) (f : Shares F b R h) : Prop where
  cont : Continuous f
  unit : ∀ z, UnitW (f z)
  cap : ∀ z v, load primary (f z) v ≤ 1
  use : ∀ z (t : Ticket F b R h), 0 < f z t →
    Potential F (proposal t) z.1 ∧ Fits F s (primary t) (colorOf t) z.2
  hit : ∀ z (t : Ticket F b R h), Ready F (proposal t) z.1 → Same F (primary t) (colorOf t) z.2 →
    ∃ v ∈ primary t, 1 ≤ load primary (f z) v

end Ticket

section Allocate

variable {F : Finset ℕ} {b k s : ℕ} {R : Rule k} {h : Fin (k+1)}
  {f : Shares F b R h} {x y : Vec} {t : Ticket F b R h}

theorem allocate (hf : F.Nonempty) (s b : ℕ) (a : Legal R) (h : Fin (k+1)) :
    ∃ f : Shares F b R h, Allocation s f := by
  have w (i : Ticket F b R h) :=
    (smooth_table hf (proposal i)).and (smooth_color F s (primary i) (colorOf i))
  choose g data using w
  obtain ⟨f,c,e⟩ := greedy primary (fun i : Ticket F b R h => (a _ _ _ i.property).1)
    (fun z i => g i z) (fun i => (data i).1) (fun z i => ((data i).2 z).1) univ
  refine ⟨f,c,fun z => (e z).unit,fun z => (e z).cap,?_,?_⟩
  · exact fun z i hi => ((data i).2 z).2.2 ((e z).legal i hi)
  · intro z i u r
    obtain ⟨v,hv,q⟩ := (e z).hit i (mem_univ _)
    exact ⟨v,hv,le_trans (le_of_eq (((data i).2 z).2.1 ⟨u,r⟩).symm) q⟩

def totalLoad (f : Shares F b R h) (x y : Vec) := ∑ v ∈ F, load primary (f (x,y)) v

def Light (f : Shares F b R h) (x y : Vec) :=
  totalLoad f x y < budget F h.val

def values (f : Shares F b R h) (z : Vec × Vec) (v : ↥F) := load primary (f z) v.val

theorem Allocation.vector (q : Allocation s f) (z : Vec × Vec) : UnitW (values f z) :=
  fun _ => ⟨load_nonneg _ (q.unit _) _,q.cap _ _⟩

theorem values_sum (f : Shares F b R h) (x y : Vec) :
    ∑ i, values f (x,y) i = totalLoad f x y :=
  (sum_subtype F (p:=fun v => v ∈ F) (fun _ => Iff.rfl)
    (fun v => load primary (f (x,y)) v)).symm

theorem Allocation.active (q : Allocation s f) (a : Legal R) (g : Expands R)
    {z : Vec} (n : Nearby F k z x) (u : 0 < f (x,y) t) :
    R h (profile F k z) (primary t) ∧ primary t ⊆ profile F k z h ∧
      Fits F s (primary t) (colorOf t) y := by
  obtain ⟨p,r⟩ := q.use _ _ u
  have l : ∀ j, proposal t j ⊆ profile F k z j :=
    fun j => n.subset ((proposed t).2 j) (p j)
  have w := g _ _ _ _ l (proposed t).1
  exact ⟨w,(a _ _ _ w).2,r⟩

end Allocate

section Heavy

variable {F : Finset ℕ} {b k s : ℕ} {R : Rule k} {h : Fin (k+1)}
  {f : Shares F b R h} {x y z p : Vec} {δ : ℝ}

theorem Allocation.heavy (q : Allocation s f) (hf : F.Nonempty)
    (a : Legal R) (g : Expands R) (hs : 0 < s)
    {bad : Finset (↥(profile F k z h) → Word b)}
    (c : Covers s b (budget F h.val) (profile F k z h) (R h (profile F k z)) bad)
    (n : Nearby F k z x) (d : 0 ≤ δ) (e : 16*s*δ ≤ 1) (near : Close δ p y)
    (r : ¬ Light f x y) (w : ℕ → Word b)
    (err : ∑ v ∈ profile F k z h, errorRow F s p w v ≤ 4096*(s:ℝ)^3*budget F h.val) :
    (fun v : ↥(profile F k z h) => w v.val) ∈ bad := by
  have eq : ∑ v ∈ profile F k z h, load primary (f (x,y)) v = totalLoad f x y :=
    sum_load (q.unit _) (available_sub _ _ _)
      (fun _ hi => (q.active a g n hi).2.1)
  refine c.from_load hs (budget_pos hf _) (available_bound hf _ _)
    (fun _ _ => error_pos _ _ _ _ _) err primary colorOf w (f (x,y)) (q.unit _)
    (fun _ _ => q.cap _ _) ((le_of_not_gt r).trans eq.ge) ?_
  intro i hi
  obtain ⟨ok,l,u⟩ := q.active a g n hi
  exact ⟨ok,l,fun v hv => (u _ hv).bound d e near w⟩

def Forbid (s b : ℕ) (F : Finset ℕ) (M δ : ℝ) (P : Vec → Vec → Prop)
    (A : Chain Vec) (z : Vec) : Prop :=
  ∃ U : Subsets F, (Fintype.card (ReadBits b U):ℝ) ≤ 16*(s:ℝ)^4*M ∧
    ∃ B : Finset (ReadBits b U → Bool), 4*B.card ≤ Fintype.card (ReadBits b U → Bool) ∧
    ∀ u, Neighbor A z u → ∀ x y, InBox (nBits F b) y → Close δ x y → ¬ P u y →
      ∀ w, faults s (embedBit b U) w x ≤ 4096*(s:ℝ)^3*M → w ∈ B

theorem query_size (hf : F.Nonempty) (s : ℕ) (h : Fin (k+1)) (z : Vec)
    {U : Subsets F} (e : U.val = profile F k z h) :
    (Fintype.card (ReadBits (s^4) U):ℝ) ≤ 16*(s:ℝ)^4*budget F h.val := by
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,e]
  push_cast
  have a := mul_le_mul_of_nonneg_right (available_bound hf h.val z) (pow_nonneg
    (Nat.cast_nonneg (α:=ℝ) s) 4)
  unfold profile
  linarith

end Heavy

section Forbid

variable {F : Finset ℕ} {k s : ℕ} {R : Rule k} {h : Fin (k+1)}
  {f : Shares F (s^4) R h} {x y z p : Vec} {δ : ℝ} {A : Chain Vec}

theorem Allocation.forbid (q : Allocation s f) (hf : F.Nonempty)
    (a : Legal R) (g : Expands R) (hs : 0 < s) (r : Rare s (s^4) F R)
    (d : 0 ≤ δ) (e : 16*s*δ ≤ 1) (adj : ∀ x, Neighbor A z x → Nearby F k z x) :
    Forbid s (s^4) F (budget F h.val) δ (Light f) A z := by
  let S := profile F k z h
  let U : Subsets F := ⟨S,mem_powerset.mpr (available_sub _ _ _)⟩
  obtain ⟨bad,count,c⟩ := r h (profile F k z) _ (budget_pos hf _)
    (fun _ => available_sub _ _ _) (profile_bound hf h z)
  let e' := Equiv.curry (↥S) (Fin (s^4)) Bool
  refine ⟨U,query_size hf s h z rfl,bad.map e'.symm.toEmbedding,?_,?_⟩
  · rw [card_map]
    exact count.trans_eq (Fintype.card_congr e'.symm)
  · intro u hu x y _ near fail w err
    have eq := total_error U s x w
    have l := q.heavy hf a g hs c (adj _ hu) d e near fail (restore S w) (eq.le.trans err)
    rw [restore_at] at l
    exact mem_map.mpr ⟨e' w,l,e'.symm_apply_apply w⟩

theorem Allocation.choose (q : Allocation s f) (run : RunTo F k)
    (a : Legal R) (g : Expands R) (hs : 8 ≤ s) (r : Rare s (s^4) F R)
    (d : 0 < δ) (e : 16*s*δ ≤ 1)
    (cycle : BoxCycle (leftN F k h.val) (tailAt F h.val) A)
    (adj : ∀ z x, Neighbor A z x → Nearby F k z x) :
    Can A (leftN F k h.val) (tailAt F h.val) (nBits F (s^4)) δ (Light f) := by
  have le : h.val ≤ k := by omega
  exact cycle.select (left_pos _ le) (nBits_pos run.start (pow_pos (show 0 < s by omega) _))
    d hs (budget_pos run.start _) (run.fit le) (ReadBits (F:=F) (s^4)) (embedBit _)
    (embed_inj _) (fun z _ => q.forbid run.start a g (by omega) r d.le e (adj z))

end Forbid

section Pass

variable {F : Finset ℕ} {k s b : ℕ} {R : Rule k} {h : Fin (k+1)}
  {f : Shares F b R h} {x y : Vec} {η : ℝ}

def Pass (F : Finset ℕ) (b : ℕ) (R : Rule k) (h : Fin (k+1)) (x : Vec) :=
  ∃ y : Vec, ∀ S E, (∀ i, S i ⊆ F) → R h S E → Ready F S x →
    ∀ c : Word b, Same F E c y → ∃ v ∈ E, 1/2 ≤ input F h.val x v

def Aim (f : Shares F b R h) (z : Vec × Vec) :=
  code (block F h.val) (shaved (values f z))

theorem Allocation.aim (q : Allocation s f) (z : Vec × Vec) :
    Inner (Aim f z) ∧ InBox (block F h.val) (Aim f z) :=
  ⟨code_inner _ (shaved_unit (q.vector z)),code_in _ (shaved_unit (q.vector z))⟩

theorem Allocation.stable (q : Allocation s f) (k' : ℕ) (p : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b' x y, InBox k' a → InBox k' b' →
      InBox (nBits F b) x → InBox (nBits F b) y →
      Close δ a b' → Close δ x y → Close η (Aim f (a,x)) (Aim f (b',y)) := by
  have c : Continuous (values f) := cont_load q.cont F
  obtain ⟨δ,d,r⟩ := joint_regular (shaved_cont.comp c) k' (nBits F b) p
  exact ⟨δ,d,fun _ _ _ _ a g u w h l => code_gap _ p.le (r _ _ _ _ a g u w h l)⟩

theorem Allocation.pass (q : Allocation s f) (hf : F.Nonempty) (a : Legal R) :
    ∃ η : ℝ, 0 < η ∧ ∀ x y, InBox (block F h.val) (layer F h.val x) →
      Light f x y → Close (η+η) (layer F h.val x) (Aim f (x,y)) → Pass F b R h x := by
  obtain ⟨η,p,g⟩ := feedback (↥F) (budget_pos hf h.val)
  refine ⟨η,p,?_⟩
  intro x y box light near
  have cap : ∑ i, values f (x,y) i ≤ budget F h.val :=
    (values_sum f x y).le.trans (le_of_lt light)
  have l := g (layer F h.val x) _ box (q.vector (x,y)) cap near
  refine ⟨y,?_⟩
  intro S E s r ok c same
  obtain ⟨t,rfl,rfl,rfl⟩ := has_ticket a s r c
  obtain ⟨v,hv,big⟩ := q.hit (x,y) t ok same
  have mem : v ∈ F := s h ((a _ _ _ r).2 hv)
  refine ⟨v,hv,?_⟩
  rw [input,dif_pos mem]
  exact l ⟨v,mem⟩ big

end Pass

section Along

variable {F : Finset ℕ} {k s b j : ℕ} {R : Rule k} {h : Fin (k+1)}
  {f : Shares F b R h} {δ ε η : ℝ} {A : Chain Vec}

structure Along (F : Finset ℕ) (b : ℕ) (R : Rule k) (j : ℕ) (ε : ℝ) (s : List Vec) : Prop where
  inside : Inside (offset F (k+1)) id s
  fine : Fine id ε s
  passed : ∀ x ∈ s, ∀ i : Fin (k+1), i.val < j → Pass F b R i x

def Stage (F : Finset ℕ) (b : ℕ) (R : Rule k) (j : ℕ) :=
  ∀ ε : ℝ, 0 < ε → Admits (leftN F k j) (tailAt F j) (Along F b R j ε)

theorem stage_init (F : Finset ℕ) (b : ℕ) (R : Rule k) : Stage F b R 0 := by
  intro ε e
  obtain ⟨j,hj⟩ := mesh_exists e
  have u : offset F 0 = 0 := by simp [offset]
  have t : tailAt F 0 = id := by ext; simp [tailAt,rest,u]
  rw [t,leftN,u,Nat.sub_zero]
  exact ⟨_,full_cycle _ hj,fun s hs =>
    ⟨(full_mesh _ hj s hs).1,(full_mesh _ hj s hs).2,fun _ _ _ e => (Nat.not_lt_zero _ e).elim⟩⟩

theorem next_split {B : Chain (Vec × Vec)}
    (g : BoxCycle (leftN F k h.val) (tailAt F h.val ∘ Prod.fst) B) :
    JointBox (block F h.val) (leftN F k (h.val+1))
      (layer F h.val ∘ Prod.fst) (tailAt F (h.val+1) ∘ Prod.fst) B := by
  rw [left_succ (show h.val ≤ k by omega)] at g
  rw [← tail_next]
  exact g.split

theorem along_lift {t : List (Vec × Vec)}
    (a : On A (Along F b R h.val δ))
    (l : Allowed A (nBits F b) δ (Light f) t) :
    Along F b R h.val δ (t.map Prod.fst) := by
  obtain ⟨s,hs,r⟩ := l.2.2.2
  have sub : t.map Prod.fst ⊆ s := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact r _ hv
  have w := a s hs
  exact ⟨w.inside.sub sub,w.fine.sub sub,fun x hx => w.passed x (sub hx)⟩

theorem Along.next {t u : List Vec} (a : Along F b R h.val δ t)
    (e : δ ≤ ε) (r : ∀ x ∈ t, Pass F b R h x) (sub : u ⊆ t) :
    Along F b R (h.val+1) ε u := by
  refine ⟨a.inside.sub sub,(a.fine.sub sub).mono e,?_⟩
  intro x hx i hi
  by_cases b : i.val = h.val
  · rw [Fin.ext b];exact r x (sub hx)
  exact a.passed _ (sub hx) _ (by omega)

end Along

section TakeStep

variable {F : Finset ℕ} {k s b : ℕ} {R : Rule k} {h : Fin (k+1)}
  {f : Shares F b R h} {δ ε η : ℝ} {A : Chain Vec}

theorem Allocation.slice (q : Allocation s f) (d : δ ≤ ε) (r : δ ≤ η) (p : 0 < η)
    (a : On A (Along F b R h.val δ))
    (can : Can A (leftN F k h.val) (tailAt F h.val) (nBits F b) δ (Light f))
    (cont : ∀ u v x y, InBox (offset F (k+1)) u → InBox (offset F (k+1)) v →
      InBox (nBits F b) x → InBox (nBits F b) y →
      Close δ u v → Close δ x y → Close η (Aim f (u,x)) (Aim f (v,y)))
    (ok : ∀ x y, InBox (block F h.val) (layer F h.val x) →
      Light f x y → Close (η+η) (layer F h.val x) (Aim f (x,y)) → Pass F b R h x) :
    Admits (leftN F k (h.val+1)) (tailAt F (h.val+1)) (Along F b R (h.val+1) ε) := by
  obtain ⟨B,g,l⟩ := can
  have w := next_split (h:=h) g
  have c (t) (ht : B t ≠ 0) := along_lift a (l t ht)
  have old (t) (ht : B t ≠ 0) : Fine Prod.fst δ t :=
    (fine_map (q:=id) _).mpr (c t ht).fine
  have ins (t) (ht : B t ≠ 0) : Inside (offset F (k+1)) Prod.fst t :=
    (inside_map (q:=id) _).mpr (c t ht).inside
  have fp : On B (Fine (layer F h.val ∘ Prod.fst) η) := by
    intro t ht x hx y hy
    exact (((old t ht x hx y hy).rest _).front _).mono r
  have ft : On B (Fine (Aim f) η) := by
    intro t ht x hx y hy
    have b := l t ht
    exact cont _ _ _ _ (ins _ ht _ hx) (ins _ ht _ hy)
      (b.1 _ hx) (b.1 _ hy) (old _ ht _ hx _ hy) (b.2.1 _ hx _ hy)
  have sub (u t : List (Vec × Vec)) (h' : u.Sublist t) :
      u.map Prod.fst ⊆ t.map Prod.fst := (h'.map _).subset
  have step (t) (ht : B t ≠ 0)
      (near : ∀ x ∈ t, Close (η+η) (layer F h.val x.1) (Aim f x)) :
      ∀ u : List (Vec × Vec), u.Sublist t →
        Along F b R (h.val+1) ε (u.map Prod.fst) := by
    intro u hu
    refine (c _ ht).next d ?_ (sub _ _ hu)
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact ok _ _ (w.l t ht z hz) ((l t ht).2.2.1 z hz) (near z hz)
  obtain ⟨D,cycle,g'⟩ := w.target (f:=Aim f)
    (fun _ _ x _ => (q.aim x).1) (fun _ _ x _ => (q.aim x).2)
    fp ft (by positivity) (fun u => Along F b R (h.val+1) ε (u.map Prod.fst)) step
  exact ⟨_,cycle.map Prod.fst rfl,push_on _ g'⟩

end TakeStep

section AllStages

variable {F : Finset ℕ} {k s b : ℕ} {R : Rule k} {h : Fin (k+1)}

theorem stage_succ (run : RunTo F k) (hs : 8 ≤ s) (a : Legal R) (g : Expands R)
    (r : Rare s (s^4) F R) (h : Fin (k+1)) (prev : Stage F (s^4) R h.val) :
    Stage F (s^4) R (h.val+1) := by
  intro ε he
  obtain ⟨f,q⟩ := allocate run.start s (s^4) a h
  obtain ⟨η,p,ok⟩ := q.pass run.start a
  obtain ⟨ρ,pr,cont⟩ := q.stable (offset F (k+1)) p
  obtain ⟨τ,pt,ne⟩ := nearby_exists run.start k
  have pos : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  let δ := min (min ε η) (min (min ρ τ) (1/(16*s)))
  have dp : 0 < δ := by unfold δ;positivity
  have l : δ ≤ min ε η := min_le_left _ _
  have u : δ ≤ min (min ρ τ) (1/(16*s)) := min_le_right _ _
  have d : 16*s*δ ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (u.trans (min_le_right _ _))
  obtain ⟨A,cycle,w⟩ := prev δ dp
  have adj (z x) (n : Neighbor A z x) : Nearby F k z x := by
    obtain ⟨t,ht,hz,hx⟩ := n
    have v := w t ht
    exact ne z x (v.inside z hz) (v.inside x hx)
      ((v.fine z hz x hx).mono (u.trans ((min_le_left _ _).trans (min_le_right _ _))))
  have can := q.choose run a g hs r dp d cycle adj
  have dr : δ ≤ ρ := u.trans ((min_le_left _ _).trans (min_le_left _ _))
  exact q.slice (l.trans (min_le_left _ _)) (l.trans (min_le_right _ _)) p w can
    (fun _ _ _ _ i j v z t t' => cont _ _ _ _ i j v z (t.mono dr) (t'.mono dr)) ok

theorem all_pass (run : RunTo F k) (hs : 8 ≤ s) (a : Legal R) (g : Expands R)
    (r : Rare s (s^4) F R) : ∃ x, ∀ h, Pass F (s^4) R h x := by
  have init (j : ℕ) (p : j ≤ k+1) : Stage F (s^4) R j := by
    induction j with
    | zero => exact stage_init _ _ _
    | succ j ih =>
      exact stage_succ run hs a g r ⟨j,by omega⟩ (ih (by omega))
  obtain ⟨A,c,t⟩ := init (k+1) le_rfl 1 zero_lt_one
  obtain ⟨u,hu,x,hx⟩ := c.exists
  exact ⟨x,fun h => (t _ hu).passed _ hx _ h.isLt⟩

end AllStages

section Select

variable {F : Finset ℕ} {k s b : ℕ} {R : Rule k}

theorem paint (run : RunTo F k) (a : Legal R)
    {x : Vec} (all : ∀ h, Pass F b R h x) :
    ∃ (u : ℕ → Fin (k+1)) (f : ℕ → Word b),
      ∀ h E, R h (fun j => F.filter (fun v => u v = j)) E →
        ∀ c : Word b, ¬ (∀ v ∈ E, f v = c) := by
  choose u data using run.level x
  choose y ok using all
  let S (i : Fin (k+1)) := F.filter (fun v => u v = i)
  have mem (i : Fin (k+1)) : S i ⊆ F := filter_subset _ _
  have eligible : Ready F S x := by
    intro i v hv
    rw [← (mem_filter.mp hv).2]
    exact (data v).1
  refine ⟨u,fun v => tagColor F b (y (u v)) v,?_⟩
  intro h E e c mono
  have sub : E ⊆ S h := (a _ _ _ e).2
  have same : Same F E c (y h) := by
    intro v hv
    rw [← (mem_filter.mp (sub hv)).2]
    exact mono v hv
  obtain ⟨v,hv,high⟩ := ok h S E mem e eligible c same
  rw [← (mem_filter.mp (sub hv)).2] at high
  exact (not_lt_of_ge high) (data v).2

/-- The finite selection principle. Groups need only be nonempty,
monotone under enlargements and rare at every fixed profile. -/
theorem selection (s : ℕ) (hs : 8 ≤ s) (F : Finset ℕ) (hf : F.Nonempty) :
    ∃ k : ℕ, ∀ R : Rule k, Legal R → Expands R → Rare s (s^4) F R →
      ∃ (u : ℕ → Fin (k+1)) (f : ℕ → Word (s^4)),
        ∀ h E, R h (fun j => F.filter (fun v => u v = j)) E →
          ∀ c : Word (s^4), ¬ (∀ v ∈ E, f v = c) := by
  obtain ⟨k,run⟩ := choose_end hf
  refine ⟨k,?_⟩
  intro R a g r
  obtain ⟨_,p⟩ := all_pass run hs a g r
  exact paint run a p

end Select

end OddDegree

theorem DissLift.select_checked : DissLift.H1 := OddDegree.selection

theorem OMA.solution : type_of% @Erdos774.erdos_774 := by
  intro A _
  exact DissLift.partition DissLift.select_checked DissPart.complete_count A
