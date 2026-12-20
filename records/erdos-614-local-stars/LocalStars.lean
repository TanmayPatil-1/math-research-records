/-
Erdős 614. Exact values and a sharp bound on the complement's 2-core.
Tanmay Patil with OpenAI Codex, December 2026. MIT license.
See NOTE.md for a proof outline, comparisons with prior work and references.
-/
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Local stars in induced subgraphs

The first four conclusions below concern the minimum number of edges in a graph
on n vertices in which each set of k+2 vertices contains a k-star. Write s=n-k-1.

* Stars614.join_formula gives sk + choose(s,2) for k+2 ≤ n ≤ 2k.
* Stars614.beyond_band constructs a graph with one fewer edge for every n ≥ 2k+1.
* Stars614.first_correction proves this construction optimal for k ≥ 57 and
  2k+1 ≤ n < 5k/2.
* Stars614.second_correction gives sk + choose(s,2) - 2 for k ≥ 57 at n = ⌈5k/2⌉.
* Stars614.core_stability and Stars614.core_sharp give a sharp stability bound
  throughout the first range, for k ≥ 32.

For the internal counting lemmas X denotes the edges that are present.
The complement on S has ec X S edges. Its neighbors of v in S are holes X S v.
A supported set induces minimum degree at least two in the complement.

This file imposes no extra hypotheses on the problem. The full range of n and k
in Erdős 614 remains open.
-/

/-! ## Blocks and supported sets in the complement -/

open Finset
namespace Stars614

variable {V : Type} [DecidableEq V]

def pairs (S : Finset V) : Finset (Sym2 V) :=
  S.sym2.filter fun e => ¬e.IsDiag

@[simp] theorem mem_pairs {S : Finset V} {v w : V} :
    s(v, w) ∈ pairs S ↔ v ∈ S ∧ w ∈ S ∧ v ≠ w := by
  simp [pairs, Sym2.mk_isDiag_iff, and_assoc]

theorem pairs_mono {S T : Finset V} (h : S ⊆ T) : pairs S ⊆ pairs T :=
  filter_subset_filter _ (sym2_mono h)

variable (X : Finset (Sym2 V))

def holes (S : Finset V) (v : V) : Finset V :=
  (S.erase v).filter fun w => s(v, w) ∉ X

@[simp] theorem mem_holes {v w : V} {S : Finset V} :
    w ∈ holes X S v ↔ w ∈ S ∧ w ≠ v ∧ s(v, w) ∉ X := by
  simp only [holes, mem_filter, mem_erase, and_assoc, and_left_comm]

theorem holes_mono {S T : Finset V} (h : S ⊆ T) (v : V) : holes X S v ⊆ holes X T v :=
  filter_subset_filter _ (erase_subset_erase _ h)

def Good (k : ℕ) : Prop :=
  ∀ S : Finset V, #S = k + 2 → ∃ v ∈ S, #(holes X S v) ≤ 1

def Supported (S : Finset V) : Prop :=
  ∀ v ∈ S, 2 ≤ #(holes X S v)

def Rich (U : Finset V) : Prop :=
  (U = ∅ ∨ 4 ≤ #U) ∧
    ∀ j : ℕ, 4 ≤ j → j ≤ #U → ∃ T ⊆ U, #T = j ∧ Supported X T

variable {X} {U W : Finset V}

theorem Rich.full (h : Rich X U) : Supported X U := by
  rcases h.1 with rfl | h4
  · simp [Supported]
  obtain ⟨T, ht, hc, hs⟩ := h.2 _ h4 le_rfl
  rwa [← eq_of_subset_of_card_le ht hc.ge]

theorem Supported.union (h : Supported X U) (g : Supported X W) : Supported X (U ∪ W) := by
  intro v hv
  rcases mem_union.mp hv with hu | hw
  · exact (h v hu).trans (card_le_card (holes_mono X subset_union_left _))
  · exact (g v hw).trans (card_le_card (holes_mono X subset_union_right _))

theorem Rich.extend (h : Rich X U) {x : V} (hx : 2 ≤ #(holes X U x)) :
    Rich X (insert x U) := by
  have hx' : 2 ≤ #U :=
    hx.trans (card_le_card ((filter_subset _ _).trans (erase_subset _ _)))
  have hu : 4 ≤ #U := h.1.resolve_left (by intro he; simp [he] at hx')
  have hi := subset_insert x U
  refine ⟨Or.inr (hu.trans (card_le_card hi)), ?_⟩
  intro j hj hj'
  by_cases hj0 : j ≤ #U
  · obtain ⟨T, ht, hc, hs⟩ := h.2 j hj hj0
    exact ⟨T, ht.trans hi, hc, hs⟩
  have hle := card_insert_le x U
  refine ⟨insert x U, Subset.rfl, by omega, ?_⟩
  intro v hv
  refine le_trans ?_ (card_le_card (holes_mono X hi v))
  rcases mem_insert.mp hv with rfl | hv
  · exact hx
  · exact h.full v hv

variable (X) in
def common (S : Finset V) (x y : V) : Finset V :=
  S.filter fun v => x ∈ holes X S v ∧ y ∈ holes X S v

theorem book {x y : V} (hne : x ≠ y) (hw : W ⊆ common X U x y)
    (hc : 2 ≤ #W) : #(insert x (insert y W)) = #W + 2 ∧ Supported X (insert x (insert y W)) := by
  have props (v) (hv : v ∈ W) :
      x ≠ v ∧ s(x, v) ∉ X ∧ y ≠ v ∧ s(y, v) ∉ X := by
    obtain ⟨h₁, h₂⟩ := (mem_filter.mp (hw hv)).2
    have hx := (mem_holes X).mp h₁
    have hy := (mem_holes X).mp h₂
    exact ⟨hx.2.1, Sym2.eq_swap ▸ hx.2.2, hy.2.1, Sym2.eq_swap ▸ hy.2.2⟩
  have nx : x ∉ W := fun hv => (props x hv).1 rfl
  have ny : y ∉ W := fun hv => (props y hv).2.2.1 rfl
  constructor
  · rw [card_insert_of_notMem (by simp [hne, nx]), card_insert_of_notMem ny]
  intro v hv
  rcases mem_insert.mp hv with rfl | hv
  · apply hc.trans
    apply card_le_card
    intro v hv
    exact (mem_holes X).mpr ⟨by simp [hv], (props v hv).1.symm, (props v hv).2.1⟩
  rcases mem_insert.mp hv with rfl | hv
  · apply hc.trans
    apply card_le_card
    intro v hv
    exact (mem_holes X).mpr ⟨by simp [hv], (props v hv).2.2.1.symm, (props v hv).2.2.2⟩
  apply one_lt_card.mpr
  exact ⟨x, (mem_holes X).mpr ⟨by simp, (props v hv).1, Sym2.eq_swap ▸ (props v hv).2.1⟩,
    y, (mem_holes X).mpr ⟨by simp, (props v hv).2.2.1, Sym2.eq_swap ▸ (props v hv).2.2.2⟩, hne⟩

theorem rich_seven {x y : V} (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ y)
    (hc : 5 ≤ #(common X U x y)) : ∃ W ⊆ U, #W = 7 ∧ Rich X W := by
  obtain ⟨T, ht, hT⟩ := exists_subset_card_eq hc
  have hcard := (book hne ht (by omega)).1
  have htu := ht.trans (filter_subset _ _)
  refine ⟨insert x (insert y T), insert_subset hx (insert_subset hy htu), by omega,
    Or.inr (by omega), ?_⟩
  intro j hj hj'
  obtain ⟨R, hr, hR⟩ := exists_subset_card_eq (s := T) (n := j-2) (by omega)
  obtain ⟨he, hs⟩ := book hne (hr.trans ht) (by omega)
  exact ⟨insert x (insert y R), insert_subset_insert x (insert_subset_insert y hr), by omega, hs⟩

end Stars614

/-! ## Counting common neighbors -/

namespace Stars614

variable {V : Type} [DecidableEq V] {X : Finset (Sym2 V)} {S : Finset V}

theorem holes_filter (X : Finset (Sym2 V)) (S : Finset V) (v : V) :
    S.filter (· ∈ holes X S v) = holes X S v := by
  ext w
  simp

theorem moment (X : Finset (Sym2 V)) (S : Finset V) :
    ∑ v ∈ S, #(holes X S v) ^ 2 = ∑ x ∈ S, ∑ y ∈ S, #(common X S x y) := by
  simp only [common, card_filter]
  have hx (v : V) : (∑ w ∈ S, if w ∈ holes X S v then 1 else 0) = #(holes X S v) := by
    rw [← card_filter, holes_filter]
  simp_rw [show ∀ x y v : V, (if x ∈ holes X S v ∧ y ∈ holes X S v then 1 else 0 : ℕ) =
      (if x ∈ holes X S v then 1 else 0) * (if y ∈ holes X S v then 1 else 0) from by
    intro x y v
    by_cases hx : x ∈ holes X S v <;> by_cases hy : y ∈ holes X S v <;> simp [hx, hy]]
  have shift (x : V) :
      (∑ y ∈ S, ∑ v ∈ S, (if x ∈ holes X S v then 1 else 0) *
        (if y ∈ holes X S v then 1 else 0)) =
      ∑ v ∈ S, (if x ∈ holes X S v then 1 else 0) * #(holes X S v) := by
    rw [sum_comm]
    simp_rw [← mul_sum, hx]
  simp_rw [shift]
  rw [sum_comm (f := fun x v => (if x ∈ holes X S v then 1 else 0) * #(holes X S v))]
  simp_rw [← sum_mul, hx, sq]

theorem second_moment
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → #(common X S x y) ≤ 4) :
    ∑ v ∈ S, #(holes X S v) ^ 2 ≤ 4 * #S ^ 2 + ∑ v ∈ S, #(holes X S v) := by
  rw [moment]
  have step (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      #(common X S x y) ≤ 4 + if x = y then #(holes X S x) else 0 := by
    by_cases e : x = y
    · subst y
      have hc : common X S x x ⊆ holes X S x := by
        intro v hv
        obtain ⟨hs, ha, _⟩ := mem_filter.mp hv
        obtain ⟨_, hne, hn⟩ := (mem_holes X).mp ha
        exact (mem_holes X).mpr ⟨hs, hne.symm, Sym2.eq_swap ▸ hn⟩
      simp only [if_true]
      exact (card_le_card hc).trans (Nat.le_add_left _ _)
    · simpa [e] using h x hx y hy e
  calc
    _ ≤ ∑ x ∈ S, ∑ y ∈ S, (4 + if x = y then #(holes X S x) else 0) :=
      sum_le_sum fun x hx => sum_le_sum fun y hy => step x hx y hy
    _ = ∑ x ∈ S, (#S * 4 + #(holes X S x)) := by
      refine sum_congr rfl fun x hx => ?_
      simp [sum_add_distrib, hx]
    _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul]; ring

end Stars614

/-! ## Edge counts and cuts -/

namespace Stars614
variable {V : Type} [DecidableEq V] {S T U : Finset V} {v w : V} {X : Finset (Sym2 V)}

def tri (n : ℕ) := n.choose 2

theorem tri_zero : tri 0 = 0 := rfl

theorem tri_step (n : ℕ) : tri (n+1) = n + tri n := by
  unfold tri
  rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]

theorem tri_twice (n : ℕ) : 2 * tri n + n = n^2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tri_step]; nlinarith

theorem tri_up {a b : ℕ} (h : a ≤ b) : tri a ≤ tri b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [tri_step]; omega

def ec (X : Finset (Sym2 V)) (S : Finset V) := #(pairs S \ X)
def cut (X : Finset (Sym2 V)) (S T : Finset V) := ∑ v ∈ S, #(holes X T v)

theorem holes_sub (X : Finset (Sym2 V)) (S : Finset V) (v : V) : holes X S v ⊆ S :=
  (filter_subset _ _).trans (erase_subset _ _)

theorem flip {v w : V} (hv : v ∈ S) (h : w ∈ holes X T v) : v ∈ holes X S w := by
  obtain ⟨_, hn, he⟩ := (mem_holes X).mp h
  exact (mem_holes X).mpr ⟨hv, hn.symm, Sym2.eq_swap ▸ he⟩

theorem hole_union (X : Finset (Sym2 V)) (v : V) (hd : Disjoint S T) :
    #(holes X (S ∪ T) v) = #(holes X S v) + #(holes X T v) := by
  have e : holes X (S ∪ T) v = holes X S v ∪ holes X T v := by
    ext w
    simp only [mem_holes, mem_union]
    tauto
  rw [e, card_union_of_disjoint (Disjoint.mono (holes_sub _ _ _) (holes_sub _ _ _) hd)]

theorem hole_insert (X : Finset (Sym2 V)) (v : V) (hn : v ∉ S) :
    holes X (insert v S) v = holes X S v := by simp [holes, hn]

@[simp] theorem ec_empty (X : Finset (Sym2 V)) : ec X ∅ = 0 := by
  simp [ec, pairs]

theorem ec_insert (X : Finset (Sym2 V)) (hv : v ∉ S) :
    ec X (insert v S) = ec X S + #(holes X S v) := by
  have he : pairs (insert v S) \ X = (pairs S \ X) ∪ (holes X S v).image (fun w => s(v, w)) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      constructor
      · intro h
        obtain ⟨h₁, h₂⟩ := mem_sdiff.mp h
        obtain ⟨ha, hb, hn⟩ := mem_pairs.mp h₁
        by_cases ea : a = v
        · subst a
          exact mem_union_right _ (mem_image.mpr ⟨b,
            (mem_holes X).mpr ⟨(mem_insert.mp hb).resolve_left hn.symm, hn.symm, h₂⟩, rfl⟩)
        by_cases eb : b = v
        · subst b
          exact mem_union_right _ (mem_image.mpr ⟨a,
            (mem_holes X).mpr ⟨(mem_insert.mp ha).resolve_left hn, hn, Sym2.eq_swap ▸ h₂⟩,
            Sym2.eq_swap⟩)
        exact mem_union_left _ (mem_sdiff.mpr ⟨mem_pairs.mpr
          ⟨(mem_insert.mp ha).resolve_left ea, (mem_insert.mp hb).resolve_left eb, hn⟩, h₂⟩)
      · intro h
        rcases mem_union.mp h with h | h
        · exact mem_sdiff.mpr ⟨pairs_mono (subset_insert _ _) (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
        obtain ⟨w, hw, he⟩ := mem_image.mp h
        rw [← he]
        obtain ⟨hs, hn, ha⟩ := (mem_holes X).mp hw
        exact mem_sdiff.mpr ⟨mem_pairs.mpr ⟨mem_insert_self _ _, mem_insert_of_mem hs, hn.symm⟩, ha⟩
  have hd : Disjoint (pairs S \ X) ((holes X S v).image (fun w => s(v, w))) := by
    apply disjoint_left.mpr
    intro e hs ht
    obtain ⟨w, _, rfl⟩ := mem_image.mp ht
    exact hv (mem_pairs.mp (mem_sdiff.mp hs).1).1
  unfold ec
  rw [he, card_union_of_disjoint hd, card_image_of_injective _
    (show Function.Injective (fun w => s(v, w)) from fun _ _ h => Sym2.congr_right.mp h)]

theorem ec_erase (X : Finset (Sym2 V)) (hv : v ∈ S) :
    ec X (S.erase v) + #(holes X S v) = ec X S := by
  have h := ec_insert X (notMem_erase v S)
  rwa [insert_erase hv, show holes X (S.erase v) v = holes X S v by simp [holes], eq_comm] at h

theorem pair_count (S : Finset V) : #(pairs S) = tri #S := by
  have h : ec ∅ S = tri #S := by
    induction S using Finset.induction_on with
    | empty => simp [tri_zero]
    | @insert v S hv ih =>
      rw [ec_insert _ hv, ih, card_insert_of_notMem hv, tri_step]
      simp [holes, hv, add_comm]
  simpa [ec] using h

theorem ec_cap (X : Finset (Sym2 V)) (S : Finset V) : ec X S ≤ tri #S :=
  (card_le_card sdiff_subset).trans_eq (pair_count S)

theorem ec_mono (X : Finset (Sym2 V)) (h : S ⊆ T) : ec X S ≤ ec X T :=
  card_le_card (sdiff_subset_sdiff (pairs_mono h) Subset.rfl)

theorem ec_union (X : Finset (Sym2 V)) (hd : Disjoint S T) :
    ec X (S ∪ T) = ec X S + ec X T + cut X S T := by
  induction S using Finset.induction_on with
  | empty => simp [cut]
  | @insert v S hv ih =>
    obtain ⟨hn, hd'⟩ := disjoint_insert_left.mp hd
    rw [insert_union, ec_insert X (show v ∉ S ∪ T by simp [hv, hn]), hole_union X v hd',
      ih hd', ec_insert X hv]
    simp only [cut, sum_insert hv]
    omega

theorem cut_comm (X : Finset (Sym2 V)) (hd : Disjoint S T) :
    cut X S T = cut X T S := by
  have h := ec_union X hd
  rw [union_comm, ec_union X hd.symm] at h
  omega

theorem cut_single (X : Finset (Sym2 V)) (hv : v ∉ S) :
    cut X S {v} = #(holes X S v) := by
  rw [cut_comm X (disjoint_singleton_right.mpr hv)]
  simp [cut]

theorem cut_union (X : Finset (Sym2 V)) (U : Finset V) (hd : Disjoint S T) :
    cut X (S ∪ T) U = cut X S U + cut X T U := sum_union hd

theorem cut_right (X : Finset (Sym2 V)) (U : Finset V) (hd : Disjoint S T) :
    cut X U (S ∪ T) = cut X U S + cut X U T := by
  simp only [cut, hole_union X _ hd, sum_add_distrib]

theorem cut_le (X : Finset (Sym2 V)) {A B : Finset V} (ha : S ⊆ A) (hb : T ⊆ B) :
    cut X S T ≤ cut X A B := by
  unfold cut
  exact (sum_le_sum (s := S) fun v _ => card_le_card (holes_mono X hb v)).trans
    (sum_le_sum_of_subset_of_nonneg ha fun _ _ _ => Nat.zero_le _)

theorem twice_ec (X : Finset (Sym2 V)) (S : Finset V) : cut X S S = 2 * ec X S := by
  induction S using Finset.induction_on with
  | empty => simp [cut]
  | @insert v S hv ih =>
    have he : cut X (insert v S) (insert v S) =
        #(holes X (insert v S) v) + cut X S (insert v S) := by rw [cut, sum_insert hv]; rfl
    rw [he, hole_insert X v hv, ec_insert X hv]
    have hs : cut X S (insert v S) = #(holes X S v) + cut X S S := by
      rw [← singleton_union, cut_right X S (disjoint_singleton_left.mpr hv), cut_single X hv]
    rw [hs, ih]
    omega

theorem cut_erase (X : Finset (Sym2 V)) (T : Finset V) (hv : v ∈ S) :
    cut X (S.erase v) T + #(holes X T v) = cut X S T := by
  exact sum_erase_add _ _ hv

theorem cut_zero (hv : ∀ x ∈ S, #(holes X T x) = 0) :
    cut X S T = 0 := sum_eq_zero hv

end Stars614

/-! ## A largest block and the four-cycle bound -/


namespace Stars614
variable {V : Type} [DecidableEq V] {X : Finset (Sym2 V)} {S U W T : Finset V}

structure Largest (X : Finset (Sym2 V)) (S U : Finset V) : Prop where
  sub : U ⊆ S
  rich : Rich X U
  bound : ∀ A ⊆ S, Rich X A → #A ≤ #U

theorem exists_largest (X : Finset (Sym2 V)) (S : Finset V) :
    ∃ U, Largest X S U := by
  classical
  have he : Rich X ∅ := ⟨Or.inl rfl, fun j hj h => by rw [card_empty] at h; omega⟩
  obtain ⟨U, h, hmax⟩ := exists_max_image (S.powerset.filter (Rich X)) card
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), he⟩⟩
  obtain ⟨hu, hr⟩ := mem_filter.mp h
  exact ⟨U, mem_powerset.mp hu, hr, fun A ha ha' =>
    hmax A (mem_filter.mpr ⟨mem_powerset.mpr ha, ha'⟩)⟩

theorem Largest.outer (h : Largest X S U) (v) (hv : v ∈ S \ U) :
    #(holes X U v) ≤ 1 := by
  by_contra! hn
  obtain ⟨hs, hu⟩ := mem_sdiff.mp hv
  have e := h.bound _ (insert_subset hs h.sub) (h.rich.extend hn)
  rw [card_insert_of_notMem hu] at e
  omega

theorem Largest.attachments (h : Largest X S U) : cut X (S \ U) U ≤ #(S \ U) := by
  calc
    _ ≤ ∑ _v ∈ S \ U, (1 : ℕ) := sum_le_sum h.outer
    _ = _ := by simp

theorem Largest.no_small (h : Largest X S U) {l : ℕ} (hle : l ≤ 4)
    (dense : ∀ j, l ≤ j → j ≤ #U → ∃ A ⊆ U, #A = j ∧ Supported X A)
    (hw : W ⊆ S \ U) (hp : 0 < #W) (hs : l + #W ≤ #U + 1) : ¬ Supported X W := by
  intro ht
  have hd : Disjoint U W := disjoint_left.mpr fun _ hu hw' => (mem_sdiff.mp (hw hw')).2 hu
  have he := card_union_of_disjoint hd
  have hr : Rich X (U ∪ W) := by
    rcases h.rich.1 with hem | hu
    · have hz : #U = 0 := by rw [hem, card_empty]
      obtain ⟨v,hv⟩ := card_pos.mp hp
      have hh := (ht v hv).trans (card_le_card (holes_sub X W v))
      omega
    refine ⟨Or.inr (by omega), ?_⟩
    intro j hj hj'
    by_cases hle' : j ≤ #U
    · obtain ⟨A, ha, hc, hA⟩ := h.rich.2 j hj hle'
      exact ⟨A, ha.trans subset_union_left, hc, hA⟩
    obtain ⟨A, ha, hc, hA⟩ := dense (j-#W) (by omega) (by omega)
    refine ⟨A ∪ W, union_subset_union ha Subset.rfl, ?_, hA.union ht⟩
    rw [card_union_of_disjoint (Disjoint.mono_left ha hd)]
    omega
  have := h.bound _ (union_subset h.sub (hw.trans sdiff_subset)) hr
  omega

def NoFour (X : Finset (Sym2 V)) (S : Finset V) : Prop :=
  ∀ T ⊆ S, #T = 4 → ¬ Supported X T

theorem Largest.no_four (h : Largest X S U) (h7 : 7 ≤ #U) : NoFour X (S \ U) :=
  fun _ ha hc => h.no_small (l := 4) le_rfl h.rich.2 ha (by omega) (by omega)

theorem Largest.no_four_triangle (h : Largest X S U) (h6 : 6 ≤ #U)
    (ht : ∃ A ⊆ U, #A = 3 ∧ Supported X A) : NoFour X (S \ U) := by
  intro T ha hc
  refine h.no_small (l := 3) (by decide) ?_ ha (by omega) (by omega)
  intro j hj hj'
  rcases eq_or_lt_of_le hj with rfl | h'
  · exact ht
  · exact h.rich.2 _ h' hj'

theorem NoFour.codegree (hf : NoFour X S) (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hn : x ≠ y) :
    #(Stars614.common X S x y) ≤ 1 := by
  by_contra! he
  obtain ⟨W, hw, hc⟩ := exists_subset_card_eq (n := 2) he
  obtain ⟨ha, hs⟩ := book hn hw hc.ge
  have hsub : W ⊆ S := hw.trans (filter_subset _ _)
  exact hf _ (insert_subset hx (insert_subset hy hsub)) (by omega) hs

theorem NoFour.moment (hf : NoFour X S) :
    ∑ v ∈ S, #(holes X S v)^2 + #S ≤ #S^2 + cut X S S := by
  rw [Stars614.moment]
  have row (x) (hx : x ∈ S) :
      (∑ y ∈ S, #(common X S x y)) + 1 ≤ #S + #(holes X S x) := by
    have diag : common X S x x ⊆ holes X S x := fun v hv => flip (mem_filter.mp hv).1 (mem_filter.mp hv).2.1
    have off : ∑ y ∈ S.erase x, #(common X S x y) ≤ #(S.erase x) := by
      calc
        _ ≤ ∑ _ ∈ S.erase x, (1 : ℕ) := sum_le_sum fun y hy =>
          hf.codegree _ hx _ (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
        _ = _ := by simp
    have h₁ := card_le_card diag
    have h₂ := card_pos.mpr ⟨x,hx⟩
    rw [← sum_erase_add _ _ hx]
    rw [card_erase_of_mem hx] at off
    omega
  have h := sum_le_sum row
  simpa [sum_add_distrib, cut, sq] using h

theorem NoFour.edge_bound (hf : NoFour X S) (z : ℕ) :
    4*z*ec X S + #S ≤ #S^2 + 2*ec X S + #S*z^2 := by
  have hz (d : ℕ) : 2*z*d ≤ d^2 + z^2 := by
    zify
    nlinarith [sq_nonneg ((d : ℤ) - z)]
  have hh := sum_le_sum (s := S) (fun v _ => hz #(holes X S v))
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at hh
  have ht := hf.moment
  rw [twice_ec] at ht
  rw [show ∑ v ∈ S, #(holes X S v) = 2 * ec X S from twice_ec X S] at hh
  nlinarith

theorem NoFour.bound3 (hf : NoFour X S) : 10 * ec X S ≤ #S * (#S + 8) := by
  nlinarith [hf.edge_bound 3]

theorem NoFour.bound5 (hf : NoFour X S) : 18 * ec X S ≤ #S * (#S + 24) := by
  nlinarith [hf.edge_bound 5]

theorem no_four_of_small (h : ∀ U ⊆ S, Rich X U → #U ≤ 3) : NoFour X S := by
  intro T ht hc hs
  have hr : Rich X T := ⟨Or.inr hc.ge, fun j hj hj' =>
    ⟨T, Subset.rfl, by omega, hs⟩⟩
  have := h _ ht hr
  omega

end Stars614

/-! ## Forests and minimal sets with excess -/

namespace Stars614
variable {V : Type} [DecidableEq V] {X : Finset (Sym2 V)} {S U W A : Finset V}

theorem Supported.size (hs : Supported X S) (h : 0 < #S) : 3 ≤ #S := by
  obtain ⟨v,hv⟩ := card_pos.mp h
  have he : #(holes X S v) ≤ #(S.erase v) := card_filter_le _ _
  rw [card_erase_of_mem hv] at he
  have := hs v hv
  omega

def Thin (X : Finset (Sym2 V)) (S : Finset V) (t : ℕ) : Prop :=
  ∀ W ⊆ S, 0 < #W → #W ≤ t → ¬ Supported X W

theorem Thin.sub {t : ℕ} (h : Thin X S t) (ha : A ⊆ S) : Thin X A t :=
  fun W hw => h W (hw.trans ha)

theorem Thin.forest {t : ℕ} (h : Thin X S t) (hp : 0 < #S) (hb : #S ≤ t) :
    ec X S < #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hn : ¬Supported X S := h _ Subset.rfl hp hb
    unfold Supported at hn
    push Not at hn
    obtain ⟨v, hv, hd⟩ := hn
    by_cases hsmall : #S = 1
    · have hc := ec_cap X S
      rw [hsmall, show tri 1 = 0 from rfl] at hc
      omega
    have he := card_erase_of_mem hv
    have hi := ih (S.erase v) (erase_ssubset hv) (h.sub (erase_subset _ _)) (by omega) (by omega)
    have := ec_erase X hv
    omega

theorem light (X : Finset (Sym2 V)) (hp : 0 < #S) :
    ∃ v ∈ S, #S * #(holes X S v) ≤ 2 * ec X S := by
  by_contra! hd
  have h := sum_lt_sum_of_nonempty (card_pos.mp hp) hd
  rw [sum_const, smul_eq_mul, ← mul_sum,
    show (∑ v ∈ S, #(holes X S v)) = 2 * ec X S from twice_ec X S] at h
  exact lt_irrefl _ h

theorem Thin.average {t : ℕ} (h : Thin X S t) (ht : 2 ≤ t) (hts : t ≤ #S) :
    t * ec X S + #S ≤ #S ^ 2 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_or_lt_of_le hts with he | he
    · have hh := h.forest (by omega) he.ge
      nlinarith
    obtain ⟨v, hv, hd⟩ := light X (show 0 < #S by omega)
    have hc := card_erase_of_mem hv
    have hi := ih (S.erase v) (erase_ssubset hv) (h.sub (erase_subset _ _)) (by omega)
    have hcard : #(S.erase v) + 1 = #S := by omega
    have hec := ec_erase X hv
    have hi' : t * ec X (S.erase v) + 3 * #S ≤ #S ^ 2 + 2 := by
      nlinarith [congrArg (· ^ 2) hcard]
    apply Nat.le_of_mul_le_mul_left (c := #S - 2) _ (by omega)
    have hq : #S - 2 + 2 = #S := by omega
    nlinarith only [Nat.mul_le_mul_left #S hi', Nat.mul_le_mul_left t hd,
      congrArg (fun a => #S*t*a) hec, congrArg (fun a => a*(t*ec X S + #S)) hq,
      congrArg (fun a => a*#S^2) hq]

theorem Thin.weak {t : ℕ} (h : Thin X S t) (ht : 2 ≤ t) (ha : #S ≤ t+1) :
    ec X S ≤ #S := by
  by_cases hp : 0 < #S
  · by_cases hb : #S ≤ t
    · exact (h.forest hp hb).le
    have he := h.average ht (by omega)
    have hh : #S = t+1 := by omega
    apply Nat.le_of_mul_le_mul_left (c := t) _ (by omega)
    nlinarith [congrArg (fun a => #S*a) hh]
  · have hs : #S = 0 := by omega
    exact (ec_cap _ _).trans (by rw [hs, tri_zero])

def attached (X : Finset (Sym2 V)) (S U : Finset V) :=
  S.filter fun v => 0 < #(holes X U v)

theorem attached_card (h : ∀ v ∈ S, #(holes X U v) ≤ 1) :
    #(attached X S U) = cut X S U := by
  rw [attached, card_filter, cut]
  refine sum_congr rfl fun v hv => ?_
  have := h v hv
  split <;> omega

theorem cut_card (h : ∀ v ∈ S, #(holes X U v) ≤ 1) : cut X S U ≤ #S := by
  rw [← attached_card h]
  exact card_filter_le _ _

theorem supports_both {A : Finset V} (h : Supported X A)
    (hd : Disjoint A W) (hw : ∀ v ∈ W, 2 ≤ #(holes X W v) + #(holes X A v)) :
    Supported X (A ∪ W) := by
  intro v hv
  rw [hole_union X v hd]
  rcases mem_union.mp hv with ha | hv
  · exact (h v ha).trans (Nat.le_add_right _ _)
  · rw [add_comm]; exact hw v hv

theorem nonempty_link (hp : 0 < #W)
    (h : ∀ T ⊆ W, 0 < #T → #T < #W → 0 < cut X (W \ T) T) :
    #W ≤ ec X W + 1 := by
  classical
  obtain ⟨w, hw⟩ := card_pos.mp hp
  let F := W.powerset.filter fun T => #T ≤ ec X T + 1
  have hf : F.Nonempty := ⟨{w}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hw),
    by rw [card_singleton]; omega⟩⟩
  obtain ⟨A, ha, hb⟩ := exists_max_image F card hf
  obtain ⟨he, hgood⟩ := mem_filter.mp ha
  have hs := mem_powerset.mp he
  by_cases hn : #A = #W
  · rwa [← eq_of_subset_of_card_le hs hn.ge]
  have hp' : 0 < #A := by
    have hh := hb {w} (mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hw),
      by rw [card_singleton]; omega⟩)
    rw [card_singleton] at hh
    omega
  have ht := h A hs hp' (lt_of_le_of_ne (card_le_card hs) hn)
  unfold cut at ht
  obtain ⟨v, hv, hd⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp ht
  obtain ⟨hv, hv'⟩ := mem_sdiff.mp hv
  have hi := card_insert_of_notMem hv'
  have hc := ec_insert X hv'
  have := hb (insert v A) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv hs), by omega⟩)
  omega

def Minimal (X : Finset (Sym2 V)) (U W : Finset V) : Prop :=
  #W < ec X W + cut X W U ∧
    ∀ T ⊆ W, #T < #W → ec X T + cut X T U ≤ #T

theorem shrink (h : #S < ec X S + cut X S U) : ∃ W ⊆ S, Minimal X U W := by
  let F := S.powerset.filter fun T => #T < ec X T + cut X T U
  obtain ⟨W, hw, hm⟩ := exists_min_image F card
    ⟨S, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, h⟩⟩
  obtain ⟨hsub, hen⟩ := mem_filter.mp hw
  have hs := mem_powerset.mp hsub
  refine ⟨W, hs, hen, ?_⟩
  intro T ht hn
  by_contra! he
  exact hn.not_ge (hm _ (mem_filter.mpr ⟨mem_powerset.mpr (ht.trans hs), he⟩))

theorem Minimal.internal (h : Minimal X U W) : #W ≤ ec X W + 1 := by
  have hp : 0 < #W := by
    by_contra! ht
    have hz : W = ∅ := card_eq_zero.mp (by omega)
    simpa [hz, cut] using h.1
  apply nonempty_link hp
  intro T ht hT hn
  have hc := card_sdiff_add_card_eq_card ht
  have ha := h.2 T ht hn
  have hb := h.2 _ (show W \ T ⊆ W from sdiff_subset) (by omega)
  have hd : Disjoint (W \ T) T := disjoint_sdiff_self_left
  have he := ec_union X hd
  have hcut := cut_union X U hd
  rw [sdiff_union_of_subset ht] at he hcut
  have hh := h.1
  omega

theorem Minimal.deg (h : Minimal X U W) (ha : A ⊆ U) (he : #W < ec X W + cut X W A)
    (v) (hv : v ∈ W) : 2 ≤ #(holes X W v) + #(holes X A v) := by
  have hc := card_erase_of_mem hv
  have hp := card_pos.mpr ⟨v,hv⟩
  have hm := h.2 _ (erase_subset v W) (by omega)
  have hu := cut_le X (show W.erase v ⊆ W.erase v from Subset.rfl) ha
  have h₁ := cut_erase X A hv
  have h₂ := ec_erase X hv
  omega

end Stars614

/-! ## Extension with a pair of marks -/

namespace Stars614

variable {V : Type} [DecidableEq V] {X : Finset (Sym2 V)} {S A T U W : Finset V}

theorem degree_full {v : V} (hv : v ∈ S) (h : #S ≤ #(holes X S v) + 1) :
    holes X S v = S.erase v := by
  apply eq_of_subset_of_card_le (filter_subset _ _)
  change #(S.erase v) ≤ #(holes X S v)
  rw [card_erase_of_mem hv]
  omega

theorem dense_marks {q : ℕ} (ha : A ⊆ U) (hc : #A ≤ 2) (hq : 3 ≤ q) (ht : q ≤ #U)
    (hd : tri #U + 3 ≤ ec X U + #U) :
    ∃ P, A ⊆ P ∧ P ⊆ U ∧ #P = q ∧
      ∀ v ∈ P, 2 ≤ #(holes X P v) ∨ (v ∈ A ∧ 1 ≤ #(holes X P v)) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases eq_or_lt_of_le ht with he | he
    · refine ⟨U, ha, Subset.rfl, he.symm, fun v hv => Or.inl ?_⟩
      have hm := ec_cap X (U.erase v)
      have hm' := ec_erase X hv
      have heq : #(U.erase v) + 1 = #U := by rw [card_erase_of_mem hv]; omega
      have hn := tri_step #(U.erase v)
      rw [heq] at hn
      omega
    by_cases hbad : ∃ v ∈ U, v ∉ A ∧ #(holes X U v) + 1 < #U
    · obtain ⟨v, hv, hva, hδ⟩ := hbad
      have hs : A ⊆ U.erase v := subset_erase.mpr ⟨ha, hva⟩
      have heq : #(U.erase v) + 1 = #U := by rw [card_erase_of_mem hv]; omega
      have hm := ec_erase X hv
      have hn := tri_step #(U.erase v)
      rw [heq] at hn
      obtain ⟨P, hp, hu, hP, hP'⟩ := ih (U.erase v) (erase_ssubset hv) hs (by omega) (by omega)
      exact ⟨P, hp, hu.trans (erase_subset _ _), hP, hP'⟩
    push Not at hbad
    obtain ⟨P, hA, hP, hp⟩ := exists_subsuperset_card_eq ha (by omega : #A ≤ q) he.le
    have full (v) (hv : v ∈ P) (hn : v ∉ A) : P.erase v ⊆ holes X P v := by
      intro w hw
      obtain ⟨hne, hw⟩ := mem_erase.mp hw
      have he' : w ∈ holes X U v := by
        rw [degree_full (hP hv) (hbad v (hP hv) hn)]
        exact mem_erase.mpr ⟨hne, hP hw⟩
      exact (mem_holes X).mpr ⟨hw, ((mem_holes X).mp he').2⟩
    refine ⟨P, hA, hP, hp, fun v hv => ?_⟩
    by_cases hm : v ∈ A
    · have hn : ¬P ⊆ A := fun hs => by have := card_le_card hs; omega
      obtain ⟨w, hw, hw'⟩ := not_subset.mp hn
      have hne : v ≠ w := fun h => hw' (h ▸ hm)
      have he' := full w hw hw' (mem_erase.mpr ⟨hne, hv⟩)
      exact Or.inr ⟨hm, card_pos.mpr ⟨w, flip hw he'⟩⟩
    · have hm' := card_le_card (full v hv hm)
      rw [card_erase_of_mem hv] at hm'
      exact Or.inl (by omega)

theorem Minimal.marks (h : Minimal X U W) (h₁ : ∀ v ∈ W, #(holes X U v) ≤ 1) :
    ∃ A ⊆ U, #A ≤ 2 ∧ #W < ec X W + cut X W A ∧ ∀ v ∈ A, 1 ≤ #(holes X W v) := by
  let m := min 2 (cut X W U)
  have hm : m ≤ #(attached X W U) := by
    rw [attached_card h₁]
    exact min_le_right _ _
  obtain ⟨B, hb, hc⟩ := exists_subset_card_eq hm
  let A := B.biUnion (holes X U)
  have has (v) (hv : v ∈ B) : 1 ≤ #(holes X A v) := by
    have hpos := (mem_filter.mp (hb hv)).2
    obtain ⟨w, hw⟩ := card_pos.mp hpos
    exact card_pos.mpr ⟨w, (mem_holes _).mpr
      ⟨mem_biUnion.mpr ⟨v, hv, hw⟩, ((mem_holes _).mp hw).2⟩⟩
  have hw : B ⊆ W := hb.trans (filter_subset _ _)
  have hs : A ⊆ U := by
    intro v hv
    obtain ⟨w, _, he⟩ := mem_biUnion.mp hv
    exact holes_sub X _ _ he
  have hsize : #A ≤ #B := by
    calc
      _ ≤ ∑ v ∈ B, #(holes X U v) := card_biUnion_le
      _ ≤ ∑ _ ∈ B, (1 : ℕ) := sum_le_sum (fun _ h => h₁ _ (hw h))
      _ = _ := by simp
  have hlo : #B ≤ cut X W A := by
    calc
      _ = ∑ _ ∈ B, (1 : ℕ) := by simp
      _ ≤ cut X B A := sum_le_sum has
      _ ≤ cut X W A := cut_le X hw Subset.rfl
  refine ⟨A, hs, hsize.trans (hc.trans_le (min_le_left _ _)), ?_, ?_⟩
  · have := h.internal
    have hh := h.1
    unfold m at hc
    omega
  · intro v hv
    obtain ⟨w, hw', he⟩ := mem_biUnion.mp hv
    exact card_pos.mpr ⟨w, flip (hw hw') he⟩

theorem Minimal.fill (h : Minimal X U W) (hd : Disjoint U W)
    (h₁ : ∀ v ∈ W, #(holes X U v) ≤ 1)
    (hu : tri #U + 3 ≤ ec X U + #U) {q : ℕ} (hq : 3 ≤ q) (ht : q ≤ #U) :
    ∃ P ⊆ U, #P = q ∧ Supported X (P ∪ W) := by
  obtain ⟨A, ha, hc, he, hA⟩ := h.marks h₁
  obtain ⟨P, hap, hp, hq', hm⟩ := dense_marks ha hc hq ht hu
  refine ⟨P, hp, hq', fun v hv => ?_⟩
  rw [hole_union X _ (Disjoint.mono_left hp hd)]
  rcases mem_union.mp hv with hv | hv
  · rcases hm v hv with hh | ⟨hv, hh⟩
    · omega
    · have := hA v hv
      omega
  · have := h.deg ha he v hv
    have := card_le_card (holes_mono X hap v)
    omega

end Stars614

/-! ## The independence test for attached vertices -/

namespace Stars614

variable {V : Type} [DecidableEq V] {X : Finset (Sym2 V)} {S A T U W : Finset V}

theorem gap_pair (h : 0 < ec X A) :
    ∃ W ⊆ A, #W = 2 ∧ 0 < ec X W := by
  obtain ⟨e, he⟩ := card_pos.mp h
  induction e using Sym2.inductionOn with
  | _ v w =>
    obtain ⟨hp, hn⟩ := mem_sdiff.mp he
    obtain ⟨hv, hw, hne⟩ := mem_pairs.mp hp
    refine ⟨{v,w}, insert_subset hv (singleton_subset_iff.mpr hw), by simp [hne], ?_⟩
    exact card_pos.mpr ⟨s(v,w), mem_sdiff.mpr ⟨mem_pairs.mpr ⟨by simp, by simp, hne⟩, hn⟩⟩

theorem gap_cost (ha : A ⊆ S) (hz : ec X A = 0) : ec X S + tri #A ≤ tri #S := by
  have hax : pairs A ⊆ X := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz)
  have hd : Disjoint (pairs S \ X) (pairs A) :=
    disjoint_left.mpr fun _ ht hu => (mem_sdiff.mp ht).2 (hax hu)
  rw [← pair_count, ← pair_count, ec, ← card_union_of_disjoint hd]
  exact card_le_card (union_subset sdiff_subset (pairs_mono ha))

theorem triangle_six (hu : #U = 6) (he : 10 ≤ ec X U) :
    ∃ A ⊆ U, #A = 3 ∧ Supported X A := by
  have hd : ∃ v ∈ U, 4 ≤ #(holes X U v) := by
    by_contra! hs
    have hm : cut X U U ≤ ∑ _ ∈ U, (3 : ℕ) := sum_le_sum fun v hv => Nat.le_of_lt_succ (hs v hv)
    rw [twice_ec, sum_const, smul_eq_mul, hu] at hm
    omega
  obtain ⟨v, hv, hdv⟩ := hd
  have hp : 0 < ec X (holes X U v) := by
    by_contra! hz
    have hh := gap_cost (holes_sub X U v) (Nat.eq_zero_of_le_zero hz)
    rw [hu, show tri 6 = 15 from rfl] at hh
    have hm := tri_up hdv
    rw [show tri 4 = 6 from rfl] at hm
    omega
  obtain ⟨W, hw, hwc, hp'⟩ := gap_pair hp
  have hn : v ∉ W := fun h => ((mem_holes X).mp (hw h)).2.1 rfl
  have hh : W ⊆ holes X W v := by
    intro w hm
    exact (mem_holes X).mpr ⟨hm, ((mem_holes X).mp (hw hm)).2⟩
  refine ⟨insert v W, insert_subset hv (hw.trans (holes_sub _ _ _)),
    by rw [card_insert_of_notMem hn, hwc], ?_⟩
  have he' := ec_insert X hn
  have hc := card_le_card hh
  have hs := card_insert_of_notMem hn
  intro x hx
  have hb := ec_erase X hx
  have hm := ec_cap X ((insert v W).erase x)
  rw [card_erase_of_mem hx, hs, hwc, show tri (2 + 1 - 1) = 1 from rfl] at hm
  omega

theorem Minimal.size (h : Minimal X U W) (h₁ : ∀ v ∈ W, #(holes X U v) ≤ 1) :
    2 ≤ #W := by
  have hp := h.1
  have h₂ := cut_card h₁
  have h₃ := ec_cap X W
  by_contra! he
  have hh := tri_up (show #W ≤ 1 by omega)
  rw [show tri 1 = 0 by rfl] at hh
  omega

theorem Largest.no_links (h : Largest X S U) (h4 : 4 ≤ #U)
    (hcase : tri #U + 3 ≤ ec X U + #U ∨
      ∀ Z ⊆ S, #Z = #U+2 → ¬ Supported X Z) :
    ec X (S \ U) + tri (cut X (S \ U) U) ≤ tri #(S \ U) := by
  let A := attached X (S \ U) U
  have ha : A ⊆ S \ U := filter_subset _ _
  rw [← attached_card h.outer]
  apply gap_cost ha
  by_contra! hn
  obtain ⟨W, hw, hc, he⟩ := gap_pair (Nat.pos_of_ne_zero hn)
  have hs := hw.trans ha
  have ho : ∀ v ∈ W, #(holes X U v) ≤ 1 := fun _ h' => h.outer _ (hs h')
  have eq : cut X W U = #W := by
    rw [← attached_card ho]
    have heq : attached X W U = W := filter_true_of_mem (fun _ h => (mem_filter.mp (hw h)).2)
    rw [heq]
  have hm : Minimal X U W := by
    refine ⟨by omega, ?_⟩
    intro T ht hl
    have hec := ec_cap X T
    have ht' := tri_up (show #T ≤ 1 by omega)
    rw [show tri 1 = 0 by rfl] at ht'
    have hc' := cut_card (fun v hv => ho v (ht hv))
    omega
  have hd : Disjoint U W := disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp (hs hv)).2 hu
  have hu := union_subset h.sub (hs.trans sdiff_subset)
  have hp := supports_both h.rich.full hd (hm.deg Subset.rfl hm.1)
  have heq := card_union_of_disjoint hd
  rcases hcase with he' | hu'
  · obtain ⟨P, hpu, hpc, hpt⟩ := hm.fill hd ho he' (q := #U - 1) (by omega) (by omega)
    have hrc : Rich X (U ∪ W) := by
      refine ⟨Or.inr (by omega), ?_⟩
      intro j hj hj'
      by_cases hle : j ≤ #U
      · obtain ⟨T, ht, hct, hst⟩ := h.rich.2 _ hj hle
        exact ⟨T, ht.trans subset_union_left, hct, hst⟩
      by_cases heq' : j = #U + 1
      · refine ⟨P ∪ W, union_subset_union hpu Subset.rfl, ?_, hpt⟩
        rw [card_union_of_disjoint (Disjoint.mono_left hpu hd)]
        omega
      exact ⟨U ∪ W, Subset.rfl, by omega, hp⟩
    have := h.bound _ hu hrc
    omega
  · exact hu' _ hu (by omega) hp

end Stars614

/-! ## Kernel-checked inequalities for blocks of order up to six -/


namespace Stars614

-- In each row h the entry at v bounds the number of edges of a graph on v
-- vertices whose largest block has order at most h. Only h=3,4,5,6 are used.
def cap (h v : ℕ) : ℕ :=
  if 20 ≤ v then (v*(v+6)-1)/8
  else if h ≤ 3 then min (tri v) (v*(v+8)/10)
  else if h = 4 then [0,0,1,3,6,7,8,10,14,16,18,21,26,29,32,36,42,46,50,55][v]?.getD 0
  else if h = 5 then [0,0,1,3,6,10,11,12,14,17,22,24,26,29,33,39,42,46,50,55][v]?.getD 0
  else [0,0,1,3,6,10,15,16,17,19,22,24,30,32,34,39,42,46,51,55][v]?.getD 0

theorem cap_up {g h n : ℕ} (hg : 3 ≤ g) (hgh : g ≤ h) (hh : h ≤ 6) :
    cap g n ≤ cap h n := by
  by_cases hn : 20 ≤ n
  · simp [cap, hn]
  have ht : ∀ i : Fin 20, cap 3 i ≤ cap 4 i ∧ cap 4 i ≤ cap 5 i ∧ cap 5 i ≤ cap 6 i := by
    decide +kernel
  have hn' := ht ⟨n, by omega⟩
  change cap 3 n ≤ cap 4 n ∧ cap 4 n ≤ cap 5 n ∧ cap 5 n ≤ cap 6 n at hn'
  have : g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 := by omega
  have ht' : h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> rcases ht' with rfl|rfl|rfl|rfl <;> omega

theorem cap_base {n e : ℕ} (h₁ : e ≤ tri n) (h₂ : 10 * e ≤ n * (n+8)) :
    e ≤ cap 3 n := by
  by_cases hn : 20 ≤ n
  · have : 8*e < n*(n+6) := by nlinarith
    simp only [cap, if_pos hn]
    omega
  · simp only [cap, if_neg hn, le_refl, if_true]
    exact le_min h₁ (by omega)

theorem cap_lt {u n : ℕ} (hl : 3 ≤ u) (hu : u ≤ 6) (hn : 14 ≤ n) :
    8 * cap u n < n * (n+6) := by
  have hh := cap_up (n := n) hl hu le_rfl
  suffices 8 * cap 6 n < n * (n+6) by omega
  by_cases he : 20 ≤ n
  · simp only [cap, if_pos he]
    have : 0 < n*(n+6) := Nat.mul_pos (by omega) (by omega)
    omega
  · have ht : ∀ i : Fin 20, 14 ≤ i.val → 8 * cap 6 i < i.val * (i.val+6) := by decide +kernel
    exact ht ⟨n, by omega⟩ hn

abbrev law (u a : ℕ) : Prop :=
  let D := cap u a
  let E := if u = 6 then cap 3 a else D
  let C := cap u (u+a)
  (u = 6 → 9 + a + D ≤ C) ∧
  (tri u - (u-2) + a + E ≤ C) ∧
  ∀ j ∈ range (a+1), tri u + j + min E (tri a - tri j) ≤ C

set_option maxHeartbeats 3000000 in
theorem laws {u a : ℕ} (h₄ : 4 ≤ u) (h₆ : u ≤ 6) (ha : u+a < 20) : law u a := by
  have t₄ : ∀ i : Fin 16, law 4 i := by decide +kernel
  have t₅ : ∀ i : Fin 15, law 5 i := by decide +kernel
  have t₆ : ∀ i : Fin 14, law 6 i := by decide +kernel
  rcases show u = 4 ∨ u = 5 ∨ u = 6 by omega with rfl|rfl|rfl
  · exact t₄ ⟨a, by omega⟩
  · exact t₅ ⟨a, by omega⟩
  · exact t₆ ⟨a, by omega⟩

theorem cap_step {u a c d e : ℕ} (h₄ : 4 ≤ u) (h₆ : u ≤ 6)
    (hd : d ≤ tri u) (hc : c ≤ a) (he : e ≤ cap u a)
    (htri : u = 6 → 10 ≤ d → e ≤ cap 3 a)
    (hind : tri u + 3 ≤ d + u → e + tri c ≤ tri a) :
    d + e + c ≤ cap u (u+a) := by
  by_cases hbig : 20 ≤ u+a
  · have ht := cap_lt (by omega : 3 ≤ u) h₆ (by omega : 14 ≤ a)
    have he' : 8*e < a*(a+6) := by omega
    simp only [cap, if_pos hbig]
    rcases show u = 4 ∨ u = 5 ∨ u = 6 by omega with rfl|rfl|rfl
    · rw [show tri 4 = 6 from rfl] at hd hind
      by_cases hmax : d = 6 ∧ c = a
      · have hh := hind (by omega)
        rw [hmax.2] at hh
        have hh' : 8*(d+e+c) < (4+a)*(4+a+6) := by nlinarith
        omega
      have hm : d + c ≤ 5+a := by omega
      have hh' : 8*(d+e+c) < (4+a)*(4+a+6) := by nlinarith
      omega
    · rw [show tri 5 = 10 from rfl] at hd
      have hh' : 8*(d+e+c) < (5+a)*(5+a+6) := by nlinarith
      omega
    · rw [show tri 6 = 15 from rfl] at hd
      have hh' : 8*(d+e+c) < (6+a)*(6+a+6) := by nlinarith
      omega
  have hl := laws h₄ h₆ (by omega : u+a < 20)
  by_cases hex : u = 6 ∧ d ≤ 9
  · have := hl.1 hex.1
    omega
  let E := if u = 6 then cap 3 a else cap u a
  have hE : e ≤ E := by
    unfold E
    split
    · next hu => exact htri hu (by omega)
    · exact he
  by_cases hh : tri u + 3 ≤ d + u
  · have hm : tri u + c + min E (tri a - tri c) ≤ cap u (u+a) :=
      hl.2.2 c (mem_range.mpr (by omega))
    have := hind hh
    omega
  have hm : tri u - (u-2) + a + E ≤ cap u (u+a) := hl.2.1
  omega

theorem target {n r : ℕ} (hr : r + 1 ≤ n) (hn : n + 2 ≤ 2*r) :
    n*(n+6) ≤ 8*(tri r + n - r + 1) := by
  have ht := tri_twice r
  have h : tri r + n - r + r = tri r + n := by omega
  have hq : 2*r+n-4+4 = 2*r+n := by omega
  nlinarith only [ht, h, Nat.mul_le_mul_right (2*r+n-4) hn,
    congrArg (fun a => a*(n+2)) hq, congrArg (fun a => a*(2*r)) hq]

set_option maxHeartbeats 3000000 in
theorem cap_goal {n r u : ℕ} (hr : r + 1 ≤ n) (hn : n + 2 ≤ 2*r)
    (h₄ : 4 ≤ u) (h₆ : u ≤ 6) (hs : u+2 ≤ r) :
    cap u n < tri r + n - r + 1 := by
  by_cases hb : 14 ≤ n
  · have := cap_lt (by omega : 3 ≤ u) h₆ hb
    have := target hr hn
    omega
  have hc : ∀ v r : Fin 14, r.val + 1 ≤ v.val → v.val + 2 ≤ 2*r.val → 6 ≤ r.val →
      cap (min 6 (r.val-2)) v.val < tri r.val + v.val - r.val + 1 := by decide +kernel
  have hm := cap_up (n := n) (by omega : 3 ≤ u) (by omega : u ≤ min 6 (r-2)) (by omega)
  exact hm.trans_lt (hc ⟨n,by omega⟩ ⟨r,by omega⟩ hr hn (by change 6 ≤ r; omega))

end Stars614

/-! ## The small-block recurrence and the two largest orders -/

namespace Stars614
variable {V : Type} [DecidableEq V] {X : Finset (Sym2 V)} {S U : Finset V}

theorem expand (X : Finset (Sym2 V)) (h : U ⊆ S) :
    ec X S = ec X U + ec X (S \ U) + cut X (S \ U) U := by
  have h' := ec_union X (show Disjoint (S \ U) U from disjoint_sdiff_self_left)
  rw [sdiff_union_of_subset h, add_comm (ec X (S \ U))] at h'
  exact h'

theorem NoFour.cap (hf : NoFour X S) : ec X S ≤ Stars614.cap 3 #S :=
  cap_base (ec_cap X S) hf.bound3

theorem short_blocks (S : Finset V) (X : Finset (Sym2 V)) :
    ∀ h : ℕ, 3 ≤ h → h ≤ 6 → (∀ T ⊆ S, Rich X T → #T ≤ h) → ec X S ≤ cap h #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro h hl hh hb
    obtain ⟨U, hu⟩ := exists_largest X S
    by_cases hn : #U < 4
    · have hf := no_four_of_small (X := X) (S := S)
        (fun T ht hr => (hu.bound _ ht hr).trans (by omega))
      exact hf.cap.trans (cap_up le_rfl hl hh)
    have ht := hb _ hu.sub hu.rich
    have he := ih (S \ U) (Finset.sdiff_ssubset hu.sub (card_pos.mp (by omega)))
      #U (by omega) (by omega) (fun T ht hr => hu.bound T (ht.trans sdiff_subset) hr)
    have htri (h6 : #U = 6) (h10 : 10 ≤ ec X U) : ec X (S \ U) ≤ cap 3 #(S \ U) :=
      (hu.no_four_triangle h6.ge (triangle_six h6 h10)).cap
    have hstep := cap_step (u := #U) (by omega) (by omega) (ec_cap X U)
      hu.attachments he htri (fun hd => hu.no_links (by omega) (Or.inl hd))
    rw [add_comm #U, card_sdiff_add_card_eq_card hu.sub, ← expand X hu.sub] at hstep
    exact hstep.trans (cap_up (by omega) ht hh)

theorem no_support {k : ℕ} (h : Good X k) (hs : #S = k+2) : ¬ Supported X S := by
  intro ht
  obtain ⟨v, hv, hn⟩ := h S hs
  have := ht v hv
  omega

theorem no_union {k : ℕ} (hg : Good X k) (h : Rich X U)
    (hd : Disjoint U S) (hl : #S + 4 ≤ k+2) (hu : k+2 ≤ #S + #U) : ¬Supported X S := by
  intro hs
  obtain ⟨A, ha, hc, ht⟩ := h.2 (k+2-#S) (by omega) (by omega)
  have he := card_union_of_disjoint (Disjoint.mono_left ha hd)
  exact no_support hg (show #(A ∪ S) = k+2 by omega) (ht.union hs)

theorem Largest.weak_case (h : Largest X S U) {k : ℕ} (hg : Good X k)
    (h₄ : 4 ≤ #U) (he : k+1 = #U+1) (hs : #S+2 ≤ 2*(k+1)) :
    ec X S < tri (k+1) + #S - (k+1) + 1 := by
  have hn : ec X (S \ U) + tri (cut X (S \ U) U) ≤ tri #(S \ U) :=
    h.no_links h₄ (Or.inr (fun Z _ hz => no_support hg (by omega)))
  have ht : Thin X (S \ U) (#U-2) := by
    intro W hw hp hw' hsup
    have h3 := hsup.size hp
    have hd : Disjoint U W := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp (hw hb)).2 ha
    exact no_union hg h.rich hd (by omega) (by omega) hsup
  have hc := card_sdiff_add_card_eq_card h.sub
  have hlim : #(S \ U) ≤ #U := by omega
  have hb := ec_cap X U
  have hm := tri_up hlim
  have hcut := h.attachments
  have hstep := tri_step #U
  have hc' : tri (k+1) = #U + tri #U := by rw [he, tri_step]
  have hn' : cut X (S \ U) U ≤ tri (cut X (S \ U) U) + 1 := by
    have hh := tri_twice (cut X (S \ U) U)
    by_cases hc'' : cut X (S \ U) U ≤ 1
    · omega
    nlinarith
  rw [expand X h.sub]
  by_cases hu : #U = 4
  · rw [hu, show tri 4 = 6 from rfl] at hm
    by_cases ha : #(S \ U) = 4
    · omega
    have h3 : #(S \ U) ≤ 3 := by omega
    have htri : tri #(S \ U) ≤ #(S \ U) := by nlinarith [tri_twice #(S \ U)]
    omega
  have hu5 : 5 ≤ #U := by omega
  have bound : ec X (S \ U) ≤ #U + 1 := by
    by_cases hh : #U-2 ≤ #(S \ U)
    · have ha := ht.average (by omega) hh
      have he' : #(S \ U)^2 + #U ≤ #U^2 + #(S \ U) := by
        nlinarith
      by_contra! hbad
      have hmul := Nat.mul_le_mul_left (#U-2) (show #U+2 ≤ ec X (S \ U) by omega)
      have hid : #U-2+2 = #U := by omega
      nlinarith [congrArg (fun z => z * (#U+2)) hid]
    · have hh' := ht.weak (by omega) (by omega)
      omega
  by_contra! hbad
  have hc1 : #(S \ U) ≤ cut X (S \ U) U + 1 := by omega
  have hi := tri_up hc1
  rw [tri_step] at hi
  by_cases hh : cut X (S \ U) U = #(S \ U)
  · rw [hh] at hn
    omega
  omega

theorem Largest.full_case (h : Largest X S U) {k : ℕ} (hg : Good X k)
    (h₄ : 4 ≤ #U) (he : k+1 = #U) (hs : #S+2 ≤ 2*(k+1)) :
    ec X S < tri (k+1) + #S - (k+1) + 1 := by
  have hc := card_sdiff_add_card_eq_card h.sub
  have ht : Thin X (S \ U) (#U-3) := by
    intro W hw hp hl
    exact h.no_small (l := 4) le_rfl h.rich.2 hw hp (by omega)
  have hb : ec X (S \ U) ≤ #(S \ U) := by
    by_cases hu : #U = 4
    · have hle : #(S \ U) ≤ 2 := by omega
      have htc := tri_twice #(S \ U)
      have := ec_cap X (S \ U)
      nlinarith
    · exact ht.weak (by omega) (by omega)
  have h₁ := h.attachments
  have h₂ := ec_cap X U
  rw [expand X h.sub, he]
  by_contra! hbad
  obtain ⟨W, hw, hW⟩ := shrink
    (show #(S \ U) < ec X (S \ U) + cut X (S \ U) U by omega)
  have ho := fun v (hv : v ∈ W) => h.outer v (hw hv)
  have h₂' := hW.size ho
  have hd : Disjoint U W := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp (hw hb)).2 ha
  have hle := card_le_card hw
  obtain ⟨P, hp, hf, hpw⟩ := hW.fill hd ho (by omega) (q := k+2-#W) (by omega) (by omega)
  have heq := card_union_of_disjoint (Disjoint.mono_left hp hd)
  exact no_support hg (show #(P ∪ W) = k+2 by omega) hpw

end Stars614

/-! ## The upper bound throughout the conjectured range -/


namespace Stars614

variable {V : Type} [DecidableEq V] {X : Finset (Sym2 V)} {S U : Finset V}

theorem Thin.padded {t a : ℕ} (ht : Thin X S t) (hl : 2 ≤ t) (ha : t ≤ a)
    (hs : #S ≤ a) : t * ec X S + a ≤ a^2 := by
  by_cases hh : t ≤ #S
  · have h := ht.average hl hh
    nlinarith
  have hc := ht.weak hl (by omega)
  have hle : ec X S + 1 ≤ a := by omega
  nlinarith [Nat.mul_le_mul ha hle]

theorem exterior_gap {u x a e : ℕ} (hu : 7 ≤ u) (hx : 2 ≤ x)
    (ha : a+2 ≤ u+2*x) (hl : x*(2*u+x)+2 ≤ 2*e+3*x)
    (hc : 18*e ≤ a*(a+24))
    (hd : x+3 ≤ u → ∀ t b, t+3 = u+x → b+2 = u+2*x → t*e + b ≤ b^2) : False := by
  by_cases h : x+3 ≤ u
  · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hu
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hx
    have hm := hd h (6+y+z) (9+y+2*z) (by omega) (by omega)
    have he := Nat.mul_le_mul_left (6+y+z) hl
    have hp := Nat.zero_le (18*y + 50*z + 2*y^2 + 23*y*z + 13*z^2 +
      2*y^2*z + 3*y*z^2 + z^3)
    nlinarith only [hp, he, hm]
  have hle : a ≤ 3*x := by omega
  have hh : a*(a+24) ≤ 3*x*(3*x+24) := Nat.mul_le_mul hle (by omega)
  nlinarith [Nat.mul_le_mul_left x hu]

theorem Largest.large_case (h : Largest X S U) {k x : ℕ} (hg : Good X k)
    (hu : 7 ≤ #U) (hx : 2 ≤ x) (he : k+1 = #U+x) (hs : #S+2 ≤ 2*(k+1)) :
    ec X S < tri (k+1) + #S - (k+1) + 1 := by
  have ha := card_sdiff_add_card_eq_card h.sub
  have hb := h.attachments
  have hc := ec_cap X U
  rw [expand X h.sub]
  by_contra! hbad
  have hl : x*(2*#U+x)+2 ≤ 2*ec X (S \ U)+3*x := by
    have hle : tri (k+1) + #S + 1 ≤ ec X U + ec X (S \ U) + cut X (S \ U) U + (k+1) :=
      by omega
    nlinarith [tri_twice (k+1), tri_twice #U, congrArg (· ^ 2) he]
  apply exterior_gap hu hx (by omega : #(S \ U)+2 ≤ #U+2*x) hl (h.no_four hu).bound5
  intro hxs t b ht hb'
  have thin : Thin X (S \ U) t := by
    intro W hw hp hl'
    by_cases hsmall : #W + 4 ≤ #U + 1
    · exact h.no_small (l := 4) le_rfl h.rich.2 hw hp (by omega)
    have hd : Disjoint U W := disjoint_left.mpr fun _ ha he => (mem_sdiff.mp (hw he)).2 ha
    exact no_union hg h.rich hd (by omega) (by omega)
  exact thin.padded (by omega) (by omega) (by omega)

theorem upper_complement {k : ℕ} (hg : Good X k) (hlo : k+2 ≤ #S) (hhi : #S ≤ 2*k) :
    ec X S ≤ tri (k+1) + #S - (k+1) := by
  obtain ⟨U, h⟩ := exists_largest X S
  have hr : #U ≤ k+1 := by
    by_contra! hn
    obtain ⟨T, _, ht, hs⟩ := h.rich.2 (k+2) (by omega) (by omega)
    exact no_support hg ht hs
  by_cases h₄ : 4 ≤ #U
  · by_cases he : k+1 = #U
    · exact Nat.le_of_lt_succ (h.full_case hg h₄ he (by omega))
    by_cases h₁ : k+1 = #U+1
    · exact Nat.le_of_lt_succ (h.weak_case hg h₄ h₁ (by omega))
    by_cases h₆ : #U ≤ 6
    · have hc := short_blocks S X #U (by omega) h₆ h.bound
      have hd := cap_goal (n := #S) (r := k+1) (by omega) (by omega) h₄ h₆ (by omega)
      omega
    let x := k+1-#U
    exact Nat.le_of_lt_succ (h.large_case (x := x) hg (by omega)
      (by unfold x; omega) (by unfold x; omega) (by omega))
  have hc := (no_four_of_small (X := X) (S := S)
    (fun T ht hr => (h.bound T ht hr).trans (by omega))).bound3
  have hn := target (n := #S) (r := k+1) (by omega) (by omega)
  have hp : 4 ≤ #S := by omega
  nlinarith

end Stars614

/-! ## Encoding the edge condition on finite vertex sets -/

namespace Stars614

variable {V : Type} [DecidableEq V] [Fintype V]

def rim (U : Finset V) := pairs univ \ pairs U

variable {n k : ℕ} {S : Finset (Fin n)}

def spokes (X : Finset (Sym2 (Fin n))) (S : Finset (Fin n)) (v : Fin n) :=
  (S.erase v).filter fun w => s(v, w) ∈ X

theorem split_degree (X : Finset (Sym2 (Fin n))) (hs : #S = k+2) {v : Fin n} (hv : v ∈ S) :
    k ≤ #(spokes X S v) ↔ #(holes X S v) ≤ 1 := by
  have hs' : #(spokes X S v) + #(holes X S v) = #(S.erase v) :=
    card_filter_add_card_filter_not _
  rw [card_erase_of_mem hv] at hs'
  omega

def costs (n k : ℕ) : Set ℕ :=
  {m | ∃ X : Finset (Sym2 (Fin n)), X ⊆ pairs univ ∧ #X = m ∧ Good X k}

end Stars614

/-! ## Construction attaining the join bound -/

namespace Stars614

variable {n k : ℕ}

def joinSize (n k : ℕ) : ℕ :=
  let s := n - (k+1)
  s*k + tri s

theorem join_arith (h : k+1 ≤ n) :
    tri n = tri (k+1) + (n-(k+1)) + joinSize n k := by
  let s := n - (k+1)
  have hn : s+(k+1) = n := Nat.sub_add_cancel h
  change tri n = tri (k+1) + s + (s*k + tri s)
  nlinarith only [tri_twice n, tri_twice (k+1), tri_twice s, congrArg (· ^ 2) hn, hn]

theorem join_witness (hl : k+2 ≤ n) : joinSize n k ∈ costs n k := by
  let V := (univ : Finset (Fin n))
  have hv : #V = n := by simp [V]
  obtain ⟨U, hu, hc⟩ := exists_subset_card_eq (show k+1 ≤ #V by omega)
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < #U by omega)
  let J := (V \ U).image (fun v => s(v,w))
  have hj : J ⊆ rim U := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := mem_image.mp he
    have hn := (mem_sdiff.mp hv).2
    have hne : v ≠ w := fun he => hn (he.symm ▸ hw)
    exact mem_sdiff.mpr ⟨mem_pairs.mpr ⟨mem_univ _, mem_univ _, hne⟩,
      fun hh => hn (mem_pairs.mp hh).1⟩
  refine ⟨rim U \ J, sdiff_subset.trans sdiff_subset, ?_, ?_⟩
  · have hcard : #J = n - (k+1) := by
      rw [show J = (V \ U).image (fun v => s(v,w)) from rfl,
        card_image_of_injective _
          (show Function.Injective (fun v => s(v,w)) from fun _ _ h => Sym2.congr_left.mp h),
        card_sdiff_of_subset hu, hc, hv]
    have hr : #(rim U) = tri n - tri (k+1) := by
      rw [rim, card_sdiff_of_subset (pairs_mono hu), pair_count, pair_count, hc]
      simp [V]
    rw [card_sdiff_of_subset hj, hcard, hr]
    have := join_arith (show k+1 ≤ n by omega)
    omega
  · intro S hs
    have hn : ¬S ⊆ U := fun ha => by have := card_le_card ha; omega
    obtain ⟨v, hv, hv'⟩ := not_subset.mp hn
    refine ⟨v, hv, ?_⟩
    have hsub : holes (rim U \ J) S v ⊆ {w} := by
      intro x hx
      obtain ⟨_, hne, ha⟩ := (mem_holes _).mp hx
      have hp : s(v,x) ∈ rim U := mem_sdiff.mpr
        ⟨mem_pairs.mpr ⟨mem_univ _, mem_univ _, hne.symm⟩, fun h => hv' (mem_pairs.mp h).1⟩
      have hn' : s(v,x) ∈ J := by
        by_contra hj
        exact ha (mem_sdiff.mpr ⟨hp,hj⟩)
      obtain ⟨y, _, he⟩ := mem_image.mp hn'
      rcases Sym2.eq_iff.mp he with he | he
      · exact mem_singleton.mpr he.2.symm
      · exact False.elim (hv' (he.2 ▸ hw))
    simpa using card_le_card hsub

theorem join_exact (hl : k+2 ≤ n) (hh : n ≤ 2*k) : IsLeast (costs n k) (joinSize n k) := by
  refine ⟨join_witness hl, ?_⟩
  rintro m ⟨X, hx, hm, hg⟩
  have hv : #(univ : Finset (Fin n)) = n := by simp
  have he := upper_complement (S := univ) hg (by omega) (by omega)
  have he' := card_sdiff_add_card_eq_card hx
  rw [pair_count, hv] at he'
  rw [ec, hv] at he
  have := join_arith (show k+1 ≤ n by omega)
  omega

end Stars614

/-! ## Equivalence with the simple graph formulation -/

open SimpleGraph
open scoped Classical
namespace Stars614
variable {n k : ℕ}

theorem edges_valid (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] :
    G.edgeFinset ⊆ pairs univ := by
  intro e he
  exact mem_filter.mpr ⟨mem_sym2_iff.mpr (fun _ _ => mem_univ _),
    G.not_isDiag_of_mem_edgeFinset he⟩

theorem realizes {X : Finset (Sym2 (Fin n))} (hx : X ⊆ pairs univ) :
    ∃ G : SimpleGraph (Fin n), G.edgeFinset = X := by
  refine ⟨fromEdgeSet (↑X : Set (Sym2 (Fin n))), ?_⟩
  ext e
  induction e using Sym2.inductionOn with
  | _ v w =>
    simp only [mem_edgeFinset, mem_edgeSet, fromEdgeSet_adj, mem_coe]
    exact ⟨And.left, fun he => ⟨he, (mem_pairs.mp (hx he)).2.2⟩⟩

theorem degree_eq (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : S) :
    (G.induce (S : Set (Fin n))).degree v = #(spokes G.edgeFinset S v) := by
  rw [← card_neighborFinset_eq_degree]
  refine card_bij (fun w _ => w.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro w hw
    rw [mem_neighborFinset, induce_adj] at hw
    have ha : G.Adj v w := hw
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ha.ne.symm, w.property⟩, mem_edgeFinset.mpr ha⟩
  · intro w hw
    obtain ⟨he, ha⟩ := mem_filter.mp hw
    refine ⟨⟨w, (mem_erase.mp he).2⟩, ?_, rfl⟩
    rw [mem_neighborFinset, induce_adj]
    exact mem_edgeFinset.mp ha

theorem graph_good (G : SimpleGraph (Fin n)) :
    Good G.edgeFinset k ↔ ∀ S : Finset (Fin n), #S = k+2 →
      ∃ v : S, k ≤ (G.induce (S : Set (Fin n))).degree v := by
  constructor
  · intro h S hs
    obtain ⟨v, hv, hd⟩ := h S hs
    refine ⟨⟨v, hv⟩, ?_⟩
    rw [degree_eq]
    exact (split_degree _ hs hv).mpr hd
  · intro h S hs
    obtain ⟨v, hv⟩ := h S hs
    rw [degree_eq] at hv
    exact ⟨v, v.property, (split_degree _ hs v.property).mp hv⟩

theorem graph_costs (n k : ℕ) :
    {m : ℕ | ∃ G : SimpleGraph (Fin n), #G.edgeFinset = m ∧
      ∀ S : Finset (Fin n), #S = k+2 →
        ∃ v : S, k ≤ (G.induce (S : Set (Fin n))).degree v} = costs n k := by
  ext m
  constructor
  · rintro ⟨G, hm, hg⟩
    exact ⟨G.edgeFinset, edges_valid G, hm, (graph_good G).mpr hg⟩
  · rintro ⟨X, hx, hm, hg⟩
    obtain ⟨G, rfl⟩ := realizes hx
    exact ⟨G, hm, (graph_good G).mp hg⟩

end Stars614

/-! ## The exact join formula -/

open SimpleGraph
open scoped Classical

/-- The join formula throughout the j = 2 range of the Erdős–Reid–Schelp–Staton
question. -/
theorem Stars614.join_formula {n k : ℕ} (hl : k+2 ≤ n) (hu : n ≤ 2*k) :
    IsLeast {m : ℕ | ∃ G : SimpleGraph (Fin n), G.edgeFinset.card = m ∧
      ∀ S : Finset (Fin n), S.card = k+2 →
        ∃ v : S, k ≤ (G.induce (S : Set (Fin n))).degree v}
      ((n-(k+1))*k + (n-(k+1)).choose 2) := by
  rw [Stars614.graph_costs]
  exact Stars614.join_exact hl hu

/-! ## Stability excludes blocks of order below k-1 -/

namespace Stars614
variable {V : Type} [DecidableEq V] {X : Finset (Sym2 V)} {S U : Finset V}

/-- Strictly inside the proposed sharp radius, written in the complement. -/
def Close (X : Finset (Sym2 V)) (S : Finset V) (r : ℕ) :=
  tri r + #S + 4 ≤ ec X S + 2*r

theorem Largest.seven {r : ℕ} (h : Largest X S U) (hc : Close X S r)
    (hr : 33 ≤ r) (hs : #S+2 ≤ 2*r) : 7 ≤ #U := by
  by_contra! hu
  have cn (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hn : x ≠ y) :
      #(common X S x y) ≤ 4 := by
    by_contra! hbig
    obtain ⟨W, hw, hW, hs'⟩ := rich_seven hx hy hn hbig
    have := h.bound W hw hs'
    omega
  have hz (d : ℕ) : 32*d ≤ d^2 + 256 := by
    zify
    nlinarith [sq_nonneg ((d : ℤ) - 16)]
  have hh := sum_le_sum (s := S) (fun v _ => hz #(holes X S v))
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at hh
  have ht := second_moment cn
  rw [show ∑ v ∈ S, #(holes X S v) = 2 * ec X S from twice_ec X S] at hh ht
  have hb : 62 * ec X S ≤ #S * (4 * #S + 256) := by nlinarith only [hh, ht]
  unfold Close at hc
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hr
  have hm : #S*(4*#S+194) ≤ (64+2*y)*(450+8*y) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith only [hm, hb, hc, tri_twice (33+y), Nat.zero_le (15*y^2+479*y)]

theorem far_gap {u x a e : ℕ} (hu : 7 ≤ u) (hx : 3 ≤ x) (hr : 33 ≤ u+x)
    (ha : a+2 ≤ u+2*x) (hl : x*(2*u+x)+8 ≤ 2*e+5*x+2*u)
    (hc : 18*e ≤ a*(a+24))
    (hd : x+3 ≤ u → ∀ t b, t+3 = u+x → b+2 = u+2*x → t*e + b ≤ b^2) : False := by
  by_cases h : x+3 ≤ u
  · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (show 8 ≤ u by omega)
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hx
    have hm := hd h (8+y+z) (12+y+2*z) (by omega) (by omega)
    have he := Nat.mul_le_mul_left (8+y+z) hl
    have hp := Nat.zero_le (20*y + 78*z + 2*y^2 + 29*y*z + 17*z^2 +
      2*y^2*z + 3*y*z^2 + z^3)
    nlinarith only [hp, he, hm]
  have hle : a ≤ 3*x := by omega
  have hh : a*(a+24) ≤ 3*x*(3*x+24) := Nat.mul_le_mul hle (by omega)
  have hp : 15 ≤ x := by omega
  nlinarith [Nat.mul_le_mul (show 1 ≤ x by omega) hu]

theorem Largest.near_order (h : Largest X S U) {k x : ℕ} (hg : Good X k)
    (hcl : Close X S (k+1)) (hk : 32 ≤ k) (he : k+1 = #U+x) (hs : #S ≤ 2*k) :
    x ≤ 2 := by
  have hu := h.seven hcl (by omega) (by omega)
  have ha := card_sdiff_add_card_eq_card h.sub
  have hb := h.attachments
  have hc := ec_cap X U
  unfold Close at hcl
  rw [expand X h.sub] at hcl
  by_contra! hx
  have hl : x*(2*#U+x)+8 ≤ 2*ec X (S \ U)+5*x+2*#U := by
    nlinarith [tri_twice (k+1), tri_twice #U, congrArg (· ^ 2) he]
  apply far_gap hu hx (by omega) (by omega : #(S \ U)+2 ≤ #U+2*x) hl (h.no_four hu).bound5
  intro hxs t b ht hb'
  have thin : Thin X (S \ U) t := by
    intro W hw hp hl'
    by_cases hsmall : #W + 4 ≤ #U + 1
    · exact h.no_small (l := 4) le_rfl h.rich.2 hw hp (by omega)
    have hd : Disjoint U W := disjoint_left.mpr fun _ ha he => (mem_sdiff.mp (hw he)).2 ha
    exact no_union hg h.rich hd (by omega) (by omega)
  exact thin.padded (by omega) (by omega) (by omega)

end Stars614

/-! ## Stability forces a block of order k+1 -/

namespace Stars614
variable {V : Type} [DecidableEq V] {X : Finset (Sym2 V)} {S U A B : Finset V} {k : ℕ}

theorem no_two_attached (hg : Good X k) (hu : Supported X U)
    (hu' : #U + 1 = k) (hd : Disjoint U A) (v) (hv : v ∈ A) :
    #(holes X (attached X A U) v) ≤ 1 := by
  by_contra! hbig
  obtain ⟨D, hD, hm⟩ := exists_subset_card_eq (n := 2) hbig
  have hs : D ⊆ attached X A U := hD.trans (holes_sub _ _ _)
  have hn : v ∉ D := fun h => ((mem_holes X).mp (hD h)).2.1 rfl
  have hw := insert_subset hv (hs.trans (filter_subset _ _))
  have he := card_union_of_disjoint (Disjoint.mono_right hw hd)
  rw [card_insert_of_notMem hn] at he
  apply no_support hg (show #(U ∪ insert v D) = k+2 by omega)
  apply supports_both hu (Disjoint.mono_right hw hd)
  intro w h
  rcases mem_insert.mp h with rfl | h
  · have hq : D ⊆ holes X (insert w D) w :=
      fun x hx => (mem_holes X).mpr ⟨mem_insert_of_mem hx, ((mem_holes X).mp (hD hx)).2⟩
    have := card_le_card hq
    omega
  · have he' := (mem_filter.mp (hs h)).2
    have hp : 0 < #(holes X (insert v D) w) :=
      card_pos.mpr ⟨v,flip (mem_insert_self _ _) (hD h)⟩
    omega

theorem almost_all_bound (ha : B ⊆ A) (hc : #A ≤ #B+3)
    (ho : ∀ v ∈ A, #(holes X B v) ≤ 1) : 2 * ec X A ≤ #B + 12 := by
  have h₁ := cut_card (S := B) (fun v hv => ho v (ha hv))
  rw [twice_ec] at h₁
  have h₂ := cut_card (S := A \ B) (fun v hv => ho v (mem_sdiff.mp hv).1)
  have h₃ := card_sdiff_add_card_eq_card ha
  have h₄ := (ec_cap X (A \ B)).trans (tri_up (show #(A \ B) ≤ 3 by omega))
  rw [show tri 3 = 3 from rfl] at h₄
  rw [expand X ha]
  omega

theorem Largest.order_two (h : Largest X S U) (hg : Good X k) (hc : Close X S (k+1))
    (hk : 32 ≤ k) (hs : #S ≤ 2*k) (he : #U+1 = k) : False := by
  have ha := card_sdiff_add_card_eq_card h.sub
  have ht : Thin X (S \ U) (#U-1) := by
    intro W hw hp hl hW
    have h3 := hW.size hp
    have hd : Disjoint U W := disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp (hw h₂)).2 h₁
    exact no_union hg h.rich hd (by omega) (by omega) hW
  have emax : ec X (S \ U) ≤ #U+4 := by
    have hp := ht.padded (a := #U+2) (by omega) (by omega) (by omega)
    by_contra! hbad
    have hm := Nat.mul_le_mul_left (#U-1) (show #U+5 ≤ ec X (S \ U) by omega)
    have he' : #U-1+1 = #U := by omega
    nlinarith [congrArg (fun z => z*(#U+5)) he']
  have hb := ec_cap X U
  have ho := h.attachments
  have e' : k+1 = #U+1+1 := by omega
  unfold Close at hc
  rw [expand X h.sub, e', tri_step, tri_step] at hc
  have heq := attached_card h.outer
  have hd : Disjoint U (S \ U) := disjoint_sdiff_self_right
  have hlim := almost_all_bound (show attached X (S \ U) U ⊆ S \ U from filter_subset _ _)
    (by omega) (no_two_attached hg h.rich.full he hd)
  omega

theorem Largest.no_excess (h : Largest X S U) (hg : Good X k)
    (hf : tri #U + 3 ≤ ec X U + #U) (hr : k ≤ #U)
    (hx : A ⊆ S \ U) (ha : #A + 3 ≤ k+2) : ec X A + cut X A U ≤ #A := by
  by_contra! hb
  obtain ⟨W, hw, hW⟩ := shrink hb
  have ho := fun v (hv : v ∈ W) => h.outer v (hx (hw hv))
  have hw2 := hW.size ho
  have hd : Disjoint U W := disjoint_left.mpr fun _ hv hv' => (mem_sdiff.mp (hx (hw hv'))).2 hv
  have hle := card_le_card hw
  obtain ⟨P, hp, hc, hpw⟩ := hW.fill hd ho hf (q := k+2-#W) (by omega) (by omega)
  have heq := card_union_of_disjoint (Disjoint.mono_left hp hd)
  exact no_support hg (show #(P ∪ W) = k+2 by omega) hpw

theorem erase_bound (ha : 5 ≤ #A)
    (h : ∀ v ∈ A, ec X (A.erase v) + cut X (A.erase v) U ≤ #(A.erase v)) :
    ec X A + cut X A U ≤ #A + 1 := by
  by_contra! hb
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show #A+2 ≤ ec X A + cut X A U by omega)
  have hdg (v) (hv : v ∈ A) : 3 + d ≤ #(holes X A v) + #(holes X U v) := by
    have h₁ := h v hv
    have h₂ := ec_erase X hv
    have h₃ := cut_erase X U hv
    rw [card_erase_of_mem hv] at h₁
    omega
  have hm := sum_le_sum hdg
  rw [sum_const, smul_eq_mul, sum_add_distrib] at hm
  change #A * (3 + d) ≤ cut X A A + cut X A U at hm
  rw [twice_ec] at hm
  nlinarith [Nat.mul_le_mul_right d ha]

theorem Largest.order_one (h : Largest X S U) (hg : Good X k) (hc : Close X S (k+1))
    (hk : 32 ≤ k) (hs : #S ≤ 2*k) (he : #U = k) : False := by
  have ha := card_sdiff_add_card_eq_card h.sub
  have hb := ec_cap X U
  have ho := h.attachments
  unfold Close at hc
  rw [expand X h.sub, ← he, tri_step] at hc
  by_cases hf : tri #U + 3 ≤ ec X U + #U
  · by_cases h₁ : #(S \ U) + 1 ≤ #U
    · have hh := h.no_excess hg hf he.ge (A := S \ U) Subset.rfl (by omega)
      omega
    have hh := erase_bound (A := S \ U) (X := X) (U := U) (by omega) (by
      intro v hv
      apply h.no_excess hg hf he.ge (erase_subset _ _)
      rw [card_erase_of_mem hv]
      omega)
    omega
  have ht : Thin X (S \ U) (#U-2) := by
    intro W hw hp hl hW
    have h3 := hW.size hp
    have hd : Disjoint U W := disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp (hw h₂)).2 h₁
    exact no_union hg h.rich hd (by omega) (by omega) hW
  have hle : ec X (S \ U) ≤ #U+1 := by
    have hp := ht.padded (a := #U) (by omega) (by omega) (by omega)
    by_contra! hbad
    have hm := Nat.mul_le_mul_left (#U-2) (show #U+2 ≤ ec X (S \ U) by omega)
    have he' : #U-2+2 = #U := by omega
    nlinarith [congrArg (fun z => z*(#U+2)) he']
  have hn := h.no_links (by omega) (Or.inr (fun _ _ ht' => no_support hg (by omega)))
  have hi := tri_up (show #(S \ U) ≤ cut X (S \ U) U + 1 by omega)
  rw [tri_step] at hi
  by_cases h' : cut X (S \ U) U = #(S \ U)
  · rw [h'] at hn
    omega
  omega

theorem Largest.exact_order (h : Largest X S U) (hg : Good X k)
    (hc : Close X S (k+1)) (hk : 32 ≤ k) (hs : #S ≤ 2*k) : #U = k+1 := by
  have hr : #U ≤ k+1 := by
    by_contra! hn
    obtain ⟨T, _, ht, hT⟩ := h.rich.2 (k+2) (by omega) (by omega)
    exact no_support hg ht hT
  have hx := h.near_order (x := k+1-#U) hg hc hk (by omega) hs
  by_contra! hb
  by_cases he : #U = k
  · exact h.order_one hg hc hk hs he
  exact h.order_two hg hc hk hs (by omega)

end Stars614

/-! ## Trimming a block with twice the allowed deficit -/

namespace Stars614
variable {V : Type} [DecidableEq V] {X : Finset (Sym2 V)} {A U B L W : Finset V} {v : V}

/-- A supported set with at most 2u-6 missing edges can be trimmed while
retaining at most two marks, even if some vertices have degree exactly two. -/
def Thick (X : Finset (Sym2 V)) (U : Finset V) := tri #U + 6 ≤ ec X U + 2*#U

theorem cut_split (X : Finset (Sym2 V)) (ha : A ⊆ U) :
    cut X A U = 2 * ec X A + cut X A (U \ A) := by
  conv_lhs => rhs; rw [← union_sdiff_of_subset ha]
  rw [cut_right X A disjoint_sdiff_self_right, twice_ec]

theorem Thick.few (h : Thick X U) (hu : 10 ≤ #U)
    (ha : L ⊆ U) (hl : ∀ w ∈ L, #(holes X U w) ≤ 2) : #L ≤ 2 := by
  by_contra! hb
  obtain ⟨W, hw, hc⟩ := exists_subset_card_eq (n := 3) hb
  have hs := hw.trans ha
  have hh : cut X W U ≤ 6 := by
    calc
      _ ≤ ∑ _ ∈ W, (2 : ℕ) := sum_le_sum fun w h' => hl w (hw h')
      _ = _ := by simp [hc]
  rw [cut_split X hs, cut_comm X disjoint_sdiff_self_right] at hh
  have he := card_sdiff_add_card_eq_card hs
  have hcap := ec_cap X (U \ W)
  have ht : tri #U = tri #(U \ W) + 3 * #(U \ W) + 3 := by
    rw [← he, hc, tri_step, tri_step, tri_step]
    omega
  unfold Thick at h
  rw [expand X hs] at h
  omega

theorem choose_low (hb : B ⊆ U) (hc : #B ≤ 4) (hu : 10 ≤ #U)
    (hf : ec X U + 2*#U ≤ tri #U + 7) :
    ∃ v ∈ U, v ∉ B ∧ #(holes X U v)+3 ≤ #U := by
  by_contra! h
  have he := card_sdiff_add_card_eq_card hb
  have hd : #(U \ B)*(#U-2) ≤ cut X (U \ B) U := by
    calc
      _ = ∑ _ ∈ U \ B, (#U-2) := by simp
      _ ≤ _ := sum_le_sum fun v hv => by
        obtain ⟨hv₁, hv₂⟩ := mem_sdiff.mp hv
        have := h v hv₁ hv₂
        omega
  have hs : cut X (U \ B) U = 2 * ec X (U \ B) + cut X (U \ B) B := by
    have ht := cut_right X (U \ B) (show Disjoint (U \ B) B from disjoint_sdiff_self_left)
    rwa [sdiff_union_of_subset hb, twice_ec] at ht
  have hm := ec_cap X (U \ B)
  have ha := expand X hb
  have hp : tri #B ≤ #B+2 := by nlinarith [tri_twice #B]
  have he' : #U-2+2 = #U := by omega
  nlinarith only [hd, hs, hm, ha, hf, hu, hp, Nat.zero_le (ec X B),
    tri_twice #U, tri_twice #(U \ B), tri_twice #B, he, congrArg (· ^ 2) he,
    congrArg (fun z => #(U \ B) * z) he',congrArg (fun z => #(U \ B) * z) he]

theorem protect_two (hc : #B ≤ 6) (hu : 10 ≤ #U)
    (hl : L ⊆ U) (hl' : #L = 2) (h : ∀ x ∈ L, holes X U x ⊆ B) :
    ∃ v ∈ U, v ∉ B ∧ #(holes X U v)+3 ≤ #U := by
  have hn : ¬ U ⊆ B ∪ L := by
    intro ht
    have := (card_le_card ht).trans (card_union_le _ _)
    omega
  obtain ⟨v,hv,hv'⟩ := not_subset.mp hn
  have hb' : v ∉ B := fun h' => hv' (mem_union_left _ h')
  have hl'' : v ∉ L := fun h' => hv' (mem_union_right _ h')
  have hd : Disjoint (holes X U v) L :=
    disjoint_left.mpr fun x hx hx' => hb' (h x hx' (flip hv hx))
  have hs : holes X U v ∪ L ⊆ U.erase v :=
    union_subset (filter_subset _ _) (subset_erase.mpr ⟨hl,hl''⟩)
  have hm := card_le_card hs
  rw [card_union_of_disjoint hd,card_erase_of_mem hv] at hm
  exact ⟨v,hv,hb',by omega⟩

theorem removable (hs : Supported X U)
    (h : ∀ w ∈ U, #(holes X U w) ≤ 2 → v ∉ holes X U w) :
    Supported X (U.erase v) := by
  intro w hw
  have hw' := (mem_erase.mp hw).2
  have hb := hs w hw'
  have he : holes X (U.erase v) w = (holes X U w).erase v := by
    ext y
    simp only [mem_holes, mem_erase]
    tauto
  rw [he,card_erase_eq_ite]
  split
  · next h' => have := mt (h w hw') (not_not.mpr h'); omega
  · exact hb

theorem Thick.trim (hf : Thick X U) (hs : Supported X U)
    (ha : A ⊆ U) (hc : #A ≤ 2) (hu : 10 ≤ #U) :
    ∃ v ∈ U, v ∉ A ∧ Thick X (U.erase v) ∧ Supported X (U.erase v) := by
  let L := U.filter (fun w => #(holes X U w) ≤ 2)
  have hl : L ⊆ U := filter_subset _ _
  have hh : ∀ w ∈ L, #(holes X U w) ≤ 2 := fun _ hw => (mem_filter.mp hw).2
  have hl2 := hf.few hu hl hh
  let B := A ∪ L.biUnion (holes X U)
  have hb : B ⊆ U := union_subset ha (biUnion_subset.mpr fun _ _ => holes_sub _ _ _)
  have hlim : #B ≤ 2 + #L*2 := by
    have hj := sum_le_sum hh
    rw [sum_const,smul_eq_mul] at hj
    exact (card_union_le _ _).trans (Nat.add_le_add hc (card_biUnion_le.trans hj))
  have ht (w) (hw : w ∈ L) : holes X U w ⊆ B :=
    fun _ hx => mem_union_right _ (mem_biUnion.mpr ⟨w,hw,hx⟩)
  have hex : ∃ v ∈ U, v ∉ B ∧ (tri #U+8 ≤ ec X U+2*#U ∨ #(holes X U v)+3 ≤ #U) := by
    by_cases he : tri #U+8 ≤ ec X U+2*#U
    · have hn : ¬ U ⊆ B := fun h => by have := card_le_card h; omega
      obtain ⟨v,hv,hv'⟩ := not_subset.mp hn
      exact ⟨v,hv,hv',Or.inl he⟩
    have hx : ∃ v ∈ U, v ∉ B ∧ #(holes X U v)+3 ≤ #U := by
      by_cases he' : #L = 2
      · exact protect_two (by omega) hu hl he' ht
      exact choose_low hb (by omega) hu (by omega)
    obtain ⟨v,hv,hv',hd⟩ := hx
    exact ⟨v,hv,hv',Or.inr hd⟩
  obtain ⟨v,hv,hv',hd⟩ := hex
  refine ⟨v,hv,fun h => hv' (mem_union_left _ h), ?_, removable hs ?_⟩
  · have he := card_erase_add_one hv
    have hmax : #(holes X U v) ≤ #(U.erase v) := card_filter_le _ _
    have hm := ec_erase X hv
    have ht' := tri_step #(U.erase v)
    rw [he] at ht'
    unfold Thick at *
    omega
  · exact fun w hw hw' hn => hv' (ht w (mem_filter.mpr ⟨hw,hw'⟩) hn)

theorem Thick.select {q : ℕ} (hf : Thick X U) (hs : Supported X U)
    (ha : A ⊆ U) (hc : #A ≤ 2) (hq : 9 ≤ q) (ht : q ≤ #U) :
    ∃ P, A ⊆ P ∧ P ⊆ U ∧ #P = q ∧ Supported X P := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases eq_or_lt_of_le ht with he | he
    · exact ⟨U, ha, Subset.rfl, he.symm, hs⟩
    obtain ⟨v,hv,hn,hf',hs'⟩ := hf.trim hs ha hc (by omega)
    obtain ⟨P,ha',hp,hP,hsP⟩ := ih (U.erase v) (erase_ssubset hv) hf' hs'
      (subset_erase.mpr ⟨ha,hn⟩) (by rw [card_erase_of_mem hv]; omega)
    exact ⟨P,ha',hp.trans (erase_subset _ _),hP,hsP⟩

end Stars614

/-! ## A counting lemma for three subsets with matching degree parities -/

namespace Stars614

section
variable {α : Type} [DecidableEq α] {L A B C : Finset α}

def delta (A B : Finset α) := (A \ B) ∪ (B \ A)

@[simp] theorem mem_delta {x : α} :
    x ∈ delta A B ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A) := by simp [delta]

theorem delta_sub (ha : A ⊆ L) (hb : B ⊆ L) : delta A B ⊆ L :=
  union_subset (sdiff_subset.trans ha) (sdiff_subset.trans hb)

theorem delta_pos (hn : A ≠ B) : 0 < #(delta A B) := by
  by_contra! hh
  have h := card_eq_zero.mp (Nat.eq_zero_of_le_zero hh)
  apply hn
  ext e
  have he : e ∉ delta A B := h ▸ notMem_empty e
  rw [mem_delta] at he
  tauto

theorem delta_mod (h : #A % 2 = #B % 2) : #(delta A B) % 2 = 0 := by
  have hd : Disjoint (A \ B) (B \ A) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  rw [delta, card_union_of_disjoint hd]
  have h₁ := card_sdiff_add_card_inter A B
  have h₂ := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at h₂
  omega

theorem delta_bound (ha : A ⊆ L) (hb : B ⊆ L) (hc : C ⊆ L) :
    #(delta A B) + #(delta A C) + #(delta B C) ≤ 2*#L := by
  have he (D : Finset α) (hs : D ⊆ L) :
      #D = ∑ x ∈ L, if x ∈ D then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext x
    exact ⟨fun h => mem_filter.mpr ⟨hs h,h⟩, fun h => (mem_filter.mp h).2⟩
  rw [he _ (delta_sub ha hb), he _ (delta_sub ha hc), he _ (delta_sub hb hc),
    ← sum_add_distrib, ← sum_add_distrib]
  calc
    _ ≤ ∑ _ ∈ L, (2 : ℕ) := by
      apply sum_le_sum
      intro e _
      by_cases a : e ∈ A <;> by_cases b : e ∈ B <;> by_cases c : e ∈ C <;> simp [a,b,c]
    _ = _ := by simp [Nat.mul_comm]

theorem delta_inter (A B P : Finset α) :
    delta (A ∩ P) (B ∩ P) = delta A B ∩ P := by
  ext x
  simp only [mem_inter, mem_delta]
  tauto

theorem three_same (P : Finset α) {β : Type} [DecidableEq β] (S : Finset β)
    (h : #L = #S+2) (f : Finset α → Finset β) (hf : ∀ A, f A ⊆ S) :
    ∃ A ⊆ L, ∃ B ⊆ L, A ≠ B ∧ f A = f B ∧ 3 * (#(delta A B) + #(delta A B ∩ P)) ≤ 2 * (#L + #(L ∩ P)) := by
  have hb : #S.powerset * 2 < #L.powerset := by
    rw [card_powerset,card_powerset,h,pow_add]
    have := pow_pos (show (0 : ℕ) < 2 by omega) #S
    omega
  obtain ⟨y,_,hm⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := f) (fun a _ => mem_powerset.mpr (hf a)) hb
  obtain ⟨A,hA,B,hB,C,hC,nab,nac,nbc⟩ := two_lt_card.mp hm
  simp only [mem_filter,mem_powerset] at hA hB hC
  have ht := delta_bound hA.1 hB.1 hC.1
  have restrict (A : Finset α) (ha : A ⊆ L) : A ∩ P ⊆ L ∩ P :=
    inter_subset_inter ha Subset.rfl
  have hp := delta_bound (restrict _ hA.1) (restrict _ hB.1) (restrict _ hC.1)
  simp only [delta_inter] at hp
  by_cases h₁ : 3 * (#(delta A B) + #(delta A B ∩ P)) ≤ 2 * (#L + #(L ∩ P))
  · exact ⟨A,hA.1,B,hB.1,nab,hA.2.trans hB.2.symm,h₁⟩
  by_cases h₂ : 3 * (#(delta A C) + #(delta A C ∩ P)) ≤ 2 * (#L + #(L ∩ P))
  · exact ⟨A,hA.1,C,hC.1,nac,hA.2.trans hC.2.symm,h₂⟩
  exact ⟨B,hB.1,C,hC.1,nbc,hB.2.trans hC.2.symm,by omega⟩

end

variable {V : Type} [DecidableEq V] {L D X : Finset (Sym2 V)} {S A U : Finset V}

def nbr (S : Finset V) (D : Finset (Sym2 V)) (v : V) := S.filter fun w => s(v,w) ∈ D

theorem nbr_delta (S : Finset V) (A B : Finset (Sym2 V)) (v : V) :
    nbr S (delta A B) v = delta (nbr S A v) (nbr S B v) := by
  ext w
  simp only [nbr,mem_filter,mem_delta]
  tauto

theorem weighted_edges (P : Finset (Sym2 V)) (S : Finset V) (h : #L = #A+2) :
    ∃ D ⊆ L, 0 < #D ∧ 3*(#D + #(D ∩ P)) ≤ 2*(#L + #(L ∩ P)) ∧ ∀ v ∈ A, #(nbr S D v) % 2 = 0 := by
  let f := fun B => A.filter fun v => #(nbr S B v) % 2 = 1
  obtain ⟨B,hB,C,hC,hn,hf,hb⟩ := three_same P A h f (fun _ => filter_subset _ _)
  refine ⟨delta B C,delta_sub hB hC,delta_pos hn,hb,?_⟩
  intro v hv
  have he : v ∈ f B ↔ v ∈ f C := by rw [hf]
  simp only [f, mem_filter, hv, true_and] at he
  rw [nbr_delta]
  exact delta_mod (by omega)

theorem even_edges (S : Finset V) (h : #L = #A+2) :
    ∃ D ⊆ L, 0 < #D ∧ 3*#D ≤ 2*#L ∧ ∀ v ∈ A, #(nbr S D v) % 2 = 0 := by
  simpa using weighted_edges ∅ S h

theorem nbr_sum (hd : D ⊆ pairs S) : ∑ v ∈ S, #(nbr S D v) = 2*#D := by
  have hn (v) (hv : v ∈ S) : nbr S D v = holes (pairs S \ D) S v := by
    ext w
    simp only [nbr,mem_filter,mem_holes,mem_sdiff,mem_pairs,hv,true_and]
    constructor
    · exact fun ⟨hw,he⟩ => ⟨hw,(mem_pairs.mp (hd he)).2.2.symm, fun h => h.2 he⟩
    · exact fun ⟨hw,hn,h⟩ => ⟨hw,by by_contra hh;exact h ⟨⟨hw,hn.symm⟩,hh⟩⟩
  rw [sum_congr rfl (fun v hv => congrArg card (hn v hv))]
  change cut (pairs S \ D) S S = _
  rw [twice_ec,ec,Finset.sdiff_sdiff_eq_self hd]

end Stars614

/-! ## Finding a small supported set with attachments -/

namespace Stars614

variable {V : Type} [DecidableEq V] {X D : Finset (Sym2 V)} {S U A T : Finset V}

def active (S A : Finset V) (D : Finset (Sym2 V)) :=
  A.filter fun v => 0 < #(nbr S D v)

def relSupport (X : Finset (Sym2 V)) (U T : Finset V) : Prop :=
  ∀ v ∈ T, 2 ≤ #(holes X T v) + #(holes X U v)

theorem active_pos (hd : D ⊆ (pairs S \ X) \ (pairs U \ X)) (hp : 0 < #D) :
    0 < #(active S (S \ U) D) := by
  obtain ⟨e,he⟩ := card_pos.mp hp
  induction e using Sym2.inductionOn with
  | _ v w =>
    obtain ⟨ha,hb⟩ := mem_sdiff.mp (hd he)
    obtain ⟨hv,hw,hn⟩ := mem_pairs.mp (mem_sdiff.mp ha).1
    by_cases h : v ∈ U
    · have h' : w ∉ U := fun hw' => hb (mem_sdiff.mpr
        ⟨mem_pairs.mpr ⟨h,hw',hn⟩,(mem_sdiff.mp ha).2⟩)
      exact card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hw,h'⟩,
        card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,Sym2.eq_swap ▸ he⟩⟩⟩⟩
    exact card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv,h⟩,
      card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,he⟩⟩⟩⟩

theorem active_support (hd : D ⊆ pairs S \ X)
    (he : ∀ v ∈ S \ U, #(nbr S D v) % 2 = 0) :
    #(active S (S \ U) D) ≤ #D ∧ relSupport X U (active S (S \ U) D) := by
  let T := active S (S \ U) D
  have ht : T ⊆ S \ U := filter_subset _ _
  have hv (v) (h : v ∈ T) : 2 ≤ #(nbr S D v) := by
    have := he v (ht h)
    have := (mem_filter.mp h).2
    omega
  constructor
  · have hsum : 2*#T ≤ 2*#D := by
      calc
        _ = ∑ _v ∈ T, (2 : ℕ) := by simp [mul_comm]
        _ ≤ ∑ v ∈ T, #(nbr S D v) := sum_le_sum hv
        _ ≤ ∑ v ∈ S, #(nbr S D v) :=
          sum_le_sum_of_subset_of_nonneg (ht.trans sdiff_subset) (fun _ _ _ => Nat.zero_le _)
        _ = _ := nbr_sum (hd.trans sdiff_subset)
    change #T ≤ #D
    omega
  intro v h
  have hs : nbr S D v ⊆ holes X T v ∪ holes X U v := by
    intro w hw
    obtain ⟨hw,hd'⟩ := mem_filter.mp hw
    obtain ⟨hp,hn⟩ := mem_sdiff.mp (hd hd')
    obtain ⟨h₁,_,h₂⟩ := mem_pairs.mp hp
    by_cases h' : w ∈ U
    · exact mem_union_right _ ((mem_holes X).mpr ⟨h',h₂.symm,hn⟩)
    have hw' : w ∈ T := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hw,h'⟩,
      card_pos.mpr ⟨v,mem_filter.mpr ⟨h₁,Sym2.eq_swap ▸ hd'⟩⟩⟩
    exact mem_union_left _ ((mem_holes X).mpr ⟨hw',h₂.symm,hn⟩)
  exact (hv v h).trans ((card_le_card hs).trans (card_union_le _ _))

theorem relSupport.count (h : relSupport X U T) :
    2 * #T ≤ 2*ec X T + cut X T U := by
  have hs := sum_le_sum h
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib] at hs
  rw [← twice_ec]
  exact hs

theorem relSupport.excess (h : relSupport X U T) (hp : 0 < #T) {t : ℕ}
    (ht : Thin X T t) (hle : #T ≤ t) : #T < ec X T + cut X T U := by
  have := ht.forest hp hle
  have := h.count
  omega

/-- A contracted graph with two more edges than exterior vertices has
a small set supported relative to its root. -/
theorem short_relative (hs : U ⊆ S) (hc : ec X U + #(S \ U) + 2 ≤ ec X S) :
    ∃ T ⊆ S \ U, 0 < #T ∧ 3*#T ≤ 2*(#(S \ U)+2) ∧ relSupport X U T := by
  have hh : pairs U \ X ⊆ pairs S \ X := sdiff_subset_sdiff (pairs_mono hs) Subset.rfl
  have he := card_sdiff_add_card_eq_card hh
  unfold ec at hc
  obtain ⟨L,hl,hL⟩ := exists_subset_card_eq
    (show #(S \ U)+2 ≤ #((pairs S \ X) \ (pairs U \ X)) by omega)
  obtain ⟨D,hd,hp,hb,he'⟩ := even_edges S hL
  have hs' := hd.trans hl
  obtain ⟨hm,ht⟩ := active_support (hs'.trans sdiff_subset) he'
  exact ⟨active S (S \ U) D, filter_subset _ _, active_pos hs' hp, by omega, ht⟩

end Stars614

/-! ## The largest supported subset near equality -/

namespace Stars614
variable {V : Type} [DecidableEq V] {X : Finset (Sym2 V)} {S U W T : Finset V} {k : ℕ}

theorem Minimal.thick_fill (h : Minimal X U W) (hd : Disjoint U W)
    (h₁ : ∀ v ∈ W, #(holes X U v) ≤ 1) (hu : Thick X U) (hs : Supported X U)
    {q : ℕ} (hq : 9 ≤ q) (ht : q ≤ #U) :
    ∃ P ⊆ U, #P = q ∧ Supported X (P ∪ W) := by
  obtain ⟨A, ha, hc, he, _⟩ := h.marks h₁
  obtain ⟨P, hap, hp, hq', hm⟩ := hu.select hs ha hc hq ht
  refine ⟨P,hp,hq',supports_both hm (Disjoint.mono_left hp hd) ?_⟩
  intro v hv
  have := h.deg ha he v hv
  have := card_le_card (holes_mono X hap v)
  omega

theorem Largest.small_thin (h : Largest X S U) :
    Thin X (S \ U) (#U-3) := by
  intro W hw hp hl
  exact h.no_small (l := 4) le_rfl h.rich.2 hw hp (by omega)

theorem Largest.no_short (h : Largest X S U) (hg : Good X k)
    (he : #U = k+1) (hf : Thick X U) (hT : T ⊆ S \ U)
    (hp : 0 < #T) (hm : #T + 9 ≤ k+2) : ¬ relSupport X U T := by
  intro ht
  obtain ⟨W,hw,hW⟩ := shrink (ht.excess hp (h.small_thin.sub hT) (by omega))
  have ho := fun v (hv : v ∈ W) => h.outer v (hT (hw hv))
  have hw2 := hW.size ho
  have hd : Disjoint U W := disjoint_left.mpr fun _ hv hv' => (mem_sdiff.mp (hT (hw hv'))).2 hv
  have hle := card_le_card hw
  obtain ⟨P,hp,hc,hpw⟩ := hW.thick_fill hd ho hf h.rich.full
    (q := k+2-#W) (by omega) (by omega)
  have heq := card_union_of_disjoint (Disjoint.mono_left hp hd)
  exact no_support hg (show #(P ∪ W) = k+2 by omega) hpw

theorem Largest.dense_core (h : Largest X S U) (hg : Good X k)
    (hc : Close X S (k+1)) (hk : 32 ≤ k) (hs : #S ≤ 2*k) :
    tri #U + 3 ≤ ec X U + #U := by
  have he := h.exact_order hg hc hk hs
  have ha := card_sdiff_add_card_eq_card h.sub
  have h₁ := h.small_thin.weak (by omega) (by omega)
  have h₂ := h.attachments
  have h₃ := expand X h.sub
  unfold Close at hc
  rw [← he] at hc
  by_contra! hb
  have hf : Thick X U := by unfold Thick; omega
  obtain ⟨T,ht,hp,hl,hT⟩ := short_relative (X := X) h.sub (by omega)
  exact h.no_short hg he hf ht hp (by omega) hT

theorem Largest.dense_thin (h : Largest X S U)
    (hf : tri #U + 3 ≤ ec X U + #U) :
    Thin X (S \ U) (#U-2) := by
  intro W hw hp hl
  refine h.no_small (l := 3) (by decide) ?_ hw hp (by omega)
  intro j hj hj'
  obtain ⟨P,_,hP,hc,hm⟩ := dense_marks (empty_subset U) (by simp) hj hj' hf
  refine ⟨P,hP,hc,fun v hv => ?_⟩
  simpa using hm v hv

theorem sub_support (hw : Supported X W) : relSupport X U (W \ U) := by
  intro v hv
  have hn : W ⊆ W \ U ∪ U := by
    intro w h
    by_cases hu : w ∈ U
    · exact mem_union_right _ hu
    exact mem_union_left _ (mem_sdiff.mpr ⟨h,hu⟩)
  rw [← hole_union X v disjoint_sdiff_self_left]
  exact (hw v (mem_sdiff.mp hv).1).trans (card_le_card (holes_mono X hn v))

theorem Largest.stability (h : Largest X S U) (hg : Good X k)
    (hc : Close X S (k+1)) (hk : 32 ≤ k) (hs : #S ≤ 2*k) :
    #U = k+1 ∧ Supported X U ∧ ec X S ≤ ec X U + #(S \ U) ∧
      (∀ T ⊆ S \ U, ec X T + cut X T U ≤ #T) ∧
      ∀ W ⊆ S, Supported X W → W ⊆ U := by
  have he := h.exact_order hg hc hk hs
  have hf := h.dense_core hg hc hk hs
  have ha := card_sdiff_add_card_eq_card h.sub
  have hn (T) (ht : T ⊆ S \ U) : ec X T + cut X T U ≤ #T :=
    h.no_excess hg hf (by omega) ht (by have := card_le_card ht;omega)
  refine ⟨he,h.rich.full,?_,hn,?_⟩
  · have := hn _ Subset.rfl
    rw [expand X h.sub]
    omega
  intro W hw hW
  by_contra hb
  have ht : W \ U ⊆ S \ U := sdiff_subset_sdiff hw Subset.rfl
  have h₁ := card_pos.mpr (sdiff_nonempty.mpr hb)
  have h₂ := card_le_card ht
  have h₃ := (h.dense_thin hf).sub ht
  exact Nat.not_lt_of_ge (hn _ ht) ((sub_support hW).excess h₁ h₃ (by omega))

end Stars614

/-! ## Clique and cycle with one common vertex -/

namespace Stars614.Flower
variable {n k m : ℕ} {v w : Fin n} {S : Finset (Fin n)}

/-- Positions 1,...,k form a path. Zero closes the cycle. Vertices from
k+1 up to k+m-1 share a clique with zero. Further vertices are leaves at zero. -/
def link (k m x y : ℕ) : Prop :=
  (x ≤ k ∧ y ≤ k ∧ (x+1 = y ∨ y+1 = x ∨ x = 0 ∧ y = k ∨ y = 0 ∧ x = k)) ∨
  ((x = 0 ∨ k < x) ∧ (y = 0 ∨ k < y) ∧ (x = 0 ∨ y = 0 ∨ x < k+m ∧ y < k+m))

theorem symm {x y : ℕ} (h : link k m x y) : link k m y x := by
  unfold link at *
  tauto

instance (k m x y : ℕ) : Decidable (link k m x y) := by unfold link; infer_instance

def graph (n k m : ℕ) : Finset (Sym2 (Fin n)) :=
  (pairs univ).filter fun e => ¬∃ a b : Fin n, e = s(a,b) ∧ link k m a b

theorem valid (n k m : ℕ) : graph n k m ⊆ pairs univ := filter_subset _ _

theorem hole :
    w ∈ holes (graph n k m) S v ↔ w ∈ S ∧ w ≠ v ∧ link k m v w := by
  rw [mem_holes]
  refine and_congr_right fun _ => and_congr_right fun hn => ?_
  have hp : s(v,w) ∈ pairs univ := mem_pairs.mpr ⟨mem_univ _,mem_univ _,hn.symm⟩
  simp only [graph,mem_filter,hp,true_and,not_not]
  constructor
  · rintro ⟨a,b,he,h⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    · exact symm h
  · exact fun h => ⟨v,w,rfl,h⟩

def path (n k : ℕ) := (univ : Finset (Fin n)).filter fun v => 0 < v.val ∧ v.val ≤ k
def rest (n k : ℕ) := (univ : Finset (Fin n)) \ path n k
def center (n k m : ℕ) := (rest n k).filter fun v => v.val < k+m

@[simp] theorem in_path : v ∈ path n k ↔ 0 < v.val ∧ v.val ≤ k := by simp [path]
@[simp] theorem in_rest : v ∈ rest n k ↔ v.val = 0 ∨ k < v.val := by
  simp only [rest,mem_sdiff,mem_univ,true_and,in_path];omega

theorem path_card (hn : k < n) : #(path n k) = k := by
  have h : #(path n k) = #(Icc 1 k) := by
    refine card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ he => Fin.ext he) ?_
    · exact fun _ hi => mem_Icc.mpr (in_path.mp hi)
    intro b hb
    have := mem_Icc.mp hb
    exact ⟨⟨b,by omega⟩,in_path.mpr this,rfl⟩
  rw [h,Nat.card_Icc];omega

theorem center_card (hm : 1 ≤ m) (hn : k+m ≤ n) : #(center n k m) = m := by
  have hu : path n k ∪ center n k m = univ.filter (fun v : Fin n => v.val < k+m) := by
    ext v
    simp only [center,mem_union,mem_filter,mem_univ,true_and,in_rest,in_path]
    omega
  have h : #(path n k ∪ center n k m) = #(range (k+m)) := by
    rw [hu]
    refine card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ he => Fin.ext he) ?_
    · exact fun _ hi => mem_range.mpr (mem_filter.mp hi).2
    intro b hb
    have := mem_range.mp hb
    exact ⟨⟨b,by omega⟩,mem_filter.mpr ⟨mem_univ _,this⟩,rfl⟩
  have hd : Disjoint (path n k) (center n k m) :=
    Disjoint.mono_right (filter_subset _ _) disjoint_sdiff_self_right
  rw [card_union_of_disjoint hd,path_card (by omega),card_range] at h
  omega

theorem center_clique (hc : v ∈ center n k m) :
    holes (graph n k m) (center n k m) v = (center n k m).erase v := by
  ext w
  rw [hole,mem_erase]
  refine ⟨fun h => ⟨h.2.1,h.1⟩,fun ⟨hn,hw⟩ => ⟨hw,hn,Or.inr ?_⟩⟩
  obtain ⟨hv,hv'⟩ := mem_filter.mp hc
  obtain ⟨hw,hw'⟩ := mem_filter.mp hw
  exact ⟨in_rest.mp hv,in_rest.mp hw,Or.inr (Or.inr ⟨hv',hw'⟩)⟩

theorem center_edges (hm : 1 ≤ m) (hn : k+m ≤ n) :
    ec (graph n k m) (center n k m) = tri m := by
  have hc := center_card hm hn
  have h : cut (graph n k m) (center n k m) (center n k m) =
      ∑ _ ∈ center n k m, (m-1) := by
    apply sum_congr rfl
    intro v hv
    rw [center_clique hv,card_erase_of_mem hv,hc]
  rw [twice_ec,sum_const,smul_eq_mul,hc] at h
  have he : m-1+1=m := by omega
  nlinarith only [h,tri_twice m,congrArg (fun z => m*z) he]

theorem leaf_neighbors (hm : 1 ≤ m) (hw : v ∈ rest n k \ center n k m) (w : Fin n) :
    w ∈ holes (graph n k m) S v ↔ w ∈ S ∧ w.val = 0 := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hw
  have ht : k+m ≤ v.val := Nat.le_of_not_lt (fun h => hb (mem_filter.mpr ⟨ha,h⟩))
  rw [hole]
  refine and_congr_right fun _ => ?_
  simp only [link,Ne,Fin.ext_iff]
  omega

theorem rest_edges (hm : 1 ≤ m) (hn : k+m ≤ n) :
    ec (graph n k m) (rest n k) = tri m + (n-(k+m)) := by
  let L := rest n k \ center n k m
  have hz : 0 < n := by omega
  let z : Fin n := ⟨0,hz⟩
  have hzc : z ∈ center n k m :=
    mem_filter.mpr ⟨in_rest.mpr (Or.inl rfl),by change 0 < k+m; omega⟩
  have h₀ : cut (graph n k m) L L = 0 := by
    apply cut_zero
    intro v hv
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨hw,h⟩ := (leaf_neighbors hm hv w).mp hw
    have he : w = z := Fin.ext h
    exact (mem_sdiff.mp hw).2 (he ▸ hzc)
  have h₁ : cut (graph n k m) L (center n k m) = #L := by
    calc
      _ = ∑ _ ∈ L, (1 : ℕ) := by
        apply sum_congr rfl
        intro v hv
        have he : holes (graph n k m) (center n k m) v = {z} := by
          ext w
          rw [leaf_neighbors hm hv,mem_singleton]
          exact ⟨fun h => Fin.ext h.2,by rintro rfl;exact ⟨hzc,rfl⟩⟩
        rw [he,card_singleton]
      _ = _ := by simp
  rw [twice_ec] at h₀
  have hc : center n k m ⊆ rest n k := filter_subset _ _
  have he : #L + #(center n k m) = #(rest n k) := card_sdiff_add_card_eq_card hc
  rw [center_card hm hn,rest,card_sdiff_of_subset (subset_univ _),card_univ,
    Fintype.card_fin,path_card (by omega)] at he
  rw [expand _ hc,center_edges hm hn]
  change tri m + ec (graph n k m) L + cut (graph n k m) L (center n k m) = _
  omega

end Stars614.Flower

/-! ## Counting edges and forcing the entire path -/

namespace Stars614.Flower
variable {n k m : ℕ} {v w : Fin n} {S : Finset (Fin n)}

theorem path_degree (hk : 2 ≤ k) (hn : k < n) (m : ℕ) (hv : v ∈ path n k) :
    #(holes (graph n k m) univ v) = 2 := by
  obtain ⟨hv₁,hv₂⟩ := in_path.mp hv
  let x : Fin n := ⟨v.val-1,by omega⟩
  let y : Fin n := ⟨if v.val = k then 0 else v.val+1,by split <;> omega⟩
  have hxy : x ≠ y := by
    simp only [Ne, Fin.ext_iff, x, y]
    split <;> omega
  have he : holes (graph n k m) univ v = {x,y} := by
    ext w
    simp only [hole,mem_univ,true_and,mem_insert,mem_singleton,Ne,Fin.ext_iff,link,x,y]
    split <;> omega
  rw [he,card_pair hxy]

theorem path_crossing (hk : 2 ≤ k) (hn : k < n) (m : ℕ) :
    cut (graph n k m) (path n k) (rest n k) = 2 := by
  let z : Fin n := ⟨0,by omega⟩
  let a : Fin n := ⟨1,by omega⟩
  let b : Fin n := ⟨k,hn⟩
  have hz : z ∉ path n k := by simp [z]
  have hab : a ≠ b := by simp only [Ne,Fin.ext_iff,a,b];omega
  have h (v) (hv : v ∈ path n k) :
      holes (graph n k m) (rest n k) v = holes (graph n k m) {z} v := by
    obtain ⟨hv₁,hv₂⟩ := in_path.mp hv
    ext w
    simp only [hole,in_rest,link,mem_singleton,Ne,Fin.ext_iff,z]
    omega
  have h₁ : holes (graph n k m) (path n k) z = {a,b} := by
    ext w
    have h₀ : z.val = 0 := rfl
    have h₁ : a.val = 1 := rfl
    have h₂ : b.val = k := rfl
    simp only [hole,in_path,link,mem_insert,mem_singleton,Ne,Fin.ext_iff,h₀,h₁,h₂,true_and,true_or]
    omega
  have h₂ : cut (graph n k m) (path n k) (rest n k) =
      cut (graph n k m) (path n k) {z} :=
    sum_congr rfl (fun v hv => congrArg card (h v hv))
  rw [h₂,cut_single _ hz,h₁,card_pair hab]

theorem edges (hk : 2 ≤ k) (hm : 1 ≤ m) (hn : k+m ≤ n) :
    ec (graph n k m) univ = tri m + (n-m) + 1 := by
  have hkn : k < n := by omega
  have hd : Disjoint (path n k) (rest n k) := disjoint_sdiff_self_right
  have he : path n k ∪ rest n k = univ := union_sdiff_of_subset (subset_univ _)
  have hh : cut (graph n k m) (path n k) univ = 2*k := by
    calc
      _ = ∑ _ ∈ path n k, (2 : ℕ) := sum_congr rfl (fun _ => path_degree hk hkn m)
      _ = _ := by rw [sum_const,smul_eq_mul,path_card hkn,Nat.mul_comm]
  have hc := cut_right (graph n k m) (path n k) hd
  rw [he,hh,twice_ec,path_crossing hk hkn] at hc
  have ha := ec_union (graph n k m) hd
  rw [he,path_crossing hk hkn,rest_edges hm hn] at ha
  omega

theorem full (hk : 2 ≤ k) (hm : 3 ≤ m) (hn : k+m = n) :
    Supported (graph n k m) univ := by
  intro v _
  by_cases hv : v ∈ path n k
  · exact (path_degree hk (by omega) m hv).ge
  have hc : v ∈ center n k m := mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨mem_univ _,hv⟩,by omega⟩
  apply le_trans _ (card_le_card (holes_mono _ (subset_univ (center n k m)) v))
  rw [center_clique hc,card_erase_of_mem hc,center_card (by omega) hn.le]
  omega

theorem force_neighbor (hk : 2 ≤ k) (hn : k < n) (hs : Supported (graph n k m) S)
    (hv : v ∈ S) (hp : v ∈ path n k) (h : w ∈ holes (graph n k m) univ v) :
    w ∈ S := by
  have he : holes (graph n k m) S v = holes (graph n k m) univ v :=
    eq_of_subset_of_card_le (holes_mono _ (subset_univ _) v)
      ((path_degree hk hn m hp).trans_le (hs v hv))
  exact holes_sub _ _ _ (he.symm ▸ h : w ∈ holes (graph n k m) S v)

theorem force_path (hk : 2 ≤ k) (hn : k < n) (hs : Supported (graph n k m) S)
    (hv : v ∈ S) (hp : v ∈ path n k) : path n k ⊆ S := by
  obtain ⟨hv₁,hv₂⟩ := in_path.mp hp
  have left (j : ℕ) (hj : j ≤ v.val) : ∀ w : Fin n, w.val = j → w ∈ S := by
    induction hj using Nat.decreasingInduction with
    | self => rintro w hw; exact (Fin.ext hw : w = v).symm ▸ hv
    | of_succ j h ih =>
      intro w hw
      let x : Fin n := ⟨j+1,by omega⟩
      have hx : x.val = j+1 := rfl
      apply force_neighbor hk hn hs (ih x rfl) (in_path.mpr (by omega))
      rw [hole]
      exact ⟨mem_univ _,by omega,Or.inl ⟨by omega,by omega,Or.inr (Or.inl (by omega))⟩⟩
  intro w hw
  obtain ⟨hw₁,hw₂⟩ := in_path.mp hw
  have right (j : ℕ) (hj : v.val ≤ j) (hle : j ≤ k) : ∀ w : Fin n, w.val = j → w ∈ S := by
    induction j, hj using Nat.le_induction with
    | base => rintro w hw; exact (Fin.ext hw : w = v).symm ▸ hv
    | succ j hj ih =>
      intro y hy
      let x : Fin n := ⟨j,by omega⟩
      have hx : x.val = j := rfl
      apply force_neighbor hk hn hs (ih (by omega) x rfl) (in_path.mpr (by omega))
      rw [hole]
      exact ⟨mem_univ _,by omega,Or.inl ⟨by omega,by omega,Or.inl (by omega)⟩⟩
  rcases le_total w.val v.val with h|h
  · exact left _ h _ rfl
  · exact right _ h hw₂ _ rfl

end Stars614.Flower

/-! ## Sharpness at 2k and the first correction construction -/

namespace Stars614.Flower
variable {n k m : ℕ} {v w : Fin n} {S : Finset (Fin n)}

theorem avoids_leaves (hm : 1 ≤ m) (hs : Supported (graph n k m) S)
    (hv : v ∈ S) (hr : v ∈ rest n k) : v ∈ center n k m := by
  by_contra hh
  have h : #(holes (graph n k m) S v) ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have h₁ := (leaf_neighbors hm (mem_sdiff.mpr ⟨hr,hh⟩) x).mp hx
    have h₂ := (leaf_neighbors hm (mem_sdiff.mpr ⟨hr,hh⟩) y).mp hy
    exact Fin.ext (h₁.2.trans h₂.2.symm)
  have := hs v hv
  omega

theorem good (hk : 2 ≤ k) (hm : 1 ≤ m) (hu : m ≤ k+1) (hn : k+m ≤ n) :
    Good (graph n k m) k := by
  intro S hs
  by_contra! hh
  have hw : Supported (graph n k m) S := hh
  have hn' : k < n := by omega
  have hex : ∃ v ∈ S, v ∈ path n k := by
    by_contra! hb
    have h : S ⊆ center n k m :=
      fun v hv => avoids_leaves hm hw hv (mem_sdiff.mpr ⟨mem_univ _,hb v hv⟩)
    have := card_le_card h
    rw [center_card hm hn] at this
    omega
  obtain ⟨v,hv,hp⟩ := hex
  have ht := force_path hk hn' hw hv hp
  have he := card_sdiff_add_card_eq_card ht
  rw [path_card hn',hs] at he
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < #(S \ path n k) by omega)
  have hw' : ∃ w ∈ S \ path n k, k < w.val := by
    have h₁ := in_rest.mp (mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩ : x ∈ rest n k)
    have h₂ := in_rest.mp (mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hy).2⟩ : y ∈ rest n k)
    by_cases h : k < x.val
    · exact ⟨x,hx,h⟩
    exact ⟨y,hy,by omega⟩
  obtain ⟨w,h₁,h₂⟩ := hw'
  have hsub : holes (graph n k m) S w ⊆ (S \ path n k).erase w := by
    intro u ha
    obtain ⟨hu,hne,he'⟩ := hole.mp ha
    refine mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨hu,?_⟩⟩
    rw [in_path]
    unfold link at he'
    omega
  have hlim := card_le_card hsub
  rw [card_erase_of_mem h₁] at hlim
  have := hw w (mem_sdiff.mp h₁).1
  omega

theorem sharp {k : ℕ} (hk : 3 ≤ k) :
    ∃ X : Finset (Sym2 (Fin (2*k))), X ⊆ pairs univ ∧ Good X k ∧
      #X = joinSize (2*k) k + (k-2) ∧ Supported X univ := by
  have hn : k+k = 2*k := by omega
  have hv := valid (2*k) k k
  refine ⟨_,hv,good (by omega) (by omega) (by omega) hn.le,?_,full (by omega) hk hn⟩
  have he := card_sdiff_add_card_eq_card hv
  have h₁ := edges (by omega : 2 ≤ k) (by omega : 1 ≤ k) hn.le
  rw [pair_count,card_univ,Fintype.card_fin] at he
  unfold ec at h₁
  have h₂ := join_arith (n := 2*k) (k := k) (by omega)
  rw [tri_step] at h₂
  omega

theorem beyond {k n : ℕ} (hk : 2 ≤ k) (hn : 2*k+1 ≤ n) :
    ∃ X : Finset (Sym2 (Fin n)), X ⊆ pairs univ ∧ Good X k ∧
      #X+1 = joinSize n k := by
  have h := valid n k (k+1)
  have h₀ : k+(k+1) ≤ n := by omega
  refine ⟨_,h,good hk (by omega) le_rfl h₀,?_⟩
  have he := card_sdiff_add_card_eq_card h
  have h₁ := edges hk (by omega : 1 ≤ k+1) h₀
  rw [pair_count,card_univ,Fintype.card_fin] at he
  unfold ec at h₁
  have h₂ := join_arith (n := n) (k := k) (by omega)
  omega

end Stars614.Flower

/-! ## Sharp stability in SimpleGraph -/

open SimpleGraph
open scoped Classical
namespace Stars614

variable {n k : ℕ}

theorem compl_degree (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : S) :
    (Gᶜ.induce (S : Set (Fin n))).degree v = #(holes G.edgeFinset S v) := by
  rw [← card_neighborFinset_eq_degree]
  refine card_bij (fun w _ => w.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro w hw
    rw [mem_neighborFinset, induce_adj] at hw
    have ha : Gᶜ.Adj v w := hw
    rw [compl_adj] at ha
    obtain ⟨hne,h⟩ := ha
    exact (mem_holes _).mpr ⟨w.property,hne.symm,fun he => h (mem_edgeFinset.mp he)⟩
  · intro w hw
    obtain ⟨hu,hne,ha⟩ := (mem_holes _).mp hw
    refine ⟨⟨w,hu⟩,?_,rfl⟩
    rw [mem_neighborFinset,induce_adj]
    exact ⟨hne.symm,fun he => ha (mem_edgeFinset.mpr he)⟩

theorem supported_graph (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Supported G.edgeFinset S ↔ ∀ v : S, 2 ≤ (Gᶜ.induce (S : Set (Fin n))).degree v := by
  simp only [compl_degree]
  exact ⟨fun h v => h v v.property,fun h v hv => h ⟨v,hv⟩⟩

theorem induced_holes (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    #(Gᶜ.induce (S : Set (Fin n))).edgeFinset = ec G.edgeFinset S := by
  have he : 2 * #(Gᶜ.induce (S : Set (Fin n))).edgeFinset = 2 * ec G.edgeFinset S := by
    rw [← sum_degrees_eq_twice_card_edges, ← twice_ec, cut, ← sum_attach S]
    exact sum_congr rfl (fun v _ => compl_degree G S v)
  omega

theorem total_cost (G : SimpleGraph (Fin n)) :
    ec G.edgeFinset univ + #G.edgeFinset = tri n := by
  have h := card_sdiff_add_card_eq_card (edges_valid G)
  rw [pair_count, card_univ, Fintype.card_fin] at h
  exact h

/-- Sharp stability of the join formula. Every supported subset in the
complement is contained in a single supported set of order k+1. The
deficit of this core from a clique is bounded by the excess over the minimum. -/
theorem core_stability (hk : 32 ≤ k) (hl : k+2 ≤ n) (hu : n ≤ 2*k)
    (G : SimpleGraph (Fin n))
    (hg : ∀ s : Finset (Fin n), #s = k+2 → ∃ v : s, k ≤ (G.induce (s : Set (Fin n))).degree v)
    (hc : #G.edgeFinset < joinSize n k + (k-2)) :
    ∃ U : Finset (Fin n), #U = k+1 ∧
      (∀ v : U, 2 ≤ (Gᶜ.induce (U : Set (Fin n))).degree v) ∧
      (∀ W : Finset (Fin n), (∀ v : W, 2 ≤ (Gᶜ.induce (W : Set (Fin n))).degree v) → W ⊆ U) ∧
      (k+1).choose 2 - #(Gᶜ.induce (U : Set (Fin n))).edgeFinset ≤ #G.edgeFinset - joinSize n k := by
  have h₁ := total_cost G
  have h₂ := join_arith (k := k) (n := n) (by omega)
  have hn : #(univ : Finset (Fin n)) = n := by simp
  have hcl : Close G.edgeFinset univ (k+1) := by unfold Close; omega
  obtain ⟨U, hU⟩ := exists_largest G.edgeFinset univ
  obtain ⟨he,hs,hedge,_,hmax⟩ := hU.stability ((graph_good G).mpr hg) hcl hk (by omega)
  refine ⟨U,he,(supported_graph G _).mp hs,fun W hW =>
    hmax W (subset_univ _) ((supported_graph G _).mpr hW),?_⟩
  rw [induced_holes]
  have := card_sdiff_add_card_eq_card hU.sub
  change tri (k+1) - ec G.edgeFinset U ≤ _
  omega

/-- The strict inequality is necessary at n = 2k. -/
theorem core_sharp (hk : 3 ≤ k) :
    ∃ G : SimpleGraph (Fin (2*k)),
      (∀ s : Finset (Fin (2*k)), #s = k+2 →
        ∃ v : s, k ≤ (G.induce (s : Set (Fin (2*k)))).degree v) ∧
      #G.edgeFinset = joinSize (2*k) k + (k-2) ∧
      ∀ v : Fin (2*k), 2 ≤ Gᶜ.degree v := by
  obtain ⟨X,hX,hg,he,hs⟩ := Flower.sharp hk
  obtain ⟨G,rfl⟩ := realizes hX
  refine ⟨G,(graph_good G).mp hg,he,?_⟩
  intro v
  rw [← card_neighborFinset_eq_degree]
  have h : Gᶜ.neighborFinset v = holes G.edgeFinset univ v := by
    ext w
    simp only [mem_neighborFinset,compl_adj,mem_holes,mem_univ,true_and,mem_edgeFinset,
      mem_edgeSet,ne_comm]
  rw [h]
  exact hs v (mem_univ _)

/-- The join formula fails at each larger order. -/
theorem beyond_band (hk : 2 ≤ k) (hn : 2*k+1 ≤ n) :
    ∃ G : SimpleGraph (Fin n), #G.edgeFinset + 1 = joinSize n k ∧
      ∀ s : Finset (Fin n), #s = k+2 → ∃ v : s, k ≤ (G.induce (s : Set (Fin n))).degree v := by
  obtain ⟨X,hX,hg,he⟩ := Flower.beyond hk hn
  obtain ⟨G,rfl⟩ := realizes hX
  exact ⟨G,he,(graph_good G).mp hg⟩

end Stars614

/-! ## Improved bounds for graphs with no small supports -/

namespace Stars614
variable {V : Type} [DecidableEq V] {S U A : Finset V} {X D : Finset (Sym2 V)} {t : ℕ}

theorem all_even {v : V} (hv : v ∈ S) (hd : D ⊆ pairs S)
    (he : ∀ x ∈ S.erase v, #(nbr S D x) % 2 = 0) :
    ∀ x ∈ S, #(nbr S D x) % 2 = 0 := by
  intro x hx
  by_cases hn : x = v
  · subst x
    have h : (∑ w ∈ S.erase v, #(nbr S D w)) % 2 = 0 := by
      rw [sum_nat_mod, sum_eq_zero he];rfl
    have hh := nbr_sum hd
    rw [← sum_erase_add _ _ hv] at hh
    omega
  exact he x (mem_erase.mpr ⟨hn,hx⟩)

/-- A graph with one more edge than vertices contains a small
minimum-degree-two subgraph. Handshaking saves one parity condition. -/
theorem small_support (hc : #S < ec X S) :
    ∃ T ⊆ S, 0 < #T ∧ 3*#T ≤ 2*(#S+1) ∧ Supported X T := by
  have hp : 0 < #S := by
    by_contra! h
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    simp [he] at hc
  obtain ⟨v,hv⟩ := card_pos.mp hp
  obtain ⟨L,hl,hL⟩ := exists_subset_card_eq
    (show #S+1 ≤ #(pairs S \ X) from hc)
  have hv' := card_erase_add_one hv
  obtain ⟨D,hd,hp',hb,he⟩ := even_edges S (show #L = #(S.erase v)+2 by omega)
  have hy := hd.trans hl
  have hh := all_even hv (hy.trans sdiff_subset) he
  have ht := active_support (U := ∅) hy (by simpa)
  have hn : D ⊆ (pairs S \ X) \ (pairs ∅ \ X) := by simpa [pairs] using hy
  have hpos := active_pos hn hp'
  simp only [sdiff_empty] at ht hpos
  refine ⟨active S S D,filter_subset _ _,hpos,by omega,?_⟩
  exact fun w hw => by simpa [holes] using ht.2 w hw

theorem Thin.sparse (h : Thin X A t) (ht : 2*#A ≤ 3*t) : ec X A ≤ #A := by
  by_contra! h₁
  obtain ⟨T,hT,hp,hb,hs⟩ := small_support h₁
  exact h T hT hp (by omega) hs

theorem Thin.low (h : Thin X A t) (ht : 2 ≤ t) (ha : #A ≤ 2*t)
    (hp : 0 < #A) : ∃ v ∈ A, #(holes X A v) ≤ 3 := by
  obtain ⟨v,hv,hm⟩ := light X hp
  refine ⟨v,hv,?_⟩
  by_contra! hb
  have h₁ := Nat.mul_le_mul_left #A (show 4 ≤ #(holes X A v) by omega)
  by_cases he : t ≤ #A
  · have hh := h.average ht he
    have h₂ : 2*#A ≤ ec X A := by omega
    nlinarith only [hh, hp, Nat.mul_le_mul_left t h₂, Nat.mul_le_mul_left #A ha]
  have := h.weak ht (by omega)
  omega

theorem Thin.sparse_slack {b : ℕ} (h : Thin X A t) (ht : 2 ≤ t)
    (ha : #A ≤ 2*t) (hb : 2*#A+2 ≤ 3*t+2*b) : ec X A ≤ #A+2*b := by
  induction b generalizing A with
  | zero => exact h.sparse (by omega)
  | succ b ih =>
    by_cases hp : 0 < #A
    · obtain ⟨v,hv,h₁⟩ := h.low ht ha hp
      have he := card_erase_add_one hv
      have h₂ := ih (h.sub (erase_subset v A)) (by omega) (by omega)
      have := ec_erase X hv
      omega
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero (by omega : #A ≤ 0))
    simp [he]

theorem relative_budget {b q : ℕ} (h : Thin X A t) (ht : 2 ≤ t)
    (ha : #A ≤ 2*t) (hb : 2*#A+4 ≤ 3*q + 2*b)
    (ho : ∀ v ∈ A, #(holes X U v) ≤ 1) (hd : Disjoint U A)
    (hf : ∀ T ⊆ A, 0 < #T → #T ≤ q → ¬ relSupport X U T) :
    ec X A + cut X A U ≤ #A + 1 + 3*b := by
  induction b generalizing A with
  | zero =>
    by_contra! hbad
    have hs : (A ∪ U) \ U = A := by
      ext v
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h' => h'.1.resolve_right h'.2,
        fun hv => ⟨Or.inl hv,disjoint_left.mp hd.symm hv⟩⟩
    have hh := ec_union X hd.symm
    obtain ⟨T,hT,hp,hl,ht'⟩ := short_relative (X := X) (S := A ∪ U) (U := U)
      subset_union_right (by rw [hs]; omega)
    rw [hs] at hT hl
    exact hf T hT hp (by omega) ht'
  | succ b ih =>
    by_cases hp : 0 < #A
    · obtain ⟨v,hv,h₁⟩ := h.low ht ha hp
      have he := card_erase_add_one hv
      have es := erase_subset v A
      have h₂ := ih (h.sub es) (by omega) (by omega) (fun _ h' => ho _ (es h'))
        (Disjoint.mono_right es hd) (fun _ h' => hf _ (h'.trans es))
      have := ec_erase X hv
      have := cut_erase X U hv
      have := ho v hv
      omega
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero (by omega : #A ≤ 0))
    simp [he,cut]

end Stars614

/-! ## Counting only the ends of edges in the exterior -/

namespace Stars614
variable {V : Type} [DecidableEq V] {S U A : Finset V} {X D : Finset (Sym2 V)}

/-- Count both ends of internal edges but only one end of a crossing edge. -/
theorem nbr_part (ha : A ⊆ S) (hd : D ⊆ pairs S) :
    ∑ v ∈ A, #(nbr S D v) ≤ #D + #(D ∩ pairs A) := by
  let Y := pairs S \ D
  have hn (v) (hv : v ∈ A) : nbr S D v = holes Y S v := by
    ext w
    simp only [Y,nbr,mem_filter,mem_holes,mem_sdiff,mem_pairs,ha hv,true_and]
    constructor
    · exact fun ⟨hw,he⟩ => ⟨hw,(mem_pairs.mp (hd he)).2.2.symm, fun h => h.2 he⟩
    · exact fun ⟨hw,hn,h⟩ => ⟨hw,by by_contra hh;exact h ⟨⟨hw,hn.symm⟩,hh⟩⟩
  rw [sum_congr rfl (fun v hv => congrArg card (hn v hv))]
  have hs : ec Y S = #D := by unfold ec Y; rw [Finset.sdiff_sdiff_eq_self hd]
  have he : ec Y A = #(D ∩ pairs A) := by
    have h : pairs A \ Y = D ∩ pairs A := by
      ext e
      simp only [Y,mem_inter,mem_sdiff]
      exact ⟨fun h => ⟨by by_contra hh;exact h.2 ⟨pairs_mono ha h.1,hh⟩, h.1⟩,
        fun h => ⟨h.2,fun hh => hh.2 h.1⟩⟩
    rw [ec,h]
  have hc := cut_right Y A (show Disjoint A (S \ A) from disjoint_sdiff_self_right)
  rw [union_sdiff_of_subset ha,twice_ec,cut_comm Y disjoint_sdiff_self_right] at hc
  have hh := expand Y ha
  change cut Y A S ≤ _
  omega

theorem short_weighted (hs : U ⊆ S) (hc : ec X U + #(S \ U) + 2 ≤ ec X S)
    (he : ec X (S \ U) ≤ #(S \ U)) :
    ∃ T ⊆ S \ U, 0 < #T ∧ 3*#T ≤ 2*(#(S \ U)+1) ∧ relSupport X U T := by
  have hh : pairs U \ X ⊆ pairs S \ X := sdiff_subset_sdiff (pairs_mono hs) Subset.rfl
  have h₀ := card_sdiff_add_card_eq_card hh
  unfold ec at hc
  obtain ⟨L,hl,hL⟩ := exists_subset_card_eq
    (show #(S \ U)+2 ≤ #((pairs S \ X) \ (pairs U \ X)) by omega)
  let A := S \ U
  have hle : #(L ∩ pairs A) ≤ #A := by
    apply le_trans _ he
    apply card_le_card
    intro e hx
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨h₂,(mem_sdiff.mp (mem_sdiff.mp (hl h₁)).1).2⟩
  obtain ⟨D,hd,hp,hb,he'⟩ := weighted_edges (pairs A) S hL
  have hsub := hd.trans hl
  have hs' : D ⊆ pairs S \ X := hsub.trans sdiff_subset
  have hT := (active_support hs' he').2
  refine ⟨active S A D,filter_subset _ _,active_pos hsub hp,?_,hT⟩
  have hv (v) (h : v ∈ active S A D) : 2 ≤ #(nbr S D v) := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    have := he' v h₁
    omega
  have ht : 2*#(active S A D) ≤ #D + #(D ∩ pairs A) := by
    calc
      _ = ∑ _ ∈ active S A D, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ active S A D, #(nbr S D v) := sum_le_sum hv
      _ ≤ ∑ v ∈ A, #(nbr S D v) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := nbr_part sdiff_subset (hs'.trans sdiff_subset)
  change #L = #A+2 at hL
  change 3*#(active S A D) ≤ 2*(#A+1)
  omega

end Stars614

/-! ## The block orders at the first correction -/

namespace Stars614
variable {V : Type} [DecidableEq V] {X : Finset (Sym2 V)} {S U : Finset V} {k : ℕ}

def Above (X : Finset (Sym2 V)) (S : Finset V) (k : ℕ) :=
  tri (k+1) + #S + 2 ≤ ec X S + (k+1)

theorem Largest.above_seven (h : Largest X S U) (hc : Above X S k)
    (hk : 57 ≤ k) (hs : 2*#S < 5*k) : 7 ≤ #U := by
  by_contra! hu
  have cn (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hn : x ≠ y) :
      #(common X S x y) ≤ 4 := by
    by_contra! hbig
    obtain ⟨W, hw, hW, hs'⟩ := rich_seven hx hy hn hbig
    have := h.bound W hw hs'
    omega
  have hz (d : ℕ) : 50*d ≤ d^2 + 625 := by
    zify
    nlinarith [sq_nonneg ((d : ℤ) - 25)]
  have hh := sum_le_sum (s := S) (fun v _ => hz #(holes X S v))
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at hh
  have ht := second_moment cn
  rw [show ∑ v ∈ S, #(holes X S v) = 2 * ec X S from twice_ec X S] at hh ht
  have hb : 98 * ec X S ≤ #S * (4 * #S + 625) := by nlinarith only [hh, ht]
  unfold Above at hc
  have hm : 2*#S*(4*#S+527) ≤ 5*k*(10*k+527) := Nat.mul_le_mul (by omega) (by omega)
  have hp : 57*k ≤ k*k := Nat.mul_le_mul_right k hk
  nlinarith only [hm, hb, hc, tri_twice (k+1), hp, hk]

theorem upper_gap {a u x e : ℕ} (hu : 7 ≤ u) (hx : 3 ≤ x) (hr : 58 ≤ u+x)
    (ha : 2*a+6 ≤ 3*u+5*x) (hl : x*(2*u+x)+4 ≤ 2*e+3*x)
    (h₁ : 18*e ≤ a*(a+24)) (h₂ : 34*e ≤ a*(a+80))
    (hf : x+3 ≤ u → ∀ t b, t+3 = u+x → a ≤ b → t ≤ b → t*e + b ≤ b^2) : False := by
  by_cases h : x+3 ≤ u
  · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (show 31 ≤ u by omega)
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hx
    let t := 31+y+z
    let b := max a t
    have hm := hf h t b (by unfold t;omega) (le_max_left _ _) (le_max_right _ _)
    have he := Nat.mul_le_mul_left (2*t) hl
    have hb : 2*b ≤ 102+3*y+5*z := by unfold b t;omega
    have hq := Nat.mul_le_mul hb hb
    have hp := Nat.zero_le (140*y+3390*z+3*y^2+236*y*z+167*z^2+4*y^2*z+6*y*z^2+2*z^3)
    unfold t at hm he
    nlinarith only [hm,he,hq,hp,Nat.zero_le b]
  by_cases hsmall : u ≤ 13
  · have ha' : a ≤ 3*x := by omega
    have hh : a*(a+24) ≤ 3*x*(3*x+24) := Nat.mul_le_mul ha' (by omega)
    nlinarith only [hh,h₁,hl,Nat.mul_le_mul_left x hu,Nat.zero_le x]
  have ha' : a ≤ 4*x := by omega
  have hh : a*(a+80) ≤ 4*x*(4*x+80) := Nat.mul_le_mul ha' (by omega)
  nlinarith only [hh,h₂,hl,Nat.mul_le_mul_left x (show 14 ≤ u by omega),Nat.zero_le x]

theorem Largest.above_order (h : Largest X S U) {x : ℕ} (hg : Good X k)
    (hab : Above X S k) (hk : 57 ≤ k) (hs : 2*#S < 5*k) (he : k+1 = #U+x) :
    x ≤ 2 := by
  have hu := h.above_seven hab hk hs
  have ha := card_sdiff_add_card_eq_card h.sub
  have hb := h.attachments
  have hc := ec_cap X U
  have hf := h.no_four hu
  unfold Above at hab
  rw [expand X h.sub] at hab
  by_contra! hx
  have hl : x*(2*#U+x)+4 ≤ 2*ec X (S \ U)+3*x := by
    nlinarith [tri_twice (k+1), tri_twice #U, congrArg (· ^ 2) he]
  have h₂ : 34*ec X (S \ U) ≤ #(S \ U)*(#(S \ U)+80) :=
    by nlinarith only [hf.edge_bound 9]
  apply upper_gap hu hx (by omega) (by omega : 2*#(S \ U)+6 ≤ 3*#U+5*x) hl hf.bound5 h₂
  intro hxs t b ht hb' htb
  have thin : Thin X (S \ U) t := by
    intro W hw hp hl'
    by_cases hsmall : #W + 4 ≤ #U + 1
    · exact h.no_small (l := 4) le_rfl h.rich.2 hw hp (by omega)
    have hd : Disjoint U W := disjoint_left.mpr fun _ ha he => (mem_sdiff.mp (hw he)).2 ha
    exact no_union hg h.rich hd (by omega) (by omega)
  exact thin.padded (by omega) htb hb'

theorem Largest.outer_sparse (h : Largest X S U) (hg : Good X k)
    (he : k ≤ #U+1) : Thin X (S \ U) (k-2) := by
  intro W hw hp hl hW
  have h3 := hW.size hp
  have hd : Disjoint U W := disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp (hw h₂)).2 h₁
  exact no_union hg h.rich hd (by omega) (by omega) hW

theorem Largest.above_two (h : Largest X S U) (hg : Good X k) (hc : Above X S k)
    (hk : 57 ≤ k) (hs : 2*#S < 5*k) (he : #U+1 = k) : False := by
  have ha := card_sdiff_add_card_eq_card h.sub
  have ht := h.outer_sparse hg he.ge
  have hcap := ht.sparse_slack (b := 5) (by omega) (by omega) (by omega)
  have hb := ec_cap X U
  have ho := h.attachments
  unfold Above at hc
  rw [expand X h.sub, ← he, tri_step, tri_step] at hc
  omega

end Stars614

/-! ## Exact minimum below the five-halves transition -/

namespace Stars614
variable {V : Type} [DecidableEq V] {X : Finset (Sym2 V)} {S U : Finset V} {k n : ℕ}

theorem Largest.one_correction (h : Largest X S U) (hg : Good X k)
    (hc : Above X S k) (hk : 57 ≤ k) (hs : 2*#S < 5*k) (he : #U = k) : False := by
  have ha := card_sdiff_add_card_eq_card h.sub
  have hb := ec_cap X U
  have ho := h.attachments
  have ht := h.outer_sparse hg (by omega)
  have hlim := ht.sparse_slack (b := 4) (by omega) (by omega) (by omega)
  unfold Above at hc
  rw [expand X h.sub, ← he, tri_step] at hc
  have hf : tri #U + 3 ≤ ec X U + #U := by omega
  have hd : Disjoint U (S \ U) := disjoint_sdiff_self_right
  have hh : ∀ T ⊆ S \ U, 0 < #T → #T ≤ k-7 → ¬ relSupport X U T := by
    intro T hT hp hl hr
    have hn := h.no_excess hg hf he.ge hT (by omega)
    exact Nat.not_lt_of_ge hn (hr.excess hp (ht.sub hT) (by omega))
  have hm := relative_budget (b := 12) ht (by omega) (by omega) (by omega : 2*#(S \ U)+4 ≤
    3*(k-7)+2*12) h.outer hd hh
  omega

theorem Largest.zero_correction (h : Largest X S U) (hg : Good X k)
    (hc : Above X S k) (hk : 57 ≤ k) (hs : 2*#S < 5*k) (he : #U = k+1) : False := by
  have ha := card_sdiff_add_card_eq_card h.sub
  have hb := ec_cap X U
  have ho := h.attachments
  have ht := h.outer_sparse hg (by omega)
  have hlim := ht.sparse_slack (b := 4) (by omega) (by omega) (by omega)
  have hsum := expand X h.sub
  unfold Above at hc
  rw [← he] at hc
  have hf : Thick X U := by unfold Thick;omega
  have hd : Disjoint U (S \ U) := disjoint_sdiff_self_right
  have hh : ∀ T ⊆ S \ U, 0 < #T → #T ≤ k-7 → ¬ relSupport X U T := by
    intro T hT hp hl
    exact h.no_short hg he hf hT hp (by omega)
  have hm := relative_budget (b := 12) ht (by omega) (by omega) (by omega : 2*#(S \ U)+4 ≤
    3*(k-7)+2*12) h.outer hd hh
  have hdense : tri #U + 3 ≤ ec X U + #U := by omega
  have hT := h.dense_thin hdense
  have hA := hT.sparse (by omega)
  obtain ⟨T,hsub,hp,hl,hr⟩ := short_weighted h.sub (by omega) hA
  have hn := h.no_excess hg hdense (by omega) hsub (by omega)
  exact Nat.not_lt_of_ge hn (hr.excess hp (hT.sub hsub) (by omega))

theorem upper_first (hg : Good X k) (hk : 57 ≤ k) (hs : 2*#S < 5*k) :
    ec X S + (k+1) ≤ tri (k+1) + #S + 1 := by
  by_contra! hn
  have hab : Above X S k := by unfold Above;omega
  obtain ⟨U,h⟩ := exists_largest X S
  have hr : #U ≤ k+1 := by
    by_contra! hb
    obtain ⟨T,_,ht,hT⟩ := h.rich.2 (k+2) (by omega) (by omega)
    exact no_support hg ht hT
  have hx := h.above_order (x := k+1-#U) hg hab hk hs (by omega)
  rcases (show #U = k+1 ∨ #U = k ∨ #U+1 = k by omega) with he|he|he
  · exact h.zero_correction hg hab hk hs he
  · exact h.one_correction hg hab hk hs he
  · exact h.above_two hg hab hk hs he

theorem exact_first (hk : 57 ≤ k) (hl : 2*k+1 ≤ n) (hu : 2*n < 5*k) :
    IsLeast (costs n k) (joinSize n k - 1) := by
  constructor
  · obtain ⟨X,hx,hg,he⟩ := Flower.beyond (by omega : 2 ≤ k) hl
    exact ⟨X,hx,by omega,hg⟩
  rintro m ⟨X,hx,hm,hg⟩
  have hn : #(univ : Finset (Fin n)) = n := by simp
  have hb := upper_first (S := univ) hg hk (by omega)
  have hc := card_sdiff_add_card_eq_card hx
  rw [pair_count,hn] at hc
  unfold ec at hb
  have := join_arith (k := k) (n := n) (by omega)
  omega

open SimpleGraph
open scoped Classical

/-- The exact first correction after the Erdős–Reid–Schelp–Staton band.
The upper endpoint is excluded. -/
theorem first_correction (hk : 57 ≤ k) (hl : 2*k+1 ≤ n) (hu : 2*n < 5*k) :
    IsLeast {m : ℕ | ∃ G : SimpleGraph (Fin n), #G.edgeFinset = m ∧
      ∀ s : Finset (Fin n), #s = k+2 → ∃ v : s, k ≤ (G.induce (s : Set (Fin n))).degree v}
      ((n-(k+1))*k + (n-(k+1)).choose 2 - 1) := by
  rw [graph_costs]
  exact exact_first hk hl hu

end Stars614

/-! ## The complement upper bound at the transition -/

namespace Stars614
variable {V : Type} [DecidableEq V] {X : Finset (Sym2 V)} {S U T : Finset V} {k : ℕ}

/-- Account for the missing diagonal in the common-neighbor bound. -/
theorem moment_off_diagonal
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → #(common X S x y) ≤ 4) :
    (∑ v ∈ S, #(holes X S v) ^ 2) + #S*4 ≤ 4 * #S ^ 2 + ∑ v ∈ S, #(holes X S v) := by
  rw [moment]
  have step (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      #(common X S x y) + (if x = y then 4 else 0) ≤ 4 + if x = y then #(holes X S x) else 0 := by
    by_cases e : x = y
    · subst y
      have hc : common X S x x ⊆ holes X S x := by
        intro v hv
        obtain ⟨hs, ha, _⟩ := mem_filter.mp hv
        obtain ⟨_, hne, hn⟩ := (mem_holes X).mp ha
        exact (mem_holes X).mpr ⟨hs, hne.symm, Sym2.eq_swap ▸ hn⟩
      simp only [if_true]
      have := card_le_card hc
      omega
    · simpa [e] using h x hx y hy e
  have hh := sum_le_sum (s := S) fun x hx => sum_le_sum (s := S) fun y hy => step x hx y hy
  simp [sum_add_distrib] at hh
  nlinarith only [hh]

def AboveTwo (X : Finset (Sym2 V)) (S : Finset V) (k : ℕ) :=
  tri (k+1) + #S + 3 ≤ ec X S + (k+1)

theorem Largest.twoup_seven (h : Largest X S U) (hc : AboveTwo X S k)
    (hk : 57 ≤ k) (hs : 2*#S ≤ 5*k+1) : 7 ≤ #U := by
  by_contra! hu
  have cn (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hn : x ≠ y) :
      #(common X S x y) ≤ 4 := by
    by_contra! hbig
    obtain ⟨W, hw, hW, hs'⟩ := rich_seven hx hy hn hbig
    have := h.bound W hw hs'
    omega
  have hz (d : ℕ) : 50*d ≤ d^2 + 625 := by
    zify
    nlinarith [sq_nonneg ((d : ℤ) - 25)]
  have hh := sum_le_sum (s := S) (fun v _ => hz #(holes X S v))
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at hh
  have ht := moment_off_diagonal cn
  rw [show ∑ v ∈ S, #(holes X S v) = 2 * ec X S from twice_ec X S] at hh ht
  have hb : 98 * ec X S ≤ #S * (4 * #S + 621) := by nlinarith only [hh, ht]
  unfold AboveTwo at hc
  have hm : 2*#S*(4*#S+523) ≤ (5*k+1)*(10*k+525) := Nat.mul_le_mul (by omega) (by omega)
  have hp : 57*k ≤ k*k := Nat.mul_le_mul_right k hk
  nlinarith only [hm, hb, hc, tri_twice (k+1), hp, hk]

theorem twoup_gap {a u x e : ℕ} (hu : 7 ≤ u) (hx : 3 ≤ x) (hr : 58 ≤ u+x)
    (ha : 2*a+4 ≤ 3*u+5*x) (hl : x*(2*u+x)+6 ≤ 2*e+3*x)
    (h₁ : 18*e ≤ a*(a+24)) (h₂ : 34*e ≤ a*(a+80))
    (hf : x+3 ≤ u → ∀ t b, t+3 = u+x → a ≤ b → t ≤ b → t*e + b ≤ b^2) : False := by
  by_cases h : x+3 ≤ u
  · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (show 31 ≤ u by omega)
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hx
    let t := 31+y+z
    let b := max a t
    have hm := hf h t b (by unfold t;omega) (le_max_left _ _) (le_max_right _ _)
    have he := Nat.mul_le_mul_left (2*t) hl
    have hb : 2*b ≤ 104+3*y+5*z := by unfold b t;omega
    have hq := Nat.mul_le_mul hb hb
    have hp := Nat.zero_le (132*y+3374*z+3*y^2+236*y*z+167*z^2+4*y^2*z+6*y*z^2+2*z^3)
    unfold t at hm he
    nlinarith only [hm,he,hq,hp,Nat.zero_le b]
  by_cases hsmall : u ≤ 13
  · have ha' : a ≤ 3*x := by omega
    have hh : a*(a+24) ≤ 3*x*(3*x+24) := Nat.mul_le_mul ha' (by omega)
    nlinarith only [hh,h₁,hl,Nat.mul_le_mul_left x hu,Nat.zero_le x]
  have ha' : a ≤ 4*x+1 := by omega
  have hh : a*(a+80) ≤ (4*x+1)*(4*x+81) := Nat.mul_le_mul ha' (by omega)
  nlinarith only [hh,h₂,hl,Nat.mul_le_mul_left x (show 14 ≤ u by omega),Nat.zero_le x]

theorem Largest.twoup_order (h : Largest X S U) {x : ℕ} (hg : Good X k)
    (hab : AboveTwo X S k) (hk : 57 ≤ k) (hs : 2*#S ≤ 5*k+1) (he : k+1 = #U+x) :
    x ≤ 2 := by
  have hu := h.twoup_seven hab hk hs
  have ha := card_sdiff_add_card_eq_card h.sub
  have hb := h.attachments
  have hc := ec_cap X U
  have hf := h.no_four hu
  unfold AboveTwo at hab
  rw [expand X h.sub] at hab
  by_contra! hx
  have hl : x*(2*#U+x)+6 ≤ 2*ec X (S \ U)+3*x := by
    nlinarith [tri_twice (k+1), tri_twice #U, congrArg (· ^ 2) he]
  have h₂ : 34*ec X (S \ U) ≤ #(S \ U)*(#(S \ U)+80) :=
    by nlinarith only [hf.edge_bound 9]
  apply twoup_gap hu hx (by omega) (by omega : 2*#(S \ U)+4 ≤ 3*#U+5*x) hl hf.bound5 h₂
  intro hxs t b ht hb' htb
  have thin : Thin X (S \ U) t := by
    intro W hw hp hl'
    by_cases hsmall : #W + 4 ≤ #U + 1
    · exact h.no_small (l := 4) le_rfl h.rich.2 hw hp (by omega)
    have hd : Disjoint U W := disjoint_left.mpr fun _ ha he => (mem_sdiff.mp (hw he)).2 ha
    exact no_union hg h.rich hd (by omega) (by omega)
  exact thin.padded (by omega) htb hb'

theorem Largest.no_short_both (h : Largest X S U) (hg : Good X k)
    (he : k ≤ #U) (hu : #U ≤ k+1) (hf : Thick X U) (hT : T ⊆ S \ U)
    (hp : 0 < #T) (hm : #T + 9 ≤ k+2) : ¬ relSupport X U T := by
  intro ht
  obtain ⟨W,hw,hW⟩ := shrink (ht.excess hp ((h.outer_sparse hg (by omega)).sub hT) (by omega))
  have ho := fun v (hv : v ∈ W) => h.outer v (hT (hw hv))
  have hw2 := hW.size ho
  have hd : Disjoint U W := disjoint_left.mpr fun _ hv hv' => (mem_sdiff.mp (hT (hw hv'))).2 hv
  have hle := card_le_card hw
  obtain ⟨P,hp,hc,hpw⟩ := hW.thick_fill hd ho hf h.rich.full
    (q := k+2-#W) (by omega) (by omega)
  have heq := card_union_of_disjoint (Disjoint.mono_left hp hd)
  exact no_support hg (show #(P ∪ W) = k+2 by omega) hpw

theorem min_three_count (hs : U ⊆ S) (hm : ∀ v ∈ S, 3 ≤ #(holes X S v)) :
    3 * #(S \ U) ≤ 2 * ec X (S \ U) + cut X (S \ U) U := by
  have h := sum_le_sum (s := S \ U) (fun v hv => hm v (mem_sdiff.mp hv).1)
  rw [sum_const, smul_eq_mul, mul_comm] at h
  have hh := cut_right X (S \ U) (show Disjoint (S \ U) U from disjoint_sdiff_self_left)
  rw [sdiff_union_of_subset hs,twice_ec] at hh
  rw [← hh]
  exact h

theorem upper_transition (hg : Good X k) (hk : 57 ≤ k) (hs : 2*#S ≤ 5*k+1) :
    ec X S + (k+1) ≤ tri (k+1) + #S + 2 := by
  by_contra! hn
  have hab : AboveTwo X S k := by unfold AboveTwo;omega
  have hl : 5*k ≤ 2*#S := by
    by_contra! h
    have := upper_first (S := S) hg hk h
    omega
  have hm (v) (hv : v ∈ S) : 3 ≤ #(holes X S v) := by
    have he := card_erase_add_one hv
    have hh := upper_first (S := S.erase v) hg hk (by omega)
    have := ec_erase X hv
    omega
  obtain ⟨U,h⟩ := exists_largest X S
  have hr : #U ≤ k+1 := by
    by_contra! hb
    obtain ⟨T,_,ht,hT⟩ := h.rich.2 (k+2) (by omega) (by omega)
    exact no_support hg ht hT
  have hx := h.twoup_order (x := k+1-#U) hg hab hk hs (by omega)
  have ha := card_sdiff_add_card_eq_card h.sub
  have ht := h.outer_sparse hg (by omega)
  have hb := ht.sparse_slack (b := 6) (by omega) (by omega) (by omega)
  have hc := ec_cap X U
  have ho := h.attachments
  rw [expand X h.sub] at hn
  have hu : k ≤ #U := by
    by_contra! hz
    rw [show k+1 = #U+1+1 by omega,tri_step,tri_step] at hn
    omega
  have hf : Thick X U := by
    unfold Thick
    rcases (show #U = k ∨ #U = k+1 by omega) with he|he
    · rw [← he,tri_step] at hn
      omega
    rw [← he] at hn
    omega
  have hd : Disjoint U (S \ U) := disjoint_sdiff_self_right
  have he := relative_budget (b := 13) ht (by omega) (by omega)
    (by omega : 2*#(S \ U)+4 ≤ 3*(k-7)+2*13) h.outer hd
    (fun _ hs' hp hq => h.no_short_both hg hu hr hf hs' hp (by omega))
  have := min_three_count h.sub hm
  omega

end Stars614

/-! ## Theta construction and propagation along a path -/

namespace Stars614.Theta
variable {n k a b c p q : ℕ} {v w : Fin n} {S : Finset (Fin n)}

def strand (p q x y : ℕ) : Prop :=
  (p ≤ x ∧ x < q ∧ p ≤ y ∧ y < q ∧ (x+1 = y ∨ y+1 = x)) ∨
  (x = 0 ∧ y = p) ∨ (y = 0 ∧ x = p) ∨
  (x = 1 ∧ y+1 = q) ∨ (y = 1 ∧ x+1 = q)

def link (a b c k x y : ℕ) : Prop :=
  strand 2 a x y ∨ strand a b x y ∨ strand b c x y ∨
  (c ≤ x ∧ x ≤ c+k ∧ c ≤ y ∧ y ≤ c+k) ∨
  (x = c ∧ (y = 0 ∨ c+k < y)) ∨ (y = c ∧ (x = 0 ∨ c+k < x))

theorem strand_flip {x y : ℕ} (h : strand p q x y) : strand p q y x := by
  unfold strand at *
  tauto

theorem symmetric {x y : ℕ} (h : link a b c k x y) : link a b c k y x := by
  rcases h with h|h|h|h|h|h
  · exact Or.inl (strand_flip h)
  · exact Or.inr (Or.inl (strand_flip h))
  · exact Or.inr (Or.inr (Or.inl (strand_flip h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

instance (a b c k x y : ℕ) : Decidable (link a b c k x y) := by
  unfold link strand
  infer_instance

def graph (n a b c k : ℕ) : Finset (Sym2 (Fin n)) :=
  (pairs univ).filter fun e => ¬∃ x y : Fin n, e = s(x,y) ∧ link a b c k x y

theorem valid (n a b c k : ℕ) : graph n a b c k ⊆ pairs univ := filter_subset _ _

theorem hole :
    w ∈ holes (graph n a b c k) S v ↔ w ∈ S ∧ w ≠ v ∧ link a b c k v w := by
  rw [mem_holes]
  refine and_congr_right fun _ => and_congr_right fun hn => ?_
  have hp : s(v,w) ∈ pairs univ := mem_pairs.mpr ⟨mem_univ _,mem_univ _,hn.symm⟩
  simp only [graph,mem_filter,hp,true_and,not_not]
  constructor
  · rintro ⟨x,y,he,h⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    · exact symmetric h
  · exact fun h => ⟨v,w,rfl,h⟩

def seg (n p q : ℕ) := (univ : Finset (Fin n)).filter fun v => p ≤ v.val ∧ v.val < q

@[simp] theorem in_seg : v ∈ seg n p q ↔ p ≤ v.val ∧ v.val < q := by simp [seg]

theorem seg_card (hq : q ≤ n) : #(seg n p q) = q-p := by
  have h : #(seg n p q) = #(Ico p q) := by
    refine card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ he => Fin.ext he) ?_
    · exact fun _ hi => mem_Ico.mpr (in_seg.mp hi)
    intro y hy
    have h := mem_Ico.mp hy
    exact ⟨⟨y,by omega⟩,in_seg.mpr h,rfl⟩
  rw [h,Nat.card_Ico]

theorem split_count (S : Finset (Fin n)) (hp : p ≤ q) {r : ℕ} (hq : q ≤ r) :
    #(S ∩ seg n p r) = #(S ∩ seg n p q) + #(S ∩ seg n q r) := by
  have he : S ∩ seg n p r = (S ∩ seg n p q) ∪ (S ∩ seg n q r) := by
    ext x
    simp only [mem_union,mem_inter,in_seg]
    grind
  have hd : Disjoint (S ∩ seg n p q) (S ∩ seg n q r) :=
    disjoint_left.mpr fun x hx hy =>
      Nat.not_lt_of_ge (in_seg.mp (mem_inter.mp hy).2).1 (in_seg.mp (mem_inter.mp hx).2).2
  rw [he,card_union_of_disjoint hd]

structure Params (n a b c k : ℕ) : Prop where
  ha : 2 < a
  hb : a < b
  hc : b < c
  hn : c+k < n

def Arm (a b c p q : ℕ) := p = 2 ∧ q = a ∨ p = a ∧ q = b ∨ p = b ∧ q = c

theorem Arm.bounds (h : Params n a b c k) (ha : Arm a b c p q) :
    2 ≤ p ∧ p < q ∧ q ≤ c := by
  obtain ⟨_,_,_,_⟩ := h
  unfold Arm at ha
  omega

theorem strand_in {x y : ℕ} (hp : 2 ≤ p) (hx : p ≤ x ∧ x < q) :
    strand p q x y ↔ y = (if x = p then 0 else x-1) ∨ y = (if x+1 = q then 1 else x+1) := by
  unfold strand
  split <;> split <;> omega

theorem strand_out {x y : ℕ} (hx : 2 ≤ x) (hp : p < q) (ho : x < p ∨ q ≤ x) :
    ¬strand p q x y := by unfold strand;omega

theorem arm_link (h : Params n a b c k) (ha : Arm a b c p q) {x y : ℕ}
    (hx : p ≤ x ∧ x < q) :
    link a b c k x y ↔ y = (if x = p then 0 else x-1) ∨ y = (if x+1 = q then 1 else x+1) := by
  obtain ⟨_,_,_,_⟩ := h
  rw [← strand_in (by unfold Arm at ha;omega : 2 ≤ p) hx]
  have h1 : ¬(c ≤ x ∧ x ≤ c+k ∧ c ≤ y ∧ y ≤ c+k) := by unfold Arm at ha;omega
  have h2 : ¬(x = c ∧ (y = 0 ∨ c+k < y)) := by unfold Arm at ha;omega
  have h3 : ¬(y = c ∧ (x = 0 ∨ c+k < x)) := by unfold Arm at ha;omega
  simp only [link,h1,h2,h3,or_false]
  rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [or_iff_left]
    exact not_or.mpr ⟨strand_out (by omega) (by omega) (by omega),
      strand_out (by omega) (by omega) (by omega)⟩
  · rw [or_iff_right (strand_out (by omega) (by omega) (by omega)),
      or_iff_left (strand_out (by omega) (by omega) (by omega))]
  · rw [or_iff_right (strand_out (by omega) (by omega) (by omega)),
      or_iff_right (strand_out (by omega) (by omega) (by omega))]

theorem arm_neighbors (h : Params n a b c k) (ha : Arm a b c p q)
    (hv : v ∈ seg n p q) {w : Fin n} :
    w ∈ holes (graph n a b c k) univ v ↔
    w.val = (if v.val = p then 0 else v.val-1) ∨ w.val = (if v.val+1 = q then 1 else v.val+1) := by
  have := ha.bounds h
  have hi := in_seg.mp hv
  rw [hole,arm_link h ha hi]
  simp only [mem_univ,true_and,Ne,Fin.ext_iff]
  split <;> split <;> omega

theorem arm_degree (h : Params n a b c k) (ha : Arm a b c p q) (hv : v ∈ seg n p q) :
    #(holes (graph n a b c k) univ v) = 2 := by
  have := ha.bounds h
  have hi := in_seg.mp hv
  have hn := h.hn
  let x : Fin n := ⟨if v.val = p then 0 else v.val-1,by split <;> omega⟩
  let y : Fin n := ⟨if v.val+1 = q then 1 else v.val+1,by split <;> omega⟩
  have hd : x ≠ y := by simp only [Ne,Fin.ext_iff,x,y];split <;> split <;> omega
  have he : holes (graph n a b c k) univ v = {x,y} := by
    ext w
    rw [arm_neighbors h ha hv,mem_insert,mem_singleton,Fin.ext_iff,Fin.ext_iff]
  rw [he,card_pair hd]

theorem adjacent (h : Params n a b c k) (ha : Arm a b c p q)
    (hs : Supported (graph n a b c k) S) (hv : v ∈ S) (hp : v ∈ seg n p q)
    (hw : w.val = (if v.val = p then 0 else v.val-1) ∨
        w.val = (if v.val+1 = q then 1 else v.val+1)) : w ∈ S := by
  have he : holes (graph n a b c k) S v = holes (graph n a b c k) univ v :=
    eq_of_subset_of_card_le (holes_mono _ (subset_univ _) v)
      ((arm_degree h ha hp).trans_le (hs v hv))
  apply holes_sub _ _ _ (he.symm ▸ ((arm_neighbors h ha hp).mpr hw) :
    w ∈ holes (graph n a b c k) S v)

theorem force_arm (h : Params n a b c k) (ha : Arm a b c p q)
    (hs : Supported (graph n a b c k) S) (hv : v ∈ S) (hp : v ∈ seg n p q) :
    seg n p q ⊆ S := by
  have hi := in_seg.mp hp
  have hb := ha.bounds h
  have hn := h.hn
  have left (j : ℕ) (hj : j ≤ v.val) (hp' : p ≤ j) : ∀ w : Fin n, w.val = j → w ∈ S := by
    induction hj using Nat.decreasingInduction with
    | self => rintro w hw; exact (Fin.ext hw : w = v).symm ▸ hv
    | of_succ j h' ih =>
      intro w hw
      let x : Fin n := ⟨j+1,by omega⟩
      have hx : x.val = j+1 := rfl
      apply adjacent h ha hs (ih (by omega) x rfl) (in_seg.mpr (by omega))
      exact Or.inl (by rw [if_neg (by omega)];omega)
  intro w hw
  have hw' := in_seg.mp hw
  have right (j : ℕ) (hj : v.val ≤ j) (hle : j < q) : ∀ w : Fin n, w.val = j → w ∈ S := by
    induction j, hj using Nat.le_induction with
    | base => rintro w hw; exact (Fin.ext hw : w = v).symm ▸ hv
    | succ j hj ih =>
      intro y hy
      let x : Fin n := ⟨j,by omega⟩
      have hx : x.val = j := rfl
      apply adjacent h ha hs (ih (by omega) x rfl) (in_seg.mpr (by omega))
      exact Or.inr (by rw [if_neg (by omega)];omega)
  rcases le_total w.val v.val with h'|h'
  · exact left _ h' hw'.1 _ rfl
  · exact right _ h' hw'.2 _ rfl

end Stars614.Theta

/-! ## The clique and the two endpoints of the paths -/

namespace Stars614.Theta
variable {n k a b c p q : ℕ} {v w : Fin n} {S : Finset (Fin n)}

/-- If a supported set uses any part of an arm, it uses both endpoints. -/
theorem both_ends (h : Params n a b c k) (ha : Arm a b c p q)
    (hs : Supported (graph n a b c k) S) (hv : v ∈ S) (hp : v ∈ seg n p q) :
    seg n 0 2 ⊆ S := by
  have hfull := force_arm h ha hs hv hp
  have hb := ha.bounds h
  have hn := h.hn
  let x : Fin n := ⟨p,by omega⟩
  let y : Fin n := ⟨q-1,by omega⟩
  have hx : x.val = p := rfl
  have hy : y.val = q-1 := rfl
  have hxp : x ∈ seg n p q := in_seg.mpr (by omega)
  have hyp : y ∈ seg n p q := in_seg.mpr (by omega)
  intro z hz
  have := in_seg.mp hz
  by_cases he : z.val = 0
  · exact adjacent h ha hs (hfull hxp) hxp (Or.inl (by rw [if_pos hx,he]))
  exact adjacent h ha hs (hfull hyp) hyp (Or.inr (by rw [if_pos (by omega)];omega))

theorem arm_count (h : Params n a b c k) (ha : Arm a b c p q)
    (hs : Supported (graph n a b c k) S) :
    #(S ∩ seg n p q) = 0 ∨ #(S ∩ seg n p q) = q-p := by
  by_cases he : #(S ∩ seg n p q) = 0
  · exact Or.inl he
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
  have hb := ha.bounds h
  have hn := h.hn
  obtain ⟨hv,hp⟩ := mem_inter.mp hv
  have hfull := force_arm h ha hs hv hp
  exact Or.inr (by rw [inter_eq_right.mpr hfull,seg_card (by omega)])

theorem inner (h : Params n a b c k) {x y : ℕ} (hx : c ≤ x) :
    link a b c k x y ↔ (x ≤ c+k ∧ c ≤ y ∧ y ≤ c+k) ∨
    (x = c ∧ (y = 0 ∨ c+k < y)) ∨ (y = c ∧ c+k < x) := by
  obtain ⟨_,_,_,_⟩ := h
  have e1 : ¬strand 2 a x y := strand_out (by omega) (by omega) (by omega)
  have e2 : ¬strand a b x y := strand_out (by omega) (by omega) (by omega)
  have e3 : ¬strand b c x y := strand_out (by omega) (by omega) (by omega)
  simp only [link,e1,e2,e3,false_or,hx,true_and,show x ≠ 0 by omega]

theorem clique_only (h : Params n a b c k) (hs : Supported (graph n a b c k) S)
    (hv : v ∈ S) : v.val ≤ c+k := by
  by_contra! he
  have hh : #(holes (graph n a b c k) S v) ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    rw [hole,inner h (by omega)] at hx hy
    apply Fin.ext
    omega
  have := hs v hv
  omega

theorem clique_count (h : Params n a b c k) (hs : Supported (graph n a b c k) S) :
    #(S ∩ seg n c n) ≤ k+1 ∧ (#(S ∩ seg n c n) = 0 ∨ 3 ≤ #(S ∩ seg n c n)) := by
  have hn := h.hn
  have hsub : S ∩ seg n c n ⊆ seg n c (c+k+1) := by
    intro x hx
    have h₁ := clique_only h hs (mem_inter.mp hx).1
    have h₂ := in_seg.mp (mem_inter.mp hx).2
    exact in_seg.mpr (by omega)
  have hh := card_le_card hsub
  rw [seg_card (by omega)] at hh
  refine ⟨by omega,?_⟩
  by_cases hp : #(S ∩ seg n c n) = 0
  · exact Or.inl hp
  have hv : ∃ x ∈ S, c < x.val := by
    by_contra! hr
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hp)
    obtain ⟨hx,hxc⟩ := mem_inter.mp hx
    have h' := in_seg.mp hxc
    have hx' := hr x hx
    have hl : #(holes (graph n a b c k) S x) ≤ 1 := by
      apply card_le_one.mpr
      intro y hy z hz
      rw [hole,inner h h'.1] at hy hz
      have h₁ := hr y hy.1
      have h₂ := hr z hz.1
      simp only [Ne,Fin.ext_iff] at hy hz
      exact Fin.ext (by omega)
    have := hs x hx
    omega
  obtain ⟨x,hx,ht⟩ := hv
  have hlt := clique_only h hs hx
  have ha : holes (graph n a b c k) S x ⊆ (S ∩ seg n c n).erase x := by
    intro y hy
    rw [hole,inner h ht.le] at hy
    exact mem_erase.mpr ⟨hy.2.1,mem_inter.mpr ⟨hy.1,in_seg.mpr (by omega)⟩⟩
  have hh' := (hs x hx).trans (card_le_card ha)
  rw [card_erase_of_mem (mem_inter.mpr ⟨hx,in_seg.mpr (by omega)⟩)] at hh'
  exact Or.inr (by omega)

theorem has_path (h : Params n a b c k) (hs : Supported (graph n a b c k) S)
    (hk : #S = k+2) : ∃ v ∈ S, 2 ≤ v.val ∧ v.val < c := by
  by_contra! he
  have hle := (clique_count h hs).1
  have hn : ¬ S ⊆ seg n c n := by intro hh;rw [inter_eq_left.mpr hh] at hle;omega
  obtain ⟨x,hx,he'⟩ := not_subset.mp hn
  rw [in_seg] at he'
  have hx' := he x hx
  have hb : x.val < 2 := by omega
  have hl : #(holes (graph n a b c k) S x) ≤ 1 := by
    apply card_le_one.mpr
    have hlim (y : Fin n) (hy : y ∈ holes (graph n a b c k) S x) : y.val = c := by
      have hy' := hole.mp hy
      have hr := he y hy'.1
      have hh := hy'.2.2
      obtain ⟨_,_,_,_⟩ := h
      unfold link strand at hh
      omega
    intro y hy z hz
    exact Fin.ext ((hlim y hy).trans (hlim z hz).symm)
  have := hs x hx
  omega

theorem hubs (h : Params n a b c k) (hs : Supported (graph n a b c k) S)
    (hk : #S = k+2) : seg n 0 2 ⊆ S := by
  obtain ⟨v,hv,h₁,h₂⟩ := has_path h hs hk
  by_cases ha : v.val < a
  · exact both_ends h (Or.inl ⟨rfl,rfl⟩) hs hv (in_seg.mpr (by omega))
  by_cases hb : v.val < b
  · exact both_ends h (Or.inr (Or.inl ⟨rfl,rfl⟩)) hs hv (in_seg.mpr (by omega))
  exact both_ends h (Or.inr (Or.inr ⟨rfl,rfl⟩)) hs hv (in_seg.mpr (by omega))

end Stars614.Theta

/-! ## A supported set cannot have the forbidden size -/

namespace Stars614.Theta
variable {n k a b c p q : ℕ} {v w : Fin n} {S : Finset (Fin n)}

theorem at_least_two (h : Params n a b c k) (hs : Supported (graph n a b c k) S)
    (hk : #S = k+2) :
    (0 < #(S ∩ seg n 2 a) ∧ 0 < #(S ∩ seg n a b)) ∨
    (0 < #(S ∩ seg n 2 a) ∧ 0 < #(S ∩ seg n b c)) ∨
    (0 < #(S ∩ seg n a b) ∧ 0 < #(S ∩ seg n b c)) := by
  have hh := hubs h hs hk
  obtain ⟨ha,hb,hc,hn⟩ := h
  let z : Fin n := ⟨1,by omega⟩
  have hz : z.val = 1 := rfl
  have ht (v) (hv : v ∈ holes (graph n a b c k) S z) :
      (v.val+1 = a ∧ 0 < #(S ∩ seg n 2 a)) ∨
      (v.val+1 = b ∧ 0 < #(S ∩ seg n a b)) ∨
      (v.val+1 = c ∧ 0 < #(S ∩ seg n b c)) := by
    obtain ⟨hv,_,hl⟩ := hole.mp hv
    have h : v.val+1 = a ∨ v.val+1 = b ∨ v.val+1 = c := by
      unfold link strand at hl
      omega
    rcases h with h|h|h
    · exact Or.inl ⟨h,card_pos.mpr ⟨v,mem_inter.mpr ⟨hv,in_seg.mpr (by omega)⟩⟩⟩
    · exact Or.inr (Or.inl ⟨h,card_pos.mpr ⟨v,mem_inter.mpr ⟨hv,in_seg.mpr (by omega)⟩⟩⟩)
    · exact Or.inr (Or.inr ⟨h,card_pos.mpr ⟨v,mem_inter.mpr ⟨hv,in_seg.mpr (by omega)⟩⟩⟩)
  obtain ⟨v,hv,w,hw,he⟩ := one_lt_card.mp (hs z (hh (in_seg.mpr (by omega))))
  have h₁ := ht v hv
  have h₂ := ht w hw
  have hn' : v.val ≠ w.val := fun h' => he (Fin.ext h')
  omega

theorem good (h : Params n a b c k) (hk : 7 ≤ k)
    (ha : a = k/2+1) (hb : b = k) (hc : c+1 = k+(k+1)/2) :
    Good (graph n a b c k) k := by
  intro S hs
  by_contra! hh
  have hw : Supported (graph n a b c k) S := hh
  have hh' := hubs h hw hs
  have ht := at_least_two h hw hs
  have hA := arm_count h (Or.inl ⟨rfl,rfl⟩) hw
  have hB := arm_count h (Or.inr (Or.inl ⟨rfl,rfl⟩)) hw
  have hC := arm_count h (Or.inr (Or.inr ⟨rfl,rfl⟩)) hw
  have hD := clique_count h hw
  have hn := h.hn
  have h₀ : S ∩ seg n 0 n = S :=
    inter_eq_left.mpr (fun v _ => in_seg.mpr ⟨Nat.zero_le _,v.isLt⟩)
  have hsum := split_count S (p := 0) (q := 2) (r := n) (by omega) (by omega)
  rw [h₀,inter_eq_right.mpr hh',seg_card (by omega),
    split_count S (p := 2) (q := a) (r := n) (by omega) (by omega),
    split_count S (p := a) (q := b) (r := n) (by omega) (by omega),
    split_count S (p := b) (q := c) (r := n) (by omega) (by omega)] at hsum
  omega

end Stars614.Theta

/-! ## Counting the three paths, the clique and the bridge -/

namespace Stars614.Theta
variable {n k a b c p q : ℕ} {v w : Fin n} {S : Finset (Fin n)}

theorem three {A : Finset (Fin n)} {x y z : Fin n}
    (px : x ∈ A) (py : y ∈ A) (pz : z ∈ A) (hxy : x.val < y.val) (hyz : y.val < z.val) :
    3 ≤ #A := by
  have hsub : {x,y,z} ⊆ A := insert_subset px (insert_subset py (singleton_subset_iff.mpr pz))
  have hh := card_le_card hsub
  have h₁ : x ≠ y := by omega
  have h₂ : x ≠ z := by omega
  have h₃ : y ≠ z := by omega
  simpa [h₁,h₂,h₃] using hh

theorem hub_degree (h : Params n a b c k) (hv : v ∈ seg n 0 2) :
    3 ≤ #(holes (graph n a b c k) (seg n 2 c) v) := by
  have hsmall := in_seg.mp hv
  obtain ⟨ha,hb,hc,hn⟩ := h
  by_cases h0 : v.val = 0
  · let x : Fin n := ⟨2,by omega⟩
    let y : Fin n := ⟨a,by omega⟩
    let z : Fin n := ⟨b,by omega⟩
    have hx : x.val = 2 := rfl
    have hy : y.val = a := rfl
    have hz : z.val = b := rfl
    apply three (x := x) (y := y) (z := z) _ _ _ (by omega) (by omega)
    · exact hole.mpr ⟨in_seg.mpr (by omega),by omega,Or.inl (Or.inr (Or.inl ⟨h0,hx⟩))⟩
    · exact hole.mpr ⟨in_seg.mpr (by omega),by omega,
        Or.inr (Or.inl (Or.inr (Or.inl ⟨h0,hy⟩)))⟩
    · exact hole.mpr ⟨in_seg.mpr (by omega),by omega,
        Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨h0,hz⟩))))⟩
  let x : Fin n := ⟨a-1,by omega⟩
  let y : Fin n := ⟨b-1,by omega⟩
  let z : Fin n := ⟨c-1,by omega⟩
  have hx : x.val = a-1 := rfl
  have hy : y.val = b-1 := rfl
  have hz : z.val = c-1 := rfl
  have h1 : v.val = 1 := by omega
  apply three (x := x) (y := y) (z := z) _ _ _ (by omega) (by omega)
  · exact hole.mpr ⟨in_seg.mpr (by omega),by omega,
      Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1,by omega⟩))))⟩
  · exact hole.mpr ⟨in_seg.mpr (by omega),by omega,
      Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1,by omega⟩)))))⟩
  · exact hole.mpr ⟨in_seg.mpr (by omega),by omega,
      Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1,by omega⟩))))))⟩

theorem center_edges (h : Params n a b c k) :
    ec (graph n a b c k) (seg n c (c+k+1)) = tri (k+1) := by
  have hn := h.hn
  have ho : pairs (seg n c (c+k+1)) \ graph n a b c k = pairs (seg n c (c+k+1)) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ v w =>
      rw [mem_sdiff]
      refine ⟨And.left,fun he => ⟨he,?_⟩⟩
      obtain ⟨hv,hw,_⟩ := mem_pairs.mp he
      have hv' := in_seg.mp hv
      have hw' := in_seg.mp hw
      intro hb
      exact (mem_filter.mp hb).2 ⟨v,w,rfl,(inner h hv'.1).mpr (Or.inl (by omega))⟩
  rw [ec,ho,pair_count,seg_card (by omega),show c+k+1-c = k+1 by omega]

theorem rest_lower (h : Params n a b c k) :
    tri (k+1) + (n-(c+k+1)) + 1 ≤ ec (graph n a b c k) (univ \ seg n 2 c) := by
  let P := seg n 2 c
  let C := seg n c (c+k+1)
  let R := univ \ P
  have ha := h.ha
  have hb := h.hb
  have hc := h.hc
  have hn := h.hn
  let z : Fin n := ⟨1,by omega⟩
  let w : Fin n := ⟨c,by omega⟩
  have hz : z.val = 1 := rfl
  have hw : w.val = c := rfl
  have hsub : C ⊆ R := by
    intro x hx
    have := in_seg.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun hp => by have := in_seg.mp hp;omega⟩
  have hcut : #((R \ C).erase z) ≤ cut (graph n a b c k) (R \ C) C := by
    calc
      _ = ∑ _ ∈ (R \ C).erase z, (1 : ℕ) := by simp
      _ ≤ cut (graph n a b c k) ((R \ C).erase z) C := by
        apply sum_le_sum
        intro v hv
        have hv' : v.val = 0 ∨ c+k < v.val := by
          simp only [R,C,P,mem_erase,mem_sdiff,in_seg,Ne,Fin.ext_iff] at hv
          omega
        apply card_pos.mpr
        refine ⟨w,hole.mpr ⟨in_seg.mpr (by omega),by omega,?_⟩⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hw,hv'⟩))))
      _ ≤ _ := cut_le _ (erase_subset _ _) Subset.rfl
  have hsz : #(R \ C) + #C = #R := card_sdiff_add_card_eq_card hsub
  have hs : #P + #R = n := by
    have hh := card_sdiff_add_card_eq_card (subset_univ P)
    rw [card_univ,Fintype.card_fin] at hh
    exact (Nat.add_comm _ _).trans hh
  have hz' : z ∈ R \ C := by
    simp only [R,C,P,mem_sdiff,mem_univ,in_seg,true_and,hz]
    omega
  have he := expand (graph n a b c k) hsub
  have ecC : ec (graph n a b c k) C = tri (k+1) := center_edges h
  have hs1 : #P = c-2 := seg_card (by omega)
  have hs2 : #C = c+k+1-c := seg_card (by omega)
  rw [card_erase_of_mem hz'] at hcut
  change _ ≤ ec (graph n a b c k) R
  omega

theorem edges (h : Params n a b c k) :
    tri (k+1) + (n-(k+1)) + 2 ≤ ec (graph n a b c k) univ := by
  let P := seg n 2 c
  let R := univ \ P
  let X := graph n a b c k
  have ha := h.ha
  have hb := h.hb
  have hc := h.hc
  have hn := h.hn
  have hd : Disjoint P R := disjoint_sdiff_self_right
  have hu : P ∪ R = univ := union_sdiff_of_subset (subset_univ _)
  have hcut : 6 ≤ cut X P R := by
    have hh : seg n 0 2 ⊆ R := by
      intro v hv
      have hi := in_seg.mp hv
      exact mem_sdiff.mpr ⟨mem_univ _,fun h' => by have := in_seg.mp h';omega⟩
    rw [cut_comm X hd]
    apply le_trans _ (cut_le X hh (Subset.rfl : P ⊆ P))
    have hm := sum_le_sum (s := seg n 0 2) (fun v hv => hub_degree h hv)
    rw [sum_const,smul_eq_mul,seg_card (by omega)] at hm
    exact hm
  have ht : cut X P univ = 2*(c-2) := by
    calc
      _ = ∑ _ ∈ P, (2 : ℕ) := by
        apply sum_congr rfl
        intro v hv
        have hi := in_seg.mp hv
        by_cases h₁ : v.val < a
        · exact arm_degree h (Or.inl ⟨rfl,rfl⟩) (in_seg.mpr (by omega))
        by_cases h₂ : v.val < b
        · exact arm_degree h (Or.inr (Or.inl ⟨rfl,rfl⟩)) (in_seg.mpr (by omega))
        exact arm_degree h (Or.inr (Or.inr ⟨rfl,rfl⟩)) (in_seg.mpr (by omega))
      _ = _ := by rw [sum_const,smul_eq_mul,show #P = c-2 from seg_card (by omega),Nat.mul_comm]
  have hh := cut_right X P hd
  rw [hu,ht,twice_ec] at hh
  have he := ec_union X hd
  rw [hu] at he
  have hr : tri (k+1) + (n-(c+k+1)) + 1 ≤ ec X R := rest_lower h
  change _ ≤ ec X univ
  omega

end Stars614.Theta

/-! ## Exact minimum at the five-halves transition -/

namespace Stars614
variable {n k : ℕ}

theorem Theta.witness (hk : 7 ≤ k) (hn : 5*k ≤ 2*n) :
    ∃ X : Finset (Sym2 (Fin n)), X ⊆ pairs univ ∧ Good X k ∧
      #X+2 ≤ joinSize n k := by
  let a := k/2+1
  let c := k+(k+1)/2-1
  have hp : Params n a k c k := by unfold a c;constructor <;> omega
  have hx := valid n a k c k
  refine ⟨_,hx,good hp hk rfl rfl (by unfold c;omega),?_⟩
  have he := card_sdiff_add_card_eq_card hx
  have hl := edges hp
  rw [pair_count,card_univ,Fintype.card_fin] at he
  unfold ec at hl
  have := join_arith (n := n) (k := k) (by omega)
  omega

theorem exact_second (hk : 57 ≤ k) (hl : 5*k ≤ 2*n) (hu : 2*n ≤ 5*k+1) :
    IsLeast (costs n k) (joinSize n k - 2) := by
  have hm : ∀ m ∈ costs n k, joinSize n k - 2 ≤ m := by
    rintro m ⟨X,hx,hm,hg⟩
    have hn : #(univ : Finset (Fin n)) = n := by simp
    have hb := upper_transition (S := univ) hg hk (by omega)
    have hc := card_sdiff_add_card_eq_card hx
    rw [pair_count,hn] at hc
    unfold ec at hb
    have := join_arith (k := k) (n := n) (by omega)
    omega
  obtain ⟨X,hx,hg,he⟩ := Theta.witness (by omega : 7 ≤ k) hl
  have hm' : #X ∈ costs n k := ⟨X,hx,rfl,hg⟩
  have := hm _ hm'
  exact ⟨(show #X = joinSize n k - 2 by omega) ▸ hm',hm⟩

open SimpleGraph
open scoped Classical

/-- The exact value at the first order with a two-edge saving. -/
theorem second_correction (hk : 57 ≤ k) (hn : n = (5*k+1)/2) :
    IsLeast {m : ℕ | ∃ G : SimpleGraph (Fin n), #G.edgeFinset = m ∧
      ∀ s : Finset (Fin n), #s = k+2 → ∃ v : s, k ≤ (G.induce (s : Set (Fin n))).degree v}
      ((n-(k+1))*k + (n-(k+1)).choose 2 - 2) := by
  rw [graph_costs]
  exact exact_second hk (by omega) (by omega)

end Stars614
