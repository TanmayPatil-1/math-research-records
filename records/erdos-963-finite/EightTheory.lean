import EightBase
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

/-!
# Eighty-six positive integers without a dissociated eight-set

This gives a lower bound of 87 for the eighth positive threshold associated
with Erdős problem 963. The computation is split into modules importing EightBase. The argument
below only requires one implication from the checker. True certifies exclusion.
-/

open Finset Function
open scoped Classical
noncomputable section
namespace Eight

def liftMask (p x : Nat) : Nat :=
  p ||| (p <<< x) ||| (p >>> x)

def trimMask (c p : Nat) : Nat :=
  c ^^^ (c &&& (p >>> 512))

def search : Nat → Nat → Nat → Nat → Bool
  | 0, k, c, _ => decide (0 < k ∧ c = 0)
  | _+1, 0, _, _ => false
  | f+1, k+1, c, p =>
    if c = 0 then true else
    let x := c.log2
    let rest := c ^^^ (1 <<< x)
    let p' := liftMask p x
    search f (k+1) rest p && search f k (trimMask rest p') p'

/-- Equivalence with the reference specification with four pattern arguments. -/
theorem scan_eq (f k c p : ℕ) : scan f k c p = search f k c p := by
  induction f generalizing k c p with
  | zero =>
    change (Nat.ble 1 k && Nat.beq c 0) = _
    rw [search]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, decide_eq_true_eq]
    simp only [Nat.succ_le_iff]
  | succ f ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [unfold_step, search]
      by_cases e : c = 0
      · subst c
        simp
      · have b : Nat.beq c 0 = false := by
          cases t : Nat.beq c 0 with
          | false => rfl
          | true => exact False.elim (e (Nat.beq_eq.mp t))
        rw [b, Bool.false_or, if_neg e, ih, ih]
        rfl

/-- Each set bit i certifies a difference i - 512 of two subset sums
of the chosen elements D ∖ R. Missing bits need no interpretation. -/
def Tracks (D R : Finset ℤ) (p : ℕ) : Prop :=
  ∀ i : ℕ, p.testBit i = true →
    ∃ S T : Finset ℤ, S ⊆ D \ R ∧ T ⊆ D \ R ∧
      (∑ z ∈ S, z) - (∑ z ∈ T, z) = (i : ℤ) - 512

/-- All remaining elements are represented in the candidate mask. -/
def Covers (R : Finset ℤ) (c : ℕ) : Prop :=
  ∀ z ∈ R, ∃ j : ℕ, (j : ℤ) = z ∧ c.testBit j = true

variable {D R : Finset ℤ} {p c x : ℕ}

/-- Selecting x lets us attach it to either side, or to neither side. -/
theorem track_step (h : Tracks D R p) (s : R ⊆ D) (m : (x : ℤ) ∈ R) :
    Tracks D (R.erase (x : ℤ)) (liftMask p x) := by
  have inc : D \ R ⊆ D \ R.erase (x : ℤ) := by
    intro z hz
    obtain ⟨a,b⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨a, fun e => b (mem_of_mem_erase e)⟩
  have self : (x : ℤ) ∈ D \ R.erase (x : ℤ) :=
    mem_sdiff.mpr ⟨s m, notMem_erase _ _⟩
  intro i hi
  simp only [liftMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
    Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight] at hi
  rcases hi with (hi | ⟨e,hi⟩) | hi
  · obtain ⟨S,T,a,b,r⟩ := h _ hi
    exact ⟨S,T,a.trans inc,b.trans inc,r⟩
  · obtain ⟨S,T,a,b,r⟩ := h _ hi
    refine ⟨insert (x : ℤ) S, T, insert_subset self (a.trans inc), b.trans inc, ?_⟩
    rw [sum_insert (show (x : ℤ) ∉ S from fun t => (mem_sdiff.mp (a t)).2 m)]
    omega
  · obtain ⟨S,T,a,b,r⟩ := h _ hi
    refine ⟨S, insert (x : ℤ) T, a.trans inc, insert_subset self (b.trans inc), ?_⟩
    rw [sum_insert (show (x : ℤ) ∉ T from fun t => (mem_sdiff.mp (b t)).2 m)]
    omega

/-- A difference of two already chosen subset sums cannot be a fresh
element of the same dissociated set. -/
theorem absent (d : AddDissociated (D : Set ℤ)) (h : Tracks D R p) (s : R ⊆ D)
    (m : (x : ℤ) ∈ R) : p.testBit (512 + x) = false := by
  by_contra! bad
  obtain ⟨S,T,a,b,e⟩ := h (512 + x) (by simpa using bad)
  have sub : D \ R ⊆ D := sdiff_subset
  have out : (x : ℤ) ∉ T := fun t => (mem_sdiff.mp (b t)).2 m
  have eq : (∑ z ∈ S, z) = ∑ z ∈ insert (x : ℤ) T, z := by
    rw [sum_insert out]
    omega
  have et : S = insert (x : ℤ) T :=
    d (x₁ := S) (x₂ := insert (x : ℤ) T) (a.trans sub)
      (insert_subset (s m) (b.trans sub)) eq
  exact (mem_sdiff.mp (a (et.symm ▸ mem_insert_self ..))).2 m

theorem covers_trim (d : AddDissociated (D : Set ℤ)) (s : R ⊆ D)
    (h : Tracks D R p) (b : Covers R c) : Covers R (trimMask c p) := by
  intro z hz
  obtain ⟨j,rfl,t⟩ := b z hz
  refine ⟨j, rfl, ?_⟩
  rw [trimMask, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, t, absent d h s hz]
  rfl

theorem drop_bit (b : Covers R c) (z : ℤ) (m : z ∈ R) (ne : z ≠ (x : ℤ)) :
    ∃ j : ℕ, (j : ℤ) = z ∧ (c ^^^ (1 <<< x)).testBit j = true := by
  obtain ⟨j,rfl,t⟩ := b z m
  have e : x ≠ j := fun a => ne (by rw [a])
  refine ⟨j,rfl,?_⟩
  rw [Nat.testBit_xor, t, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_of_ne e]
  rfl

theorem covers_empty (b : Covers R 0) : R = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z m
  obtain ⟨j,_,bad⟩ := b z m
  simp at bad

/-- Search either skips a bit or selects its element and prunes all
certified differences. The fuel parameter cannot certify an unfinished case. -/
theorem search_sound (d : AddDissociated (D : Set ℤ)) (f k c p : ℕ)
    (check : search f k c p = true) (R : Finset ℤ) (s : R ⊆ D)
    (h : Tracks D R p) (b : Covers R c) : R.card < k := by
  induction f generalizing k c p R with
  | zero =>
    obtain ⟨a,e⟩ := (of_decide_eq_true check : 0 < k ∧ c = 0)
    subst c
    simpa [covers_empty b] using a
  | succ f ih =>
    cases k with
    | zero => simp [search] at check
    | succ k =>
      by_cases e : c = 0
      · subst c
        simp [covers_empty b]
      rw [search, if_neg e] at check
      rw [Bool.and_eq_true] at check
      obtain ⟨l,r⟩ := check
      by_cases m : (c.log2 : ℤ) ∈ R
      · have s' := (erase_subset (c.log2 : ℤ) R).trans s
        have h' := track_step h s m
        have b' : Covers (R.erase (c.log2 : ℤ)) (c ^^^ (1 <<< c.log2)) := by
          intro z hz
          exact drop_bit b z (mem_of_mem_erase hz) (mem_erase.mp hz).1
        have t := ih _ _ _ r _ s' h' (covers_trim d s' h' b')
        rw [card_erase_of_mem m] at t
        omega
      · apply ih _ _ _ l _ s h
        intro z hz
        exact drop_bit b z hz (fun q => m (q ▸ hz))

set_option exponentiation.threshold 1024
set_option maxRecDepth 10000
theorem excludes (cert : scan 86 8 3035612733052333857687207934 (1 <<< 512) = true) (d : AddDissociated (D : Set ℤ)) (b : Covers D 3035612733052333857687207934) :
    D.card ≤ 7 := by
  apply Nat.le_of_lt_succ
  rw [scan_eq] at cert
  apply search_sound d 86 8 _ _ cert D (Subset.refl _) _ b
  intro i hi
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hi
  subst i
  exact ⟨∅,∅,empty_subset _,empty_subset _,by simp⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

/-- The integers from 1 through 91 except 80, 84, 85, 89 and 90. -/
def entries : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
   26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
   48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69,
   70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 86, 87, 88, 91]

def witness : Finset ℤ := (entries.map Nat.cast).toFinset

private theorem packed :
    ∀ j ∈ entries, 0 < j ∧ (3035612733052333857687207934 : ℕ).testBit j = true := by
  decide +kernel

theorem no_eight_from (cert : scan 86 8 3035612733052333857687207934 (1 <<< 512) = true) : witness.card = 86 ∧ (∀ z ∈ witness, 0 < z) ∧
    ∀ S ⊆ witness, AddDissociated (S : Set ℤ) → S.card ≤ 7 := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro z m
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    exact Int.natCast_pos.mpr (packed i hi).1
  · intro S sub d
    apply excludes cert d
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (sub hz))
    exact ⟨i, rfl, (packed i hi).2⟩

theorem real_example (A : Finset ℤ) (k : ℕ) (pos : ∀ a ∈ A, 0 < a)
    (h : ∀ S ⊆ A, AddDissociated (S : Set ℤ) → S.card ≤ k) :
    ∃ B : Finset ℝ, B.card = A.card ∧ (∀ x ∈ B, 0 < x) ∧
      ∀ T ⊆ B, AddDissociated (T : Set ℝ) → T.card ≤ k := by
  let f : ℤ → ℝ := fun z => z
  have inj : Injective f := by intro x y e; exact_mod_cast (show (x : ℝ) = y from e)
  refine ⟨A.image f, card_image_of_injective _ inj, ?_, ?_⟩
  · intro x m
    obtain ⟨z,hz,rfl⟩ := mem_image.mp m
    exact Int.cast_pos.mpr (pos z hz)
  intro T sub d
  obtain ⟨S,s,rfl⟩ := subset_image_iff.mp sub
  rw [card_image_of_injective _ inj]
  apply h _ s
  intro P p N n e
  have t : P.image f = N.image f := by
    apply d (show (↑(P.image f) : Set ℝ) ⊆ ↑(S.image f) from image_subset_image (show P ⊆ S from p))
      (show (↑(N.image f) : Set ℝ) ⊆ ↑(S.image f) from image_subset_image (show N ⊆ S from n))
    change (∑ a ∈ P.image f, a) = ∑ a ∈ N.image f, a
    rw [sum_image inj.injOn, sum_image inj.injOn]
    change (∑ a ∈ P, a) = ∑ a ∈ N, a at e
    simpa [f] using congrArg f e
  exact Subset.antisymm ((image_subset_image_iff_of_injOn inj.injOn (show P ⊆ S from p)
    (show N ⊆ S from n)).mp t.subset) ((image_subset_image_iff_of_injOn inj.injOn
      (show N ⊆ S from n) (show P ⊆ S from p)).mp t.symm.subset)

#print axioms no_eight_from
end Eight
