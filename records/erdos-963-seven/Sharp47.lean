import Seven
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Interval

/-!
# The unique obstruction of size at least 45 in [1,47]

The first two rows force two omissions. Four more rows determine them.
Each row has 128 different subset sums. All six small computations below
use the definition of the sum on the powerset.
-/

open Finset
namespace Seven

def Obstruction (A : Finset ℤ) : Prop :=
  ∀ S ⊆ A, AddDissociated (S : Set ℤ) → S.card ≤ 6

private def valid (A : Finset ℤ) : Prop :=
  A ⊆ Icc 1 47 ∧ A.card = 7 ∧
  (A.powerset.image (fun B => ∑ z ∈ B, z)).card = 128

private instance (A : Finset ℤ) : Decidable (valid A) := by unfold valid; infer_instance

private theorem independent {A : Finset ℤ} (h : valid A) :
    AddDissociated (A : Set ℤ) := by
  have size : (A.powerset.image (fun B => ∑ z ∈ B, z)).card = A.powerset.card := by
    rw [h.2.2, card_powerset, h.2.1]
    decide
  have inj := card_image_iff.mp size
  intro S s T t eq
  exact inj (mem_powerset.mpr s) (mem_powerset.mpr t) eq

private theorem misses_one {A T : Finset ℤ} (bad : Obstruction A) (h : valid T) :
    ∃ x ∈ T, x ∉ A := by
  by_contra! he
  have c := bad T (fun _ m => he _ m) (independent h)
  rw [h.2.1] at c
  omega

private def first : Finset ℤ := {20,31,37,40,42,43,44}
private def second : Finset ℤ := {23,26,29,35,45,46,47}
private def third : Finset ℤ := {22,33,40,41,42,44,47}
private def fourth : Finset ℤ := {21,32,39,40,41,43,46}
private def fifth : Finset ℤ := {20,32,38,41,43,44,45}
private def sixth : Finset ℤ := {20,31,38,39,40,42,45}
private def rest : List (Finset ℤ) := [third, fourth, fifth, sixth]

set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

private theorem one : valid first := by decide +kernel
private theorem two : valid second := by decide +kernel
private theorem three : valid third := by decide +kernel
private theorem four : valid fourth := by decide +kernel
private theorem five : valid fifth := by decide +kernel
private theorem six : valid sixth := by decide +kernel

private theorem other : ∀ T ∈ rest, valid T := by
  intro T t
  simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at t
  rcases t with rfl | rfl | rfl | rfl
  · exact three
  · exact four
  · exact five
  · exact six

private theorem table :
    ∀ x ∈ first, ∀ y ∈ second, x ≠ y ∧
    ((x = 40 ∧ y = 45) ∨ ∃ T ∈ rest, x ∉ T ∧ y ∉ T) := by
  decide +kernel

theorem witness_description : witness = Icc 1 47 \ ({40,45} : Finset ℤ) := by
  decide +kernel

/-- The largest size of an obstruction in the interval is 45.
The only one of that size omits 40 and 45. -/
theorem unique_47 (A : Finset ℤ) (h : A ⊆ Icc 1 47) (c : 45 ≤ A.card) :
    Obstruction A ↔ A = witness := by
  constructor
  · intro bad
    obtain ⟨x,hx,nx⟩ := misses_one bad one
    obtain ⟨y,hy,ny⟩ := misses_one bad two
    obtain ⟨ne, possibilities⟩ := table x hx y hy
    have e : A = Icc 1 47 \ ({x,y} : Finset ℤ) := by
      apply eq_of_subset_of_card_le
      · intro z hz
        refine mem_sdiff.mpr ⟨h hz, ?_⟩
        simp only [mem_insert, mem_singleton]
        rintro (rfl|rfl)
        · exact nx hz
        · exact ny hz
      · have sub : ({x,y} : Finset ℤ) ⊆ Icc 1 47 :=
          insert_subset (one.1 hx) (singleton_subset_iff.mpr (two.1 hy))
        rw [card_sdiff_of_subset sub, Int.card_Icc, card_insert_of_notMem
          (show x ∉ ({y} : Finset ℤ) by simpa using ne), card_singleton]
        exact c
    rcases possibilities with ⟨rfl,rfl⟩ | ⟨T,t,u,v⟩
    · exact e.trans witness_description.symm
    obtain ⟨z,m,n⟩ := misses_one bad (other T t)
    rw [e] at n
    exfalso
    apply n
    refine mem_sdiff.mpr ⟨(other T t).1 m, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro (rfl|rfl)
    · exact u m
    · exact v m
  · rintro rfl
    exact no_seven.2.2

theorem force_seven (A : Finset ℤ) (h : A ⊆ Icc 1 47) (c : 46 ≤ A.card) :
    ∃ S ⊆ A, S.card ≥ 7 ∧ AddDissociated (S : Set ℤ) := by
  by_contra! bad
  have e : A = witness := (unique_47 A h (by omega)).mp (by
    intro S t d
    by_contra! big
    exact bad S t (by omega) d)
  rw [e,no_seven.1] at c
  omega

#print axioms unique_47
#print axioms force_seven
end Seven
