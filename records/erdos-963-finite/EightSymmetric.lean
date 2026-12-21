import EightTheory

/-!
# A 173-element real example for Erdős 963

The symmetric set formed by adjoining the negatives of the 86 positive
integers and zero has the same dissociation dimension.
-/

open Finset Function
open scoped Classical
noncomputable section

namespace Eight

variable {D : Finset ℤ}

private theorem injective_abs (dis : AddDissociated (D : Set ℤ)) :
    Set.InjOn abs (D : Set ℤ) := by
    intro x hx y hy eq
    by_contra ne
    have op : x + y = 0 := by
      rcases abs_choice x with h | h <;> rcases abs_choice y with g | g <;> omega
    have d : ({x, y} : Finset ℤ) ⊆ D :=
      insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩
    have e : ({x, y} : Finset ℤ) = ∅ :=
      dis (show (↑({x, y} : Finset ℤ) : Set ℤ) ⊆ D from d)
        (show (↑(∅ : Finset ℤ) : Set ℤ) ⊆ D from empty_subset D)
        (by simp [ne, op])
    simp at e

/-- Flipping the signs of generators translates their subset sums. -/
private theorem dissociated_abs (dis : AddDissociated (D : Set ℤ)) :
    AddDissociated (↑(D.image abs) : Set ℤ) := by
  have inj := injective_abs dis
  let turn := fun P : Finset ℤ => D.filter (fun x => if 0 ≤ x then x ∈ P else x ∉ P)
  have shift (P : Finset ℤ) (sub : P ⊆ D) :
      (turn P).sum id = (∑ x ∈ P.image abs, x) + ∑ x ∈ D, (if 0 ≤ x then 0 else x) := by
    have ip : Set.InjOn abs (P : Set ℤ) := inj.mono (show (P : Set ℤ) ⊆ D from sub)
    have a : (∑ x ∈ D, if x ∈ P then |x| else 0) = ∑ x ∈ P.image abs, x := by
      rw [sum_ite_mem, inter_eq_right.mpr sub, sum_image ip]
    unfold turn
    rw [sum_filter, ← a, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : 0 ≤ i
    · simp [h, abs_of_nonneg h]
    · by_cases v : i ∈ P <;> simp [v, h, abs_of_neg (lt_of_not_ge h)]
  intro X hx Y hy eq
  obtain ⟨P, p, rfl⟩ := subset_image_iff.mp (show X ⊆ D.image abs from hx)
  obtain ⟨N, n, rfl⟩ := subset_image_iff.mp (show Y ⊆ D.image abs from hy)
  have e : turn P = turn N := by
    apply dis (show (turn P : Set ℤ) ⊆ D from filter_subset _ _)
      (show (turn N : Set ℤ) ⊆ D from filter_subset _ _)
    change (turn P).sum id = (turn N).sum id
    change (∑ x ∈ P.image abs, x) = ∑ x ∈ N.image abs, x at eq
    rw [shift P p, shift N n, eq]
  suffices P = N by rw [this]
  ext x
  by_cases h : x ∈ D
  · have a : x ∈ turn P ↔ x ∈ turn N := by rw [e]
    by_cases b : 0 ≤ x
    · simpa [turn, h, b] using a
    · exact not_iff_not.mp (by simpa [turn, h, b] using a)
  exact iff_of_false (fun u => h (p u)) (fun u => h (n u))

def symmetric : Finset ℤ :=
  insert 0 (witness ∪ witness.image Neg.neg)

set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
theorem symmetric_bound_from (no_eight : witness.card = 86 ∧ (∀ z ∈ witness, 0 < z) ∧
    ∀ S ⊆ witness, AddDissociated (S : Set ℤ) → S.card ≤ 7) : symmetric.card = 173 ∧
    ∀ T ⊆ symmetric, AddDissociated (T : Set ℤ) → T.card ≤ 7 := by
  refine ⟨by decide +kernel, ?_⟩
  intro T sub d
  have ex : (0 : ℤ) ∉ T := by
    intro m
    have bad : ({0} : Finset ℤ) = ∅ :=
      d (x₁ := {0}) (x₂ := ∅) (singleton_subset_iff.mpr m) (empty_subset T) (by simp)
    simp at bad
  have inc : T.image abs ⊆ witness := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    rcases mem_insert.mp (sub hx) with rfl | m
    · exact (ex hx).elim
    rcases mem_union.mp m with p | q
    · rw [abs_of_pos (no_eight.2.1 _ p)]
      exact p
    obtain ⟨y,hy,rfl⟩ := mem_image.mp q
    rw [abs_neg, abs_of_pos (no_eight.2.1 _ hy)]
    exact hy
  have h := no_eight.2.2 _ inc (dissociated_abs d)
  rwa [card_image_iff.mpr (injective_abs d)] at h

/-- In the real-valued problem, eight elements cannot be forced at
any size up to and including 173. -/
theorem real_lower_from (no_eight : witness.card = 86 ∧ (∀ z ∈ witness, 0 < z) ∧
    ∀ S ⊆ witness, AddDissociated (S : Set ℤ) → S.card ≤ 7) (n : ℕ) (hn : n ≤ 173) :
    ∃ A : Finset ℝ, A.card = n ∧
      ∀ T ⊆ A, AddDissociated (T : Set ℝ) → T.card ≤ 7 := by
  have symmetric_bound := symmetric_bound_from no_eight
  obtain ⟨B,b,bc⟩ := exists_subset_card_eq (s := symmetric)
    (show n ≤ symmetric.card by rw [symmetric_bound.1]; exact hn)
  let f : ℤ → ℝ := fun z => z
  have inj : Injective f := by intro x y e; exact_mod_cast (show (x : ℝ) = y from e)
  refine ⟨B.image f, (card_image_of_injective _ inj).trans bc, ?_⟩
  intro T sub d
  obtain ⟨S,s,rfl⟩ := subset_image_iff.mp sub
  rw [card_image_of_injective _ inj]
  apply symmetric_bound.2 _ (s.trans b)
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

#print axioms symmetric_bound_from
#print axioms real_lower_from
end Eight
