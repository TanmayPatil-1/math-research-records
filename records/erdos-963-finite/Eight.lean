import EightTop
import EightSymmetric
import EightCertificate

open Finset
namespace Eight
set_option maxHeartbeats 20000000
set_option maxRecDepth 14000

theorem no_eight : witness.card = 86 ∧ (∀ z ∈ witness, 0 < z) ∧
    ∀ S ⊆ witness, AddDissociated (S : Set ℤ) → S.card ≤ 7 :=
  no_eight_from certificate

/-- In the positive-real formulation of Erdős 963, the eighth
threshold is at least 87. -/
theorem positive_lower :
    ∃ B : Finset ℝ, B.card = 86 ∧ (∀ x ∈ B, 0 < x) ∧
      ∀ T ⊆ B, AddDissociated (T : Set ℝ) → T.card ≤ 7 := by
  obtain ⟨B,e,p,h⟩ := real_example witness 7 no_eight.2.1 no_eight.2.2
  exact ⟨B,e.trans no_eight.1,p,h⟩

/-- Sharpness and uniqueness in the interval of integers from 1 to 91. -/
theorem unique_91 (A : Finset ℤ) (h : A ⊆ Icc 1 91) (c : 86 ≤ A.card) :
    Obstruction A ↔ A = witness := by
  refine ⟨only_possible A h c, ?_⟩
  rintro rfl
  exact no_eight.2.2

theorem symmetric_bound : symmetric.card = 173 ∧
    ∀ T ⊆ symmetric, AddDissociated (T : Set ℤ) → T.card ≤ 7 :=
  symmetric_bound_from no_eight

theorem real_lower (n : ℕ) (hn : n ≤ 173) :
    ∃ A : Finset ℝ, A.card = n ∧
      ∀ T ⊆ A, AddDissociated (T : Set ℝ) → T.card ≤ 7 :=
  real_lower_from no_eight n hn

#print axioms symmetric_bound
#print axioms real_lower
#print axioms unique_91
#print axioms no_eight
#print axioms positive_lower
end Eight
