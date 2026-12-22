import Selection774
import Counting774

/-!
# Checking both premises of the exact reduction

The two checker files each export a theorem named OMA.solution.
The build changes that final name to OMA.selection774 or OMA.counting774
in a temporary copy, leaving their statements and bodies untouched.
-/

theorem OMA.solution : type_of% @Erdos774.erdos_774 :=
  OMA.R_Erdos774_erdos_774_R2.main OMA.selection774 OMA.counting774

open Finset
theorem Review774.raw :
    ∀ A : Set ℕ, A.Infinite →
      (∃ c : ℝ, 0 < c ∧ ∀ B : Finset ℕ, (B : Set ℕ) ⊆ A →
        ∃ S ⊆ B, (S.card:ℝ) ≥ c * B.card ∧
          ∀ X : Finset ℕ, (X : Set ℕ) ⊆ (S : Set ℕ) → ∀ Y : Finset ℕ, (Y : Set ℕ) ⊆ (S : Set ℕ) →
            (∑ x ∈ X, x) = (∑ y ∈ Y, y) → X = Y) →
      ∃ T : Set (Set ℕ), (∀ S ∈ T, ∀ X : Finset ℕ, (X : Set ℕ) ⊆ S →
        ∀ Y : Finset ℕ, (Y : Set ℕ) ⊆ S →
          (∑ x ∈ X, x) = (∑ y ∈ Y, y) → X = Y) ∧ T.Finite ∧ A = ⋃₀ T := by
  intro A inf h
  obtain ⟨c,pc,p⟩ := h
  have extA : A.IsProportionatelyDissociated := by
    refine ⟨c,pc,?_⟩
    intro B hb
    obtain ⟨S,r,t,u⟩ := p B hb
    exact ⟨S,r,t,fun X hx Y hy => u X hx Y hy⟩
  obtain ⟨T,w,l,r⟩ := OMA.solution A inf extA
  exact ⟨T,fun S hs _ hx _ hy => w S hs hx hy,l,r⟩
