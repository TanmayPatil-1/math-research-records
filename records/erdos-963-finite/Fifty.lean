import FiftyCount
import FiftyUpper
import FiftyCertificate

/-!
# Forty-point obstructions of diameter at most 46, normalized by a translation

This module proves both directions for every integer set of at least forty
elements in [0,46] that contains 0. There are 82 sets on the list and
exactly 50 up to reflection. The separate exclusion of larger primitive
diameters is a computer-assisted argument outside Lean.
-/

namespace Balanced.Fifty
open Finset

theorem classification (A : Finset ℤ) :
    (A ⊆ Icc 0 46 ∧ 0 ∈ A ∧ 40 ≤ A.card ∧ Avoids A) ↔ A ∈ examples := by
  constructor
  · rintro ⟨h,z,c,b⟩
    obtain ⟨m,u,rfl⟩ := upper cover h z c b
    exact List.mem_map.mpr ⟨m,u,rfl⟩
  · intro h
    obtain ⟨s,z,c⟩ := placed h
    refine ⟨s,z,c.ge,?_⟩
    obtain ⟨m,u,rfl⟩ := List.mem_map.mp h
    exact avoid fifty_certificate u

theorem fifty :
    classes.Nodup ∧ classes.length = 50 ∧
    (∀ B ∈ classes, B ⊆ Icc 0 46 ∧ 0 ∈ B ∧ B.card = 40 ∧ Avoids B) ∧
    (∀ A : Finset ℤ, A ⊆ Icc 0 46 → 0 ∈ A → 40 ≤ A.card → Avoids A →
      ∃ B ∈ classes, A = B ∨ ∃ c : ℤ, A = B.image (fun z => c - z)) ∧
    (∀ A ∈ classes, ∀ B ∈ classes, ∀ c : ℤ, B = A.image (fun z => c - z) → A = B) := by
  refine ⟨size.2.2.1,size.2.2.2,?_,?_,?_⟩
  · intro B h
    obtain ⟨a,b,c⟩ := placed (genuine h)
    exact ⟨a,b,c,((classification B).mpr (genuine h)).2.2.2⟩
  · intro A s z k o
    exact orientations ((classification A).mp ⟨s,z,k,o⟩)
  · intro A a B b c e
    exact unique a b c e

#print axioms classification
#print axioms fifty
end Balanced.Fifty
