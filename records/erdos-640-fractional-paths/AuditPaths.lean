import FractionalPaths

/-! An independent interface check for the theorem and an axiom audit. -/
open SimpleGraph Finset
open scoped Classical

namespace PathSpan

example (N p : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ (C : Type) [Fintype C] (A : C → Set (Fin n)) (μ : C → ℝ),
        (∀ c, G.IsIndepSet (A c)) → (∀ c, 0 ≤ μ c) →
        (∀ v, 1 ≤ ∑ c ∈ univ.filter (fun c => v ∈ A c), μ c) →
        (N:ℝ) ≤ ∑ c, μ c) ∧
      (N : ℕ∞) ≤ G.chromaticNumber ∧
      ∀ (m : ℕ), m ≤ p → ∀ (u v : Fin m → Fin n) (P : ∀ i, G.Walk (u i) (v i)),
        (∀ i, (P i).IsPath) → (G.induce {x | ∃ i, x ∈ (P i).support}).Colorable 6 :=
  fractional_paths N p

example : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), FractionalLower G 100 ∧
    (100 : ℕ∞) ≤ G.chromaticNumber ∧ PathUnionBound G 10 6 := by
  simpa using fractional_paths 100 10

end PathSpan

#print axioms PathSpan.fractional_paths
#print axioms PathSpan.fractional_stage
#print axioms PathSpan.step_fractional
#print axioms PathSpan.raise_bound
#print axioms PathSpan.chromatic_lower
#print axioms PathSpan.path_union
#print axioms PathSpan.fractional_lower
#print axioms PathSpan.upper_terminal
#print axioms PathSpan.small_end
#print axioms PathSpan.choose_thin
#print axioms PathSpan.iterate_decay
#print axioms PathSpan.block_step
#print axioms PathSpan.density_eq
#print axioms PathSpan.spend_mass
#print axioms PathSpan.normalized
#print axioms PathSpan.Schedule.flex
#print axioms PathSpan.Schedule.paint_leaf
#print axioms PathSpan.several_live
#print axioms PathSpan.several_slice
#print axioms PathSpan.sample_schedule
#print axioms PathSpan.accurate_of_sample
#print axioms PathSpan.sampling
#print axioms PathSpan.exp_adjusted
#print axioms PathSpan.balanced
#print axioms PathSpan.sparseAt_step
#print axioms PathSpan.fiber_bound
#print axioms PathSpan.allocate
#print axioms PathSpan.insert_surplus
#print axioms PathSpan.trace_path
