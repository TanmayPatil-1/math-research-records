import FourPaths

/-! A direct statement with no abbreviations for the three conclusions. -/
open SimpleGraph Finset
open scoped Classical

namespace PathSpan

example (N p g : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ (C : Type) [Fintype C] (A : C → Set (Fin n)) (μ : C → ℝ),
        (∀ c, G.IsIndepSet (A c)) → (∀ c, 0 ≤ μ c) →
        (∀ v, 1 ≤ ∑ c ∈ univ.filter (fun c => v ∈ A c), μ c) →
        (N:ℝ) ≤ ∑ c, μ c) ∧
      (N : ℕ∞) ≤ G.chromaticNumber ∧
      (∀ v (P : G.Walk v v), Odd P.length → g < P.length) ∧
      ∀ (m : ℕ), m ≤ p → ∀ (u v : Fin m → Fin n) (P : ∀ i, G.Walk (u i) (v i)),
        (∀ i, (P i).IsPath) → (G.induce {x | ∃ i, x ∈ (P i).support}).Colorable 4 :=
  four_fractional_paths N p g

example : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), FractionalLower G 100 ∧
    (100 : ℕ∞) ≤ G.chromaticNumber ∧ (∀ v (P : G.Walk v v), Odd P.length → 100 < P.length) ∧
    PathUnionBound G 10 4 := by
  simpa using four_fractional_paths 100 10 100

end PathSpan

#print axioms PathSpan.four_fractional_paths
#print axioms PathSpan.path_union_four
#print axioms PathSpan.SmallTwo.no_odd
#print axioms PathSpan.walk_color
#print axioms PathSpan.four_tower
#print axioms PathSpan.tower_step
#print axioms PathSpan.grid_raise
#print axioms PathSpan.grid_link
#print axioms PathSpan.grid_reservation
#print axioms PathSpan.composite_accurate
#print axioms PathSpan.mean_density
#print axioms PathSpan.mask_density
#print axioms PathSpan.masks_agree
#print axioms PathSpan.density_product
#print axioms PathSpan.avg_split
#print axioms PathSpan.Wiring.extend_four
#print axioms PathSpan.Wiring.paint_terminal
#print axioms PathSpan.Wiring.paint_nodes
#print axioms PathSpan.ownership
#print axioms PathSpan.Wiring.map
#print axioms PathSpan.Plan.route
#print axioms PathSpan.Plan.with_one
#print axioms PathSpan.Sealed.target
#print axioms PathSpan.plan_exists
#print axioms PathSpan.close_zone
#print axioms PathSpan.label_sparse
#print axioms PathSpan.forest_signs
#print axioms PathSpan.one_join
#print axioms PathSpan.Robust.extend
#print axioms PathSpan.Robust.extra
#print axioms PathSpan.Robust.on_pins
#print axioms PathSpan.choose_thin
#print axioms PathSpan.small_end
#print axioms PathSpan.upper_terminal
#print axioms PathSpan.sample_schedule
#print axioms PathSpan.trace_path
#print axioms PathSpan.several_slice
#print axioms PathSpan.several_live
#print axioms PathSpan.chromatic_lower
#print axioms PathSpan.fractional_lower
