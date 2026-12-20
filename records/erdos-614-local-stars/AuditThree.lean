import Three

/-! Types, axiom dependencies and checks around all three transitions. -/

#check Stars614.through_three
#check Stars614.second_interval
#check Stars614.third_correction

#print axioms Stars614.through_three
#print axioms Stars614.second_interval
#print axioms Stars614.third_correction
#print axioms Stars614.upper_second
#print axioms Stars614.upper_third
#print axioms Stars614.exact_second_full
#print axioms Stars614.exact_third
#print axioms Stars614.Cycles.Double.half
#print axioms Stars614.Cycles.Double.branch
#print axioms Stars614.Cycles.half_support
#print axioms Stars614.Cycles.half_relative
#print axioms Stars614.Largest.ranked_center
#print axioms Stars614.Largest.ranked_seven
#print axioms Stars614.Codeg.cover
#print axioms Stars614.Five.independent
#print axioms Stars614.pack_books
#print axioms Stars614.Sizes.largest
#print axioms Stars614.Lanes.count_paths
#print axioms Stars614.Lanes.two_paths
#print axioms Stars614.Lanes.good
#print axioms Stars614.Lanes.edges
#print axioms Stars614.Lanes.witness

open Stars614
open Finset SimpleGraph
open scoped Classical

set_option maxRecDepth 8192 in
example : IsLeast {m : ℕ | ∃ G : SimpleGraph (Fin 114), #G.edgeFinset = m ∧
    ∀ s : Finset (Fin 114), #s = 59 → ∃ v : s, 57 ≤ (G.induce (s : Set (Fin 114))).degree v}
    4732 :=
  through_three (k := 57) (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
example : IsLeast {m : ℕ | ∃ G : SimpleGraph (Fin 115), #G.edgeFinset = m ∧
    ∀ s : Finset (Fin 115), #s = 59 → ∃ v : s, 57 ≤ (G.induce (s : Set (Fin 115))).degree v}
    4844 :=
  through_three (k := 57) (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
example : IsLeast {m : ℕ | ∃ G : SimpleGraph (Fin 142), #G.edgeFinset = m ∧
    ∀ s : Finset (Fin 142), #s = 59 → ∃ v : s, 57 ≤ (G.induce (s : Set (Fin 142))).degree v}
    8273 :=
  through_three (k := 57) (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
example : IsLeast {m : ℕ | ∃ G : SimpleGraph (Fin 143), #G.edgeFinset = m ∧
    ∀ s : Finset (Fin 143), #s = 59 → ∃ v : s, 57 ≤ (G.induce (s : Set (Fin 143))).degree v}
    8413 :=
  through_three (k := 57) (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
example : IsLeast {m : ℕ | ∃ G : SimpleGraph (Fin 169), #G.edgeFinset = m ∧
    ∀ s : Finset (Fin 169), #s = 59 → ∃ v : s, 57 ≤ (G.induce (s : Set (Fin 169))).degree v}
    12430 :=
  through_three (k := 57) (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
example : IsLeast {m : ℕ | ∃ G : SimpleGraph (Fin 170), #G.edgeFinset = m ∧
    ∀ s : Finset (Fin 170), #s = 59 → ∃ v : s, 57 ≤ (G.induce (s : Set (Fin 170))).degree v}
    12597 :=
  through_three (k := 57) (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
example : IsLeast {m : ℕ | ∃ G : SimpleGraph (Fin 116), #G.edgeFinset = m ∧
    ∀ s : Finset (Fin 116), #s = 60 → ∃ v : s, 58 ≤ (G.induce (s : Set (Fin 116))).degree v}
    4902 :=
  through_three (k := 58) (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
example : IsLeast {m : ℕ | ∃ G : SimpleGraph (Fin 117), #G.edgeFinset = m ∧
    ∀ s : Finset (Fin 117), #s = 60 → ∃ v : s, 58 ≤ (G.induce (s : Set (Fin 117))).degree v}
    5016 :=
  through_three (k := 58) (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
example : IsLeast {m : ℕ | ∃ G : SimpleGraph (Fin 144), #G.edgeFinset = m ∧
    ∀ s : Finset (Fin 144), #s = 60 → ∃ v : s, 58 ≤ (G.induce (s : Set (Fin 144))).degree v}
    8499 :=
  through_three (k := 58) (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
example : IsLeast {m : ℕ | ∃ G : SimpleGraph (Fin 145), #G.edgeFinset = m ∧
    ∀ s : Finset (Fin 145), #s = 60 → ∃ v : s, 58 ≤ (G.induce (s : Set (Fin 145))).degree v}
    8641 :=
  through_three (k := 58) (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
example : IsLeast {m : ℕ | ∃ G : SimpleGraph (Fin 172), #G.edgeFinset = m ∧
    ∀ s : Finset (Fin 172), #s = 60 → ∃ v : s, 58 ≤ (G.induce (s : Set (Fin 172))).degree v}
    12880 :=
  through_three (k := 58) (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
example : IsLeast {m : ℕ | ∃ G : SimpleGraph (Fin 173), #G.edgeFinset = m ∧
    ∀ s : Finset (Fin 173), #s = 60 → ∃ v : s, 58 ≤ (G.induce (s : Set (Fin 173))).degree v}
    13050 :=
  through_three (k := 58) (by decide) (by decide) (by decide)
