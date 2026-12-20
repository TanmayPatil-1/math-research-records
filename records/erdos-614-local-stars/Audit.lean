import LocalStars

/-! Theorems and axiom dependencies. -/

#check Stars614.join_formula
#check Stars614.beyond_band
#check Stars614.core_stability
#check Stars614.core_sharp
#check Stars614.first_correction
#check Stars614.second_correction

#print axioms Stars614.join_formula
#print axioms Stars614.beyond_band
#print axioms Stars614.core_stability
#print axioms Stars614.core_sharp
#print axioms Stars614.first_correction
#print axioms Stars614.second_correction
#print axioms Stars614.upper_transition
#print axioms Stars614.Theta.good
#print axioms Stars614.Theta.edges
#print axioms Stars614.Theta.witness
#print axioms Stars614.upper_complement
#print axioms Stars614.upper_first
#print axioms Stars614.Largest.stability
#print axioms Stars614.Thick.select
#print axioms Stars614.short_relative
#print axioms Stars614.short_weighted
#print axioms Stars614.Thin.sparse
#print axioms Stars614.relative_budget
#print axioms Stars614.Flower.edges
#print axioms Stars614.Flower.good
#print axioms Stars614.laws
#print axioms Stars614.cap_step
#print axioms Stars614.exact_first

open Stars614

-- Check both sides of the transition for odd k and one even endpoint.
set_option maxRecDepth 4096 in
example : IsLeast (costs 120 57) 5424 :=
  exact_first (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
example : IsLeast (costs 142 57) 8273 :=
  exact_first (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
example : IsLeast (costs 143 57) 8413 :=
  exact_second (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
example : IsLeast (costs 145 58) 8641 :=
  exact_second (by decide) (by decide) (by decide)
