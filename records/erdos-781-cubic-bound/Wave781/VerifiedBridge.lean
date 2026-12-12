module
/-
  Wave781/Bridge.lean — RECONSTRUCTION, NOT COMPILED.
  Needs Mathlib + FormalConjecturesUtil as pinned by
  formal-conjectures@a1d76ef89faf1c1ddcb97a3539935e82e783ee34 (Mathlib 0df444a3…, tag v4.33.1).
  The body below is byte-identical to the one replayed in `Wave781/BridgeShadow.lean`
  against core-only stand-ins.
-/
public import FormalConjectures.ErdosProblems.«781»
public import Wave781.Forced
@[expose] public section

namespace Wave781

/-- `Erdos781.f k ≤ 78m³+3m²+7m` for `k ≥ 1`, `m = ⌈k/8⌉ = (k+7)/8`. -/
theorem erdos781_f_le (k : ℕ) (hk : 1 ≤ k) :
    Erdos781.f k ≤ 78 * ((k + 7) / 8) ^ 3 + 3 * ((k + 7) / 8) ^ 2 + 7 * ((k + 7) / 8) := by
  unfold Erdos781.f
  apply Nat.sInf_le
  intro c
  obtain ⟨x, ⟨hmono, hwave⟩, γ, hγ⟩ := forced_fin k hk c
  refine ⟨x, ⟨?_, hwave⟩, γ, hγ⟩
  intro a b hab
  exact hmono hab

/-- Cubic form: `256·f k ≤ 39(k+7)³ + 12(k+7)² + 224(k+7)`, hence `limsup f(k)/k³ ≤ 39/256`. -/
theorem erdos781_f_le_cubic (k : ℕ) (hk : 1 ≤ k) :
    256 * Erdos781.f k ≤ 39 * (k + 7) ^ 3 + 12 * (k + 7) ^ 2 + 224 * (k + 7) :=
  Nat.le_trans (Nat.mul_le_mul_left 256 (erdos781_f_le k hk)) (bound_cubic k)

end Wave781

#check Wave781.erdos781_f_le
#check Wave781.erdos781_f_le_cubic
#print axioms Wave781.erdos781_f_le
#print axioms Wave781.erdos781_f_le_cubic
