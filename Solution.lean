/-
The definitions Erdos781.IsDescendingWave and Erdos781.f are from
FormalConjectures/ErdosProblems/781.lean at a1d76ef89faf1c1ddcb97a3539935e82e783ee34.
Copyright 2026 The Formal Conjectures Authors. Licensed under Apache-2.0.
-/
module

public import Mathlib.Order.Lattice.Nat
import Wave781.Forced

/-!
# Erdős Problem 781: an explicit cubic upper bound (Solution)

Same definitions and theorem statement as `Challenge.lean`. The proof reduces, via
`Nat.sInf_le`, to `Wave781.forced_fin` (core Lean only, in `Wave781/Forced.lean`).
-/

@[expose] public section


namespace Erdos781

/-- A $k$-term *descending wave* is a sequence $x_1<\cdots <x_k$ such that, for $1<j<k$,
$x_j \geq \frac{x_{j+1}+x_{j-1}}{2}$. -/
def IsDescendingWave {k : ℕ} (x : Fin k → ℕ) : Prop :=
  StrictMono x ∧
    ∀ i j l : Fin k, (i : ℕ) + 1 = j → (j : ℕ) + 1 = l → x i + x l ≤ 2 * x j

/-- `f k` is the minimal `n` such that any $2$-colouring of $\{1,\ldots,n\}$ (identified with
`Fin n`) contains a monochromatic $k$-term descending wave. -/
noncomputable def f (k : ℕ) : ℕ :=
  sInf {n | ∀ c : Fin n → Fin 2, ∃ x : Fin k → Fin n,
    IsDescendingWave (fun i ↦ (x i : ℕ)) ∧ ∃ γ, ∀ i, c (x i) = γ}

/-- For $k \geq 1$ and $m = \lceil k/8 \rceil = \lfloor (k+7)/8 \rfloor$,
$$f(k) \leq 78m^3 + 3m^2 + 7m.$$
In particular $\limsup_{k \to \infty} f(k)/k^3 \leq 39/256$ (the limsup is not formalised here).
The statement and name match the proposed, unmerged formal-conjectures variant
`erdos_781.variants.upper_bound_39_256`. -/
theorem erdos_781.variants.upper_bound_39_256 (k : ℕ) (hk : 1 ≤ k) :
    f k ≤ 78 * ((k + 7) / 8) ^ 3 + 3 * ((k + 7) / 8) ^ 2 + 7 * ((k + 7) / 8) := by
  unfold Erdos781.f
  apply Nat.sInf_le
  intro c
  obtain ⟨x, ⟨hmono, hwave⟩, γ, hγ⟩ := Wave781.forced_fin k hk c
  refine ⟨x, ⟨?_, hwave⟩, γ, hγ⟩
  intro a b hab
  exact hmono hab

end Erdos781
