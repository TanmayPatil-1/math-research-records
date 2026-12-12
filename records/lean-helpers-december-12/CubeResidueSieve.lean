import Std

namespace Macedon.CubeResidueSieve

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem mod9_table :
    ∀ a b c : Fin 9,
      (a.val ^ 3 + b.val ^ 3) % 9 = (c.val ^ 3 + 3) % 9 →
      a.val % 3 = 1 ∧ b.val % 3 = 1 ∧ c.val % 3 = 2 := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem mod7_table :
    ∀ a b c : Fin 7,
      (a.val ^ 3 + b.val ^ 3) % 7 = (c.val ^ 3 + 3) % 7 →
      a.val ^ 3 % 7 = 1 ∧ b.val ^ 3 % 7 = 1 ∧ c.val ^ 3 % 7 = 6 := by
  decide

private theorem equation_mod (x y z m : Nat) (h : x ^ 3 + y ^ 3 = z ^ 3 + 3) :
    ((x % m) ^ 3 + (y % m) ^ 3) % m = ((z % m) ^ 3 + 3) % m := by
  have hh := congrArg (fun n : Nat => n % m) h
  simpa only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod] using hh

/-- A kernel-checked filter for positive-cube solutions, requiring mod 9 and mod 7
simultaneously. No bounds on x, y or z are assumed. -/
theorem solutionResidues (x y z : Nat) (h : x ^ 3 + y ^ 3 = z ^ 3 + 3) :
    (x % 3 = 1 ∧ y % 3 = 1 ∧ z % 3 = 2) ∧
    (x ^ 3 % 7 = 1 ∧ y ^ 3 % 7 = 1 ∧ z ^ 3 % 7 = 6) := by
  constructor
  · have hh := mod9_table
        ⟨x % 9, Nat.mod_lt x (by decide)⟩
        ⟨y % 9, Nat.mod_lt y (by decide)⟩
        ⟨z % 9, Nat.mod_lt z (by decide)⟩ (equation_mod x y z 9 h)
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] using hh
  · have hh := mod7_table
        ⟨x % 7, Nat.mod_lt x (by decide)⟩
        ⟨y % 7, Nat.mod_lt y (by decide)⟩
        ⟨z % 7, Nat.mod_lt z (by decide)⟩ (equation_mod x y z 7 h)
    rw [Nat.pow_mod x 3 7, Nat.pow_mod y 3 7, Nat.pow_mod z 3 7]
    exact hh

/-- An exact divisor-and-square condition for the difference between the right-hand
cube root and the second left-hand cube root. -/
theorem solutionDivisorSquare (x y z : Nat) (hyz : y ≤ z)
    (h : x ^ 3 + y ^ 3 = z ^ 3 + 3) :
    let d := z - y
    d ∣ x ^ 3 - 3 ∧ 4 * (x ^ 3 - 3) = d * (3 * (2 * y + d) ^ 2 + d ^ 2) := by
  let d := z - y
  change d ∣ x ^ 3 - 3 ∧ 4 * (x ^ 3 - 3) = d * (3 * (2 * y + d) ^ 2 + d ^ 2)
  have hz : z = y + d := by dsimp [d]; omega
  have he : (y + d)^3 = y^3 + d * (3*y^2 + 3*y*d + d^2) := by grind
  rw [hz, he] at h
  have hd : x^3 - 3 = d * (3*y^2 + 3*y*d + d^2) := by omega
  rw [hd]
  constructor
  · exact ⟨_, rfl⟩
  · grind

end Macedon.CubeResidueSieve

#print axioms Macedon.CubeResidueSieve.solutionResidues

#print axioms Macedon.CubeResidueSieve.solutionDivisorSquare
