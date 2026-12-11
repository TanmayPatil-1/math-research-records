# Erdős #781: explicit cubic upper bound
This Palomar package states and proves the finite upper bound
`f(k) ≤ 78m³ + 3m² + 7m` for positive `k`, `m = (k+7)/8` in natural
arithmetic. The leading upper coefficient is 39/256. The package uses the
Formal Conjectures definition of `f` and reuses the exact published forcing
proof bytes from Tanmay Patil’s research record (commit
797f8350c3ebe60048261a582a98b7b7b9cb1304). AI assisted the development
and formalization; the coefficient is not a claim about the exact limit.

Local verification: Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
`lake exe cache get Mathlib.Order.Lattice.Nat` followed by
`lake build Challenge Solution` passed. Both statements and the Solution’s
axioms are in LEAN-OUTPUT.txt. The Challenge has an intentional proof hole;
the Solution depends only on propext, Classical.choice, and Quot.sound.
The byte-preserved core emits one deprecation warning in Lean 4.35.0.
Palomar’s independent Comparator run and registration have not occurred.
The package is released under the Apache License 2.0.
