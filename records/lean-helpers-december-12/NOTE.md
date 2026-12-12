# Checked Lean helper lemmas

Tanmay Patil · AI-assisted mathematical research and formalization · December 2026.

**Lean-verified, conditional or necessary results only.** Both source files were rerun with Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and warnings treated as errors. Neither is an upstream solution or leaderboard submission.

- [Erdős #1052: the exponent-25 collision](Collision.lean). Two different entries in a successor-product list that supply a factor of (r) force a square factor (r^2). The specific proof excludes exponent 25 under its stated assumptions: (7) divides (n) exactly once, the two forced odd bases enter to exponent one, and the supplied list obeys the successor-product identity. It does not extend the preceding consecutive 3–23 result to an unqualified 3–25 result.
- [MathOverflow 337954: a cube residue sieve](CubeResidueSieve.lean). Any nonnegative-integer solution of (x^3+y^3=z^3+3) obeys residue constraints modulo 3 and 7. With (yle z), setting (d=z-y) gives a divisor and square check for the remaining search. This does not furnish a new positive triple or prove that none exists. The motivating [question](https://mathoverflow.net/questions/337954) is distinct from these necessary conditions.

Replay: `lean -DwarningAsError=true Collision.lean`, then run the same command on `CubeResidueSieve.lean`. The emitted axiom lists use only standard Lean axioms.
