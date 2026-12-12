# Erdős #781: restart certificates for two-color descending waves

Tanmay Patil · AI-assisted mathematical research and Lean formalization · December 2026.

**LEAN-VERIFIED (finite theorems).** Let (f(k)) be the least interval length forcing a monochromatic (k)-term descending wave in every two-coloring. For every positive integer (k), the stronger of the two formalized restart bounds packaged here is

    f(k) ≤ floor(88,091,562 × (ceil(k/512) + 1)³ / 6).

Lean declaration: `Erdos781.restart781_512`. Dividing the displayed inequality by (k^3) and taking the upper limit gives a leading upper coefficient (14,681,927 / 134,217,728), about 0.10938888. This is about 28.2% below the earlier coefficient 39/256. The limit inference is mathematical prose, not a separately formalized corollary in this package. The 256-row precursor is also included.

The certificate encodes ordinary extension and restart actions. At a failed same-color extension, an opposite-color consecutive run can supply the starting wave for a later row. Each restart points to a strictly later row. Integer certificates bound the displacement of every allowed branch, and Lean checks soundness of this construction, the finite certificates, and reflection to descending waves. No optimality claim is needed.

## Reproduce

Use the [pinned prior source package](https://github.com/TanmayPatil-1/math-research-records/tree/9541b6c0ad7491e249cbf4f49774e908d9470d87) with its Lean 4.35.0 and Mathlib lock. Build `Solution`, then put the six supplied `Restart*.lean` files next to it. With the project's build and dependency paths on `LEAN_PATH` and the directory containing the six files prepended, run `lean -j1 -DautoImplicit=false -o Module.olean Module.lean` in this order: RestartBlock, RestartSound, Restart256, RestartBound, RestartWide, Restart512. Both final theorem receipts show only propext, Classical.choice and Quot.sound. This is not a build of the full upstream Formal Conjectures repository.

The AI-assisted restart work extends the wave construction in the [older Palomar record](https://palomar-registry.org/entry?id=PALOMAR-2026-12-12-000067&version=1); the pinned base retains its Apache-2.0 terms. See also [LeSaulnier and Robertson, On Monochromatic Ascending Waves](https://arxiv.org/abs/math/0506351). This record is not a solution to the whole problem, an OpenMath submission, or an assertion of priority. The later joint-color package is not included here.
