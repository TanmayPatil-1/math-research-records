# Verification of the path-union theorem

**LEAN-VERIFIED** · 20 December 2026 · [Statement and proof](NOTE.md)

[FractionalPaths.lean](FractionalPaths.lean) proves `PathSpan.fractional_paths` for all natural numbers $N,p$. [AuditPaths.lean](AuditPaths.lean) restates its interface using Mathlib independent sets, real weights, walks, simple paths, induced graphs and proper coloring. The example uses only the theorem to inhabit that type. The second example takes $N=100$ and $p=10$. It checks existence, without materializing the very large finite graph.

## Reproduce

With Git, Python 3.9 or later and [elan](https://github.com/leanprover/elan) installed, run the following from this record's directory. The first run needs network access and disk space for Lean and the imported Mathlib modules.

```sh
python3 verify.py
```

To reuse an existing Lake project with the same Lean and Mathlib revision, point to the directory containing the project's Lake file and `.lake/packages/mathlib`. This was the route used for the recorded checks.

```sh
python3 verify.py --mathlib-project /path/to/project
```

The verifier checks [the input hashes](LEAN.sha256), the Lean version, the Mathlib Git revision and tracked Mathlib source cleanliness. It copies the Lean inputs into a fresh temporary directory, compiles the proof with warnings as errors and replays its declarations with `leanchecker`. It then elaborates the two examples and checks all 29 axiom reports against a fixed allowlist. The compiler and replay use the installed toolchain and the selected project's compiled dependencies.

| Item | Value |
| --- | --- |
| Lean | 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Mathlib | [0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) |
| Proof SHA-256 | `9102e1a098da21bc143311ea48675f01e483745ff459f12dce90802e3e4b1653` |
| Axioms used by the final theorem | `propext`, `Classical.choice`, `Quot.sound` |
| Recorded result | [Two fresh builds produced the same audit](audit.txt) |

## Finding the argument in Lean

All names are in `PathSpan`. The file is self-contained apart from the listed Mathlib imports.

| Step | Declarations |
| --- | --- |
| Small families, allocation, many available rows | `insert_surplus`, `allocate`, `sparseAt_step` |
| Exponential potential and sampling | `balanced`, `exp_adjusted`, `sampling`, `accurate_of_sample`, `sample_schedule` |
| Traces and overlapping paths | `Trace`, `Several`, `several_live`, `several_slice`, `trace_path` |
| Six colors with marked vertices | `Flexible`, `Schedule.paint_cores`, `Schedule.paint_leaf`, `Schedule.flex` |
| Fractional obstruction | `Scarce`, `spend_mass`, `choose_thin`, `small_end`, `upper_terminal`, `raise_bound` |
| Main theorem | `fractional_stage`, `fractional_lower`, `path_union`, `fractional_paths` |

The implementation represents each prefix by a position and a padded function. Redundant copies have no incident terminal edges, and a terminal for a nonmatching test is isolated. The local coloring uses the integers 0 through 5. Path unions have no disjointness condition. The verification covers the declarations, including the stated existence theorem. It does not establish historical priority, peer review or the optimal local color bound.
