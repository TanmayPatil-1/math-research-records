# Verification of the local-stars record

**LEAN-VERIFIED** · 20 December 2026 · [Statement and attribution](NOTE.md)

The file [LocalStars.lean](LocalStars.lean) uses Mathlib and no unpublished modules. The six main results in the note quantify over ordinary simple graphs on a finite type of order `n`. The three minimum statements use `IsLeast`, including an existence proof as well as the bound. The sharp example and the theorem on the 2-core refer to the complement of the graph satisfying the star condition.

## Reproduce

From this directory, with Python 3.9+, Git and [elan](https://github.com/leanprover/elan) on the path, run

```sh
python3 verify.py
```

The default mode uses the pinned Lean toolchain, fetches Mathlib dependencies through Lake and requests the binary cache for the imported modules. It needs network access on a fresh machine. If a Lake project already has the pinned Mathlib checkout and compiled imports in its standard package directory, you can reuse them with the following command.

```sh
python3 verify.py --mathlib-project /path/to/project
```

The script checks the [SHA-256 manifest](SHA256SUMS), the Mathlib revision and the Lean version. It copies the two source files to an empty temporary directory, compiles the proof with warnings treated as errors, runs `leanchecker --verbose LocalStars`, and collects the axiom dependencies from [Audit.lean](Audit.lean). A failing command, missing replay target or unexpected axiom stops the check.

## Recorded local run

| Item | Outcome |
|---|---|
| Lean | 4.33.1, release commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Mathlib | [`0df444a360eaa60ab8c11dca51a86af692955474`](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474) |
| Platform | Apple silicon, macOS |
| Source SHA-256 | `290a729c2c5b45f0e64f0384088953b1dfe43b36346f012932a8550b05bf1480` |
| Compilation | Passed with `-j1 -DwarningAsError=true` |
| Kernel replay | Exit status 0, `replaying LocalStars` |
| Axiom report | 23 distinct declarations, only `propext`, `Classical.choice`, `Quot.sound` |
| Concrete instances | The four examples in `Audit.lean` check $(n,k)=(120,57),(142,57),(143,57),(145,58)$ with minima $5424,8273,8413,8641$ respectively. |
| Public theorem types and dependencies | [audit.txt](audit.txt) |

The original clean build used the pinned package paths directly. The verifier repeated that check using the existing-project option and reproduced the report. The replay checks this module with its imports available. It relies on the Lean kernel and the selected libraries. It cannot establish priority, check the historical comparison, or certify that the prose captures every detail of the formal statements.
