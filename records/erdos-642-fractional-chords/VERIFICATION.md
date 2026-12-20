# Verification of the fractional chord theorem

**LEAN-VERIFIED** · 20 December 2026 · [Mathematical note](NOTE.md)

## What was checked

[AuditChords.lean](AuditChords.lean) restates `Light.few_chords` with the definitions exposed. It uses Mathlib's `SimpleGraph`, `IsIndepSet`, `chromaticNumber`, `Walk.IsCycle`, `Walk.IsPath`, `Walk.IsChord` and `edgeFinset`. Fractional chromatic number at least $N$ means that every finite fractional coloring costs at least $N$. The quantifiers range over arbitrary nonnegative real weights. A finite graph has only finitely many independent sets.

The second example sets $N=g=R=100$, $p=10$ and $\varepsilon=1/100$. In particular every cycle has strictly fewer chords than one hundredth of its length, and the graph contains no nonempty regular subgraph of degree at least three. This checks an existence theorem. It does not enumerate a particular graph.

## Reproduce

Install [elan](https://github.com/leanprover/elan), Git and Python 3.9 or later. From this directory run

```sh
python3 verify.py
```

The first run needs network access for the pinned [Lean](lean-toolchain) and [Mathlib](lakefile.toml) dependencies. To use an existing clean Lake project with those dependencies already built, run

```sh
python3 verify.py --mathlib-project /path/to/project
```

The local runs used the second form. [verify.py](verify.py) checks [source hashes](PROOF.sha256), the precise Lean build and the Mathlib checkout. It compiles the two proof modules in a fresh temporary directory using `-DwarningAsError=true`. It then replays each module with the toolchain's `leanchecker` and compiles the audit file. The script requires all 61 named axiom reports and rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`. This replays the new modules against the installed library. It assumes the Lean toolchain and its library dependencies.

- Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) `0df444a360eaa60ab8c11dca51a86af692955474`.
- Two fresh runs on macOS arm64 produced the same [audit transcript](audit.txt).

This record concerns the exact Lean statements and their proof dependencies. The mathematical exposition, novelty, publication priority and any separate upstream submission are outside the check.
