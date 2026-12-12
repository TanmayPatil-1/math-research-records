# Erdős #781: an improved cubic upper bound for two-color waves

Let **f(k)** be the least interval length that forces a monochromatic decreasing-gap wave of length **k** in every two-coloring. For each integer **k ≥ 1**, put **m = ⌈k/8⌉**. Then

**f(k) ≤ 78m³ + 3m² + 7m.**

In particular, the leading upper coefficient is **39/256 = 0.15234375**, an **8.59375%** reduction from the **1/6** coefficient in [LeSaulnier and Robertson, Theorem 1](https://arxiv.org/abs/math/0506351). Reversing the interval exchanges the nonincreasing-gap and nondecreasing-gap versions. The improvement concerns the leading coefficient, not each small value of k. It does not determine the exact asymptotic constant or assert that the normalized threshold converges.

A fixed-window extension builds a wave in the first color. A failed extension instead gives a consecutive run in the other color from which the proof restarts. [The core construction](Wave781/Forced.lean) and [the bridge to Formal Conjectures’ exact definition](Wave781/VerifiedBridge.lean) are included. The historical header comments are retained to keep the two source files byte-identical to the replay; those comments predate the verified upstream replay described below.

## Verification

The two declarations `Wave781.erdos781_f_le` and `Wave781.erdos781_f_le_cubic` compiled against [Formal Conjectures a1d76ef](https://github.com/google-deepmind/formal-conjectures/blob/a1d76ef89faf1c1ddcb97a3539935e82e783ee34/FormalConjectures/ErdosProblems/781.lean) using Lean **4.33.1** and Mathlib **0df444a360eaa60ab8c11dca51a86af692955474**. The [recorded statement and axiom output](LEAN-OUTPUT.txt) lists only `propext`, `Classical.choice`, and `Quot.sound` for each, with no `sorryAx`. This records a Lean replay, not an upstream merge, a Palomar acceptance, or peer review.

To replay, use that pinned Formal Conjectures checkout with its dependencies and the `FormalConjectures.ErdosProblems.«781»` library already built. From the checkout, set `proof` to the absolute path of this record's directory. Use a fresh output directory and add it to the Lake-provided search path:
```bash
(cd "$proof" && sha256sum -c SHA256SUMS)
out=$(mktemp -d)
mkdir -p "$out/Wave781"
lake env lean -j1 -DautoImplicit=false --root="$proof" -o "$out/Wave781/Forced.olean" "$proof/Wave781/Forced.lean"
lake env sh -c 'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; exec lean -j1 -DautoImplicit=false --root="$2" "$2/Wave781/VerifiedBridge.lean"' sh "$out" "$proof"
```

## Credit

Tanmay Patil directed the project. AI assisted development and formalization. The result was independently replayed in Lean 4.33.1 against the pinned upstream definition.
