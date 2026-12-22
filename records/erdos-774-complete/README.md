# Erdős 774 · An independent Lean proof

**LEAN-VERIFIED** · Affirmative answer for the full integer problem · 20 December 2026

[Proof source](Proof774.lean) · [Proof guide](GUIDE.md) · [Kernel replay and axiom report](verified.json) · [Local checker verdict](local-verdict.json)

**Earlier proofs.** [Mark Lewko’s project](https://github.com/mrklwk/sidon-decomposition/blob/da9acc7e8752b9d75def28d6ed71bece592f771b/Solution.lean#L12-L18) proves the uniform theorem for arbitrary abelian groups, which covers the integer case. See the [comparison of the proofs](../erdos-774-prior-work.md).

[Conjectures.io](https://conjectures.io/problems/erdos774-erdos-774) records an affirmative Lean proof by **JenW1N**, approved 15 December 2026. [The Erdős problem page](https://www.erdosproblems.com/774) links to it. We found JenW1N’s record after developing and assembling this proof. The earlier [statement](https://github.com/google-deepmind/formal-conjectures/blob/7d1a8c9912747679d0093f6d1216420c33ee5ffa/FormalConjectures/ErdosProblems/774.lean) uses a question wrapper. Its affirmative reading has the same mathematical content as the [statement checked here](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/774.lean). This record makes no claim of priority.

## The result

A set is *dissociated* when distinct finite subsets have distinct sums. Suppose there is a fixed $\delta>0$ such that every finite subset $B$ of $A\subseteq\mathbb N$ contains a dissociated subset of size at least $\delta |B|$. Then $A$ is a finite union of dissociated sets. The argument also covers finite $A$. The singleton condition excludes zero.

The file has one import and ends with

```lean
theorem OMA.solution : type_of% @Erdos774.erdos_774 := by
  intro A _
  exact DissLift.partition DissLift.select_checked DissPart.complete_count A
```

The separate [counting record](https://github.com/TanmayPatil-1/math-research-records/tree/72cedf52ecd9d48c57b42169ec7a6818bbd90b26/records/erdos-774-lean) left the selection principle H1 as a premise. The new theorem `OddDegree.selection` discharges it. This file includes the counting proof, selection proof and final argument in one module. It has no dependency on a pending pull request.

The [earlier manuscript](https://github.com/TanmayPatil-1/math-research-records/tree/a488150c89ad36b5dbf9fe7884024a8b701fe0d9/records/erdos-774-dissociated) uses a Gaussian partition argument. This proof instead develops a finite theorem for cycles, adaptive binary walks and trigonometric estimates. The verified scope is the integer theorem and the lemmas in this file. The broader group statement, specific palette bound and geometric proof in that manuscript require separate review.

## Reproduction

Use Python 3.10 or later and `elan`. The pinned Formal Conjectures checkout selects Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory, run

```sh
python3 check_package.py
git clone https://github.com/google-deepmind/formal-conjectures.git fc
git -C fc checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd fc && lake exe cache get)
python3 verify.py --fc fc --logs recheck-logs --report recheck.json
```

The first command checks the saved files and reports offline. The final command rebuilds the proof in a temporary directory, treating warnings as errors with automatic implicit variables disabled, and runs `leanchecker` on the resulting module. It also checks a formulation spelling out the distinct-sums condition and a version dropping infinitude. All 781 named proof theorems and both extra checks are audited for dependencies. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [Open Math Agents checker](https://github.com/lefttosolve2/open-math-agents/blob/95f612d54c359d350b5b1b4f34e242a5e91ae9aa/tools/check.sh) ran locally. The saved verdict records that run. No upstream credit, acceptance or external review is implied.

Tanmay Patil directed this AI-assisted research. OpenAI Codex developed and formalized the argument and performed the local verification. See [NOTICE](NOTICE), the [code license](LICENSE) and [notes license](../../LICENSE-NOTES).
