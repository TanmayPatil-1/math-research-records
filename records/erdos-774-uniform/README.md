# Erdős 774 · A uniform bound for dissociated partitions

**LEAN-VERIFIED** · Tanmay Patil with OpenAI Codex · 22 December 2026

A set is **dissociated** if two different finite subsets always have different sums. Suppose every finite sample contains a dissociated subset comprising at least a fixed fraction $\delta>0$ of that sample. Then one can color the whole set with finitely many colors so that each color class is dissociated. The number of colors can be chosen using $\delta$ alone.

**Earlier proofs.** [Mark Lewko’s project](https://github.com/mrklwk/sidon-decomposition/blob/da9acc7e8752b9d75def28d6ed71bece592f771b/Solution.lean#L12-L18) already proves a uniform partition theorem for arbitrary abelian groups. [JenW1N’s solution](https://conjectures.io/problems/erdos774-erdos-774) covers the integer question. See the [comparison of the proofs](../erdos-774-prior-work.md). We make no priority claim.

## What the verification covers

* The [reduction](reductions/Erdos774.erdos_774.R2.lean) is the exact file merged in [Open Math Agents PR #328519](https://github.com/lefttosolve2/open-math-agents/pull/328519). It separates the problem into two finite statements.
* [Selection](proofs/Erdos774.erdos_774.R2.H1.lean) proves the first statement for monotone families of forbidden groups. [Counting](proofs/Erdos774.erdos_774.R2.H2.lean) proves the second by recording signed relations and bounding the number of assignments with the same record. Both files import the reduction directly. [PR #335890](https://github.com/lefttosolve2/open-math-agents/pull/335890) contains both proofs.
* [Joined774.lean](Joined774.lean) applies the reduction to the two theorems. It proves the exact [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/774.lean) and restates it using finite subset sums. Both step files use the required export name `OMA.solution`. To import them together, the verifier renames just those two exports in temporary copies. The [local Open Math Agents verdicts](local-verdicts.json) are for the unmodified files.
* [Uniform774.lean](Uniform774.lean) proves the quantitative result for arbitrary abelian groups and, more generally, weights indexed by any set in an additive cancellative commutative monoid. This includes groups with torsion. A color is assigned to each index. Different indices may carry the same weight.

The [earlier one-file proof](https://github.com/TanmayPatil-1/math-research-records/tree/e991b2c661fb9720bde980c49e805ea547a5e820/records/erdos-774-complete) covers the integer question. Its [guide](https://github.com/TanmayPatil-1/math-research-records/blob/e991b2c661fb9720bde980c49e805ea547a5e820/records/erdos-774-complete/GUIDE.md) explains the finite selection argument. The result here verifies the partition conclusion and color bound stated in the [manuscript](https://github.com/TanmayPatil-1/math-research-records/tree/a488150c89ad36b5dbf9fe7884024a8b701fe0d9/records/erdos-774-dissociated) using the finite selection theorem. The manuscript’s separate geometric argument remains outside this check.

## A bound on the number of colors

The theorem `Uniform774.abelian_group` states the result directly using a finite color type and equalities of subset sums. In `Uniform774.manuscript`, take any integer $n\ge 64$ with $\delta^2 2^n \ge 1$. Set $s=2^n$ and $b=s^4=2^{4n}$. Each color consists of a residue modulo $b$ and a string of $b$ bits, giving at most $b\,2^b$ colors. The bound is large. Its main feature is that it holds simultaneously for every admissible set and every abelian group.

The more flexible `Uniform774.quantitative` permits a separate choice of $s$. Choose integers $n\ge 0$ and $s\ge 8$ satisfying

$$\delta 2^n\ge 1, \qquad \delta s\ge 2^{25}(n+14).$$

The same $b\,2^b$ bound with $b=s^4$ then holds. For $0<\delta\le 1$, one can take $n=\lceil\log_2(1/\delta)\rceil$ and round $2^{25}(n+14)/\delta$ up to an integer. The proof controls the error cost using $e\ge 2$ and groups the remaining counting costs into a single inequality. For the manuscript’s choice of $s$, the estimate $(2^{25}(n+14))^2\le 2^n$ follows by induction starting at $64$.

## Why the argument works for arbitrary groups

The selection theorem works on finite sets of indices. It uses no arithmetic on their weights. In the counting theorem, each row now contributes the weight added to itself a specified number of times. For two assignments with the same record, the matching terms cancel. Positions that occur exactly once have coefficients zero or one. On a dissociated subset the remaining equality of subset sums identifies those coefficients. No division in the ambient group is needed.

For an arbitrary index set, enumerate only the current finite sample and transfer the coloring back along that enumeration. Because the palette was fixed before choosing the sample, Rado’s selection principle produces a global coloring. Any violation would involve two finite subsets and would reappear on a sample where the selected colors agree. This contradicts the finite construction.

## Reproduce the checks

Use Python 3.10 or later and Lean through elan. The first command checks the packaged records offline. The remaining commands build against the pinned Formal Conjectures checkout and Mathlib.

```sh
python3 -B check_package.py
git clone https://github.com/google-deepmind/formal-conjectures.git fc
git -C fc checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd fc && lake exe cache get)
python3 -B verify.py --fc fc --logs recheck-logs --report recheck.json
```

The verifier treats compiler warnings as errors and disables automatic implicit variables. For the three Open Math Agents files it skips the style check for a module docstring because the original headers use ordinary comments.

The [saved build report](checked.json) records five successful kernel replays and the axiom dependencies of all 817 named theorems, along with the source hashes and compiler version. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Local verdicts use the [pinned checker](https://github.com/lefttosolve2/open-math-agents/blob/723d40658463e078256b7cfd856481145b91066f/tools/check.sh). GitHub review and public credit are separate from local verification.

See [NOTICE](NOTICE) for attribution and licensing.
