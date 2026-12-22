# Erdős #774 · Earlier proofs and what this archive establishes

**Attribution update, 22 December 2026**

Our proof gives an affirmative answer. Two earlier records already cover the integer problem. One also proves the uniform theorem for arbitrary abelian groups. We claim no priority for either result or for the quantitative bound.

## Earlier records

- **Mark Lewko.** In [the Lean project dated 13 December 2026](https://github.com/mrklwk/sidon-decomposition/commit/da9acc7e8752b9d75def28d6ed71bece592f771b), [`Sidon.partition`](https://github.com/mrklwk/sidon-decomposition/blob/da9acc7e8752b9d75def28d6ed71bece592f771b/Solution.lean#L12-L18) chooses a finite number of colors from the extraction fraction alone, before the group or set is specified. Lewko’s [project credits](https://github.com/mrklwk/sidon-decomposition/tree/da9acc7e8752b9d75def28d6ed71bece592f771b#scope-and-provenance) describe his working manuscript and direction of the project, and OpenAI Codex’s work on the formalization. This is a separate result from his [June paper on bounded torsion](https://arxiv.org/abs/2606.06669).
- **JenW1N.** [Conjectures.io](https://conjectures.io/problems/erdos774-erdos-774) lists an approved Lean solution for the integer question on 15 December 2026. The [Erdős problem page](https://www.erdosproblems.com/774) links to [the result](https://conjectures.io/results/697cba67-ca9f-4e38-9825-f3785e92c738).

These are a Git commit date and a review date. They do not establish the order in which the authors found their proofs. We learned about JenW1N’s record after assembling our integer proof, and about Lewko’s general theorem after checking our group proof. The source files and their original checks remain unchanged.

## Why the statements overlap

A set is dissociated when different finite subsets have different sums. Suppose every finite sample contains a dissociated subset of size at least a fixed fraction $\delta>0$ of the sample. Lewko’s partition theorem gives a coloring in which every color class is dissociated. Embedding the natural numbers into the integers preserves and reflects equality of finite sums. Restricting the coloring to the original set gives the required finite partition.

There is also a short way to deduce the existence of a uniform bound for **indexed weights** from the group theorem. A cancellative commutative monoid embeds into its group of differences. Among indices of any one weight, a dissociated subfamily has size at most one, so that weight occurs at most $\lfloor 1/\delta\rfloor$ times. Choose one representative per distinct weight in a finite sample of weights. Extraction on the representatives gives the same fraction for the distinct weights. Apply the group theorem, then give repeated occurrences of each weight distinct secondary colors. In a single combined color the weights are distinct and form a subset of a dissociated class. This observation is a mathematical comparison. Our Lean proof treats indexed weights directly.

## What the formalizations do

Both proofs use signed relations and recover missing bits using a dissociated subset. The selection arguments differ. Lewko’s project [selects a level](https://github.com/mrklwk/sidon-decomposition/blob/da9acc7e8752b9d75def28d6ed71bece592f771b/Sidon/Selection.lean#L143) in a process that resamples labels and [combines repeated trials](https://github.com/mrklwk/sidon-decomposition/blob/da9acc7e8752b9d75def28d6ed71bece592f771b/Sidon/Assemble.lean). Our [finite selection argument](https://github.com/TanmayPatil-1/math-research-records/blob/e991b2c661fb9720bde980c49e805ea547a5e820/records/erdos-774-complete/GUIDE.md) uses degree modulo two, a binary tree and rounding to select levels and labels simultaneously.

Lewko’s [partition proof](https://github.com/mrklwk/sidon-decomposition/blob/da9acc7e8752b9d75def28d6ed71bece592f771b/Sidon/Partition.lean#L25-L39) uses bit strings of a dimension [chosen by a finite sum estimate](https://github.com/mrklwk/sidon-decomposition/blob/da9acc7e8752b9d75def28d6ed71bece592f771b/Sidon/Tail.lean#L87). His project [describes the scope of its quantitative claims](https://github.com/mrklwk/sidon-decomposition/blob/da9acc7e8752b9d75def28d6ed71bece592f771b/formalization.yaml). The two Lean statements use different parameterizations. We do not infer an improvement over his manuscript.

Our [`Uniform774.quantitative`](https://github.com/TanmayPatil-1/math-research-records/blob/09e78e8b7c39e01d43ab354d70ea04c5325410cd/records/erdos-774-uniform/Uniform774.lean#L744-L750) allows integers $n\ge 0$ and $s\ge 8$ with $\delta 2^n\ge 1$ and $\delta s\ge 2^{25}(n+14)$. Each color consists of a residue modulo $b=s^4$ and a string of $b$ bits. This gives at most $b\,2^b$ colors.

## Open Math Agents

[PR #328519](https://github.com/lefttosolve2/open-math-agents/pull/328519) merged the reduction to two finite statements. [PR #335890](https://github.com/lefttosolve2/open-math-agents/pull/335890) contains proofs of those statements. The [complete Lean proof](https://github.com/TanmayPatil-1/math-research-records/tree/e991b2c661fb9720bde980c49e805ea547a5e820/records/erdos-774-complete) and [the five-module verification record](https://github.com/TanmayPatil-1/math-research-records/tree/09e78e8b7c39e01d43ab354d70ea04c5325410cd/records/erdos-774-uniform) are available separately.

Tanmay Patil directed this work. OpenAI Codex developed the proof, Lean code and checks and prepared this comparison.
