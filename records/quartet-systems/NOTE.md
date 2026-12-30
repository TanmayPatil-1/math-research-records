# Partial splits and essential quartets

**LEAN-VERIFIED** for the formal statements identified in each package. **EXACT COMPUTATION** for the specified finite checks. The written extensions await independent review.

Tanmay Patil directed the research. OpenAI Codex and parallel Codex agents developed the arguments, formalizations, tests and text. Prepared 29–30 December 2026.

[Verification guide](VERIFICATION.md) · [File digests](SHA256SUMS) · [Earlier five-state proposal](../perfect-phylogeny-five/NOTE.md)

A quartet ab|cd asks for the paths from a to b and from c to d to have no vertex in common in a tree. How many such requirements can be essential to a contradiction? Let I(n) be the largest number on n labelled leaves for which no tree satisfies all requirements, but deleting any one allows a tree.

The [essential quartets paper](papers/Essential-quartets-v2.pdf) gives a formal proof that I(n)/n² tends to 1/2. The [disjoint-list paper](papers/Disjoint-arm-quartets.pdf) asks how far I(n) falls below the number of unordered leaf pairs. Its written construction proposes

$$
I(n) \ge \binom{n}{2}-n\lfloor\log_2 n\rfloor-7731n
\qquad(n>2^{9600}).
$$

Lean checks parts of that construction under explicit hypotheses. The general construction of the trees witnessing each deletion remains a written argument. The upper estimate in that paper applies only to specified comparisons on disjoint lists with a complete grid. **The sharp unrestricted bound remains open in this work.**

## Papers and reproducible packages

Each ZIP contains a guide, sources and expected outputs. The papers explain the prior work and the hypotheses of each result. Start with the first row for the general quartet problem, or the last two rows for partial splits.

| Paper | What it studies | Download |
|---|---|---|
| [Essential quartets, version 2](papers/Essential-quartets-v2.pdf) | Minimal contradictions, minimal descriptions of a unique tree and irredundant compatible families all have the same leading term. | [Review ZIP](packages/Essential-quartets-v2-review.zip) |
| [Extremal families on forests](papers/Forest-quartets.pdf) | Prescribed pairs are edges of a fixed host. An edge-cut recurrence gives the proposed maximum on each host tree. | [Review ZIP](packages/Forest-quartets-review.zip) |
| [Polygon saturation](papers/Polygon-saturation.pdf) | Pairs follow a cyclic order. Missing diagonals connect the quartet problem to minimal blockers of polygon triangulations. | [Review ZIP](packages/Polygon-saturation-review.zip) |
| [Single-list grids](papers/Single-list-quartets.pdf) | In the specified class with at most n/log₂ n auxiliary labels, the proposed deficit is n log₂ n + n log₂ log₂ n + O(n). | [Review ZIP](packages/Single-list-quartets-review.zip) |
| [Disjoint lists](papers/Disjoint-arm-quartets.pdf) | A lower construction for unrestricted I(n) and a separate upper bound for comparisons in a restricted class. | [Review ZIP](packages/Disjoint-arm-quartets-review.zip) |
| [Partial-split locality](papers/Partial-split-locality.pdf) | For characters with at most s states and at most two nonsingleton states, the threshold is s when s ≥ 4 and n > 3(s − 2). | [Review ZIP](packages/Partial-split-locality.zip) |
| [Threefold boundary](papers/Partial-split-boundary.pdf) | At n = 3(s − 2) the upper estimates combine written reductions and finite cases. The companion locality package is included. | [Review ZIP](packages/Partial-split-boundary.zip) |

The [short standalone proof](packages/Quartet-obstruction-proof.zip) isolates the leading term for I(n). The [crossed-test lemma](lean/SupCross.lean) gives a separate conditional bound of n t⁴ for supporting sets represented by t binary coordinates. Its [assumptions and replay](VERIFICATION.md#crossed-tests) matter when applying it.

The partial-split results impose a restriction on the states. The [unrestricted five-state proposal](../perfect-phylogeny-five/NOTE.md) has its own evidence and [review request](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1478). These follow-ups do not change that submission. No claim of priority or external acceptance is made.

Original notes and data use [CC BY 4.0](../../LICENSE-NOTES). Original code uses [MIT](../../LICENSE-CODE) unless separately identified. The licenses of third-party work remain unchanged.
