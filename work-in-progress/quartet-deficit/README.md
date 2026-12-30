# Working notes on the unrestricted quartet bound

**Unfinished argument · 30 December 2026 · Independent review pending**

Tanmay Patil directed the project. OpenAI Codex and parallel Codex agents developed the mathematics, code and drafts. This working folder is separate from the [archived results](../../records/quartet-systems/NOTE.md). It carries no verification label or priority claim. If an older note and a paper disagree, use the paper for the scope of the archived result.

## Where to resume

A quartet family on n leaves is irredundant if each member can fail in a tree displaying all the others. Let the deficit be the number of unordered leaf pairs minus the number of quartets. The [current draft](post-pair/Superlinear.md) proposes that every such family has deficit at least $(1-o(1))n\log^* n$. The iterated logarithm counts how many times one must take a binary logarithm to reach at most one. The proposed bound still leaves a gap to the order $n\log n$ in the [disjoint-list construction](../../records/quartet-systems/papers/Disjoint-arm-quartets.pdf).

1. Check the sparse-square estimates, including the quadruple count used for exceptional paths. Compare the [interpolation proof](post-pair/Sparse-squares.md) with the [shorter estimate](post-dual/Sparse-square-short.md). Verify which conclusions each version supplies before substituting one for the other.
2. Check the projections and end branches in Sections 1–3 against the [transition argument](post-dual/Tensor-transitions.md). The [abstract counterexample](post-dual/Multiplexed-tree-lines.md) explains why the four actual labels of a quartet matter.
3. Audit the product-space estimate in Section 4 on every restricted support. Then trace the dimension spent in each quotient and the symmetric matrices supported on a single atom in Section 5. Recheck the iteration bound in Section 6.
4. The [conditional crossed-test lemma](../../records/quartet-systems/lean/SupCross.lean) gives a polynomial count in the coordinate dimension. The draft uses a coarser count. Replacing that term alone leaves the cost from the number of atoms. A stronger unrestricted bound would still require an argument controlling that cost.

## Other lines of work

The [incomplete-grid analysis](post-pair/Incomplete-arms.md), [median rank argument](post-pair/Median-rank.md) and [path refinement](post-pair/Median-paths.md) explore restrictions on the compared pairs. An [earlier approach](post-dual/Unrestricted-gain.md) targets a linear improvement. Supporting notes, finite tables and scripts are retained with their relative links. Some overlap later manuscripts. Earlier numerical tables cover only their stated ranges.

Original notes and data use [CC BY 4.0](../../LICENSE-NOTES). Original code uses [MIT](../../LICENSE-CODE). Prior work remains with its respective authors. File integrity can be checked from this directory with `shasum -a 256 -c SHA256SUMS`.
