# The octahedron construction at its endpoint

**Tanmay Patil · 20 December 2026 · Lean 4.33.1**

OpenAI Codex developed the proof, produced the Lean files and wrote these notes under Tanmay Patil’s direction. This extends the [earlier proof](../erdos-579-octahedron/README.md). [Jordan with OpenAI Codex](https://conjectures.io/results/e4934265-aa96-4bf5-a3c0-d01153dfcfaa) gave the original disproof of [Erdős problem 579](https://www.erdosproblems.com/579).

## Two results

**A finite lower bound for the original graph problem.** For any $0<c\le1$ and any $N$ there is a simple graph on $n\ge N$ vertices with no $K_{2,2,2}$ subgraph and

$$
e(G)\ \ge\ \left(\frac1{16}+\frac{c}{208}\right)n^2,\qquad
\alpha(G)<cn.
$$

Edges are unordered. This [theorem](MaskOptimum.lean#L977) reaches $1/16$ for each positive independence allowance and gives an explicit extra term. The extra term vanishes as $c$ tends to zero.

**An upper bound under a masking hypothesis.** Suppose $A$ and $B$ are two nonempty sides of an octahedron-free graph. Choose $a\in A$ uniformly and let $U$ be its set of neighbors in $B$. Suppose $U$ can be extended to a random subset $X$ of $B$ whose inclusion bits are pairwise independent and each fair. Extra finite uniform randomness is allowed. If $\alpha(G)<x^2\min(|A|,|B|)$ for $x>0$, then

$$
\frac{e(A,B)}{|A||B|}\le\frac14+9x.
$$

This [bound](MaskOptimum.lean#L746) also applies to a selected subset of the cross edges satisfying the same hypothesis. A separate [optimality theorem](MaskOptimum.lean#L957) concerns the label construction of the [proof guide](../erdos-579-octahedron/NOTE.md). With two equal sides, the largest limiting coefficient attainable from its cross edges under the masking hypothesis on the base labels is exactly $1/16$. The upper bound on a label system is applied before taking graph lifts. It needs no independence assumption between copies of the same label.

The general Ramsey–Turán density remains between $1/16$ and the [known upper bound](https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0579) of $1/8$. No general upper bound below $1/8$ is claimed.

## A mixture that reaches the endpoint

In the earlier construction, an auxiliary graph $H$ has vertices indexed by $I$. The random label $U\subseteq I$ seen by a vertex on the other side has mean fraction $p/2$, where $p=k/(2k+1)$. Two labels are compatible if no star of $H$ has both leaves in their intersection and its center in their union. A relation hits at level $\eta$ if every set of mass at least $\eta$ contains a related pair. A loop counts. The previous [mask estimate](../erdos-579-octahedron/NOTE.md) achieves compatibility hitting at any prescribed level.

Set $k=\lfloor 6/c\rfloor$. Start with compatibility hitting at $c/6$ and the auxiliary graph built at $c/3$. Independently, with probability $1/(k+1)$ replace the label by an unconstrained uniform subset of $I$. The unchanged labels still force compatibility hitting at $c/3$. Indeed a family with no compatible pair has mass at most $c/6$ in every unchanged slice and at most one in the replacement slice. The replacement probability is at most $c/6$ and the unchanged part has weight strictly below one. The new law remains dominated on increasing events by uniform subsets.

The cross fraction now equals

$$
\frac{1/2+kp/2}{k+1}=\frac{k+1}{2(2k+1)}.
$$

The previous graph lifts give equal sides and independence number less than $cn$. Dividing the cross fraction by four gives $1/16+1/(32k+16)$, at least $1/16+c/208$ because $k\le6/c$ and $c\le1$.

## Why a fair extension is restrictive

Suppose $H$ hits at $x^2$ and every fixed star has probability at most $2x^2$ of being contained in the random label. The star bound holds in both applications.

* In the label construction, all labels containing a given star are mutually incompatible.
* In the graph itself, let $H$ be the graph on $B$. All common neighbors in $A$ of a star in $B$ induce a graph of maximum degree at most one. Two such stars joined by every cross edge would contain the octahedron, with the centers forming one part. At least half the common neighbors can therefore be taken independent.

Write $u_i=1_{\{i\in U\}}$, $q_i=\mathbb E u_i$ and $z_j=2\,1_{\{j\in X\}}-1$. The $z_j$ are orthonormal. Fix $2x\le t<3/8$. We bound the proportion of vertices with $q_i>1/4+2t$.

1. For each $i$, Bessel’s inequality gives $\sum_j (\mathbb E u_i z_j)^2\le1$. At most $1/t^2$ indices satisfy $-\mathbb E u_i z_j>t$.
2. A vertex $i$ has at most $1/(t^2-2x^2)$ neighbors $j$ with $\mathbb E u_i u_j>t$. If there are $m$, the sum $W$ of their indicators $u_i u_j$ has mean at least $mt$ and second moment at most $m+2x^2 m^2$ by the star bound. Compare $(\mathbb E W)^2$ to $\mathbb E W^2$.
3. Every edge between two of the designated vertices is counted in step 2 or in at least one direction in step 1. Indeed, writing $X_i$ for the inclusion bit, the inequality $(X_i-u_i)(X_j-u_j)\ge0$ gives
   $q_i+q_j\le 1/2+2\mathbb E u_i u_j-\mathbb E u_i z_j-\mathbb E u_j z_i$.
4. Each induced subgraph on those vertices has average degree at most $2/t^2+1/(t^2-2x^2)$. Repeatedly take a vertex of at most that degree and discard it and its neighbors. Since $H$ hits at $x^2$, the original proportion is at most
   $x^2(1+2/t^2+1/(t^2-2x^2))\le 17x^2/(4t^2)$.

Let $R(t)$ be the average of $(q_i-1/4-2t)_+$, where the positive part of $u$ is $\max(u,0)$. It is zero at $t\ge3/8$. By step 4,

$$
R(t)-R(9t/8)\le \frac{17x^2}{16t}.
$$

Descending the resulting geometric progression gives $R(t)\le10x^2/t$ for $t\ge2x$. Taking $t=2x$ proves the stated bound. The constant 9 has not been optimized.

For a uniform finite population of labels, domination on increasing events by fair product measure yields a fair extension. Duplicate each label once per Boolean vector and each vector once per label. Connect copies if the label is contained in the vector. For any set of label copies take the increasing closure of its labels. Domination implies Hall’s inequality for that set, so a perfect matching supplies the extension. The [Lean proof](MaskOptimum.lean#L654) uses only the finite marriage theorem.

## Scope of the optimum

[Feasible](MaskOptimum.lean#L776) packages a finite base graph with the graph-lift property, a uniform label population admitting a fair extension, the compatibility hitting condition and a lower bound on the mean cross fraction. At parameter $\delta$ the base graph itself hits at $3\delta$ by taking a singleton fiber. Applying the preceding estimate with $x^2=3\delta$ and letting $\delta$ decrease to zero proves the upper bound for this class. The mixture proves attainability. The Lean statement quantifies over every positive $\delta$ with $3\delta\le1$.

## Reproduction

Keep this folder beside the [base record](../erdos-579-octahedron/README.md). Use its pinned Formal Conjectures checkout with Mathlib dependencies. From this directory run

```sh
python3 -B check_mask.py
python3 -B verify_mask.py --fc "$fc" --report recheck.json --logs recheck-logs
```

[The verifier](verify_mask.py) compiles both files in a fresh directory, replays both modules with `leanchecker`, and audits every theorem in both files. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. [The report](verified-mask.json) records the checked source hashes. The earlier Open Math Agents local checker verdict applies only to the base file. This extension is a local Lean verification with no claim of independent mathematical review.

The [license and attribution](../erdos-579-octahedron/NOTICE) of the base record apply here as well. Code is under Apache 2.0. Prose and verification data are under CC BY 4.0.
