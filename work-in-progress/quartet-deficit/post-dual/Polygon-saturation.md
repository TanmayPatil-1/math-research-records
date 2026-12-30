# A lower bound for saturation by triangulations of a convex polygon

> **Working draft · 29 December 2026.** This argument is awaiting review. See the [scope and open questions](../README.md) before using it.

## Abstract

A graph on the vertices of a convex $n$-gon is saturated triangulation-free if it contains no triangulation but acquires one whenever any missing diagonal is added. We count boundary edges as present. Let $\sigma(n)$ denote the minimum number of edges of such a graph. We prove
$$
 \sigma(n)\ge (1+c)n\log_2 n-O(n\log\log n),
 \qquad
 (1+c)^{1+c}=2c^c,\qquad c=0.2938153733\ldots .
$$
Together with the construction of Garber, Keller, Nissenbaum and Aviram, this determines the order of growth $\sigma(n)=\Theta(n\log n)$. The proof uses the two sides of each missing diagonal and an asymmetric version of the biclique covering argument. A separate ordered argument gives the explicit bound $\sigma(n)\ge\sum_{j=1}^n\lfloor\log_2j\rfloor$. We also give a correspondence with minimally incompatible quartets on cyclically consecutive pairs.

## 1. Background and notation

Put the vertices $1,\ldots,n$ in clockwise order, $n\ge4$. A triangulation consists of all boundary edges and $n-3$ pairwise noncrossing diagonals. Write $H$ for a graph on these vertices containing the boundary cycle. A *blocker* is a set of diagonals meeting every triangulation. The missing diagonals of $H$ form an inclusion-minimal blocker exactly when $H$ is saturated triangulation-free. Thus the maximum cardinality of an inclusion-minimal blocker is $\binom n2-\sigma(n)$. Terminology for blockers varies, so we specify inclusion-minimality throughout.

Garber, Keller, Nissenbaum and Aviram [proved that $\sigma(n)=O(n\log n)$ and obtained an interval of attainable sizes](https://arxiv.org/pdf/2508.12789#page=3) in Theorem 1.3 of *On saturated triangulation-free convex geometric graphs*. Their [equation (5)](https://arxiv.org/pdf/2508.12789#page=14) exhibits the coefficient $19/4$ in an asymptotic construction. Our lower bound concerns every saturated triangulation-free graph. It does not assume the recursive structure of that construction.

## 2. Orientation and two paths in opposite arcs

For $i\ne j$ let $[i,j]$ denote the clockwise boundary arc from $i$ to $j$, including its endpoints. Call the ordered pair $i\to j$ usable when $ij\in E(H)$ and the polygon on $[i,j]$ can be triangulated using $H$. For a single boundary step the latter requirement is vacuous.

**Lemma 1.** Each edge has at most one usable direction. For every missing diagonal $ij$ there is a vertex $z$ strictly on the arc $[i,j]$ with $i\to z$ and $z\to j$ usable, and a vertex $w$ strictly on $[j,i]$ with $j\to w$ and $w\to i$ usable.

*Proof.* If an edge were usable in both directions, we could join the two triangulations along that edge to triangulate the entire polygon. The same conclusion holds for a boundary edge if its long direction were usable. For a missing diagonal, take a triangulation after adding it. This triangulation uses $ij$. On each of its two sides, the third vertex of the triangle incident with $ij$ gives the required two arcs, together with triangulations on their respective sides. All those edges belong to $H$. $\square$

In the linear order $1<\dots<n$ call a usable arc $u\to v$ increasing if $u<v$, decreasing otherwise. For $i<j$ the path through $z$ in Lemma 1 has two increasing arcs. The path through $w$ has one increasing and one decreasing arc. In fact either $w<i$ or $w>j$.

## 3. A weighted covering estimate

We use the following form of the deletion argument for biclique covers. For background on classical biclique covering bounds, including Hansel's inequality, see [Chistikov, Iván, Lubiw and Shallit, Section 2](https://arxiv.org/pdf/1509.07588#page=3).

**Lemma 2.** Let $V$ be a set of $m$ vertices. Suppose rectangles $(A_i,B_i)$, with disjoint sides $A_i,B_i\subseteq V$, cover all unordered pairs apart from an exceptional graph of maximum degree at most $\Delta$. To cover a pair, one endpoint must lie in each side of some rectangle. Write $s=\sum |A_i|$ and $\ell=\sum |B_i|$. For any $0<p<1$,
$$
 s\log_2\frac1{1-p}+\ell\log_2\frac1p
 \ \ge\ m\log_2\frac m{\Delta+1}.                              \tag{1}
$$

*Proof.* For each rectangle independently delete its first side with probability $p$, otherwise its second side. Every surviving pair is exceptional, so there are at most $\Delta+1$ survivors. A vertex appearing $a$ times in first sides and $b$ times in second sides survives with probability $(1-p)^ap^b$. Summing and using the arithmetic-geometric mean inequality,
$$
 \Delta+1\ge m(1-p)^{s/m}p^{\ell/m}.
$$
Taking logarithms gives (1). $\square$

## 4. Two different covers using the same incidences

Fix a positive integer $D$. Let $V$ be the set of vertices of $H$ with degree at most $D$, and let $Z$ consist of the remaining vertices. Write $m=|V|$, and assume for now $m>0$. Count the usable edges between $V$ and $Z$, letting $S$ be the number increasing and $L$ the number decreasing. By Lemma 1,
$$
 S+L\le |E(H)|.
$$
This degree separation allows every edge used in a cover to be counted at only one center.

Declare a pair of vertices in $V$ exceptional if it is an edge of $H$ or has a common neighbor belonging to $V$. The exceptional graph has maximum degree at most $D+D(D-1)=D^2$. Every other pair is missing and both middle vertices in Lemma 1 must belong to $Z$. Put
$$
 Q=m\log_2\frac m{D^2+1}.
$$

**Increasing paths.** For each $z\in Z$, take the first side of a rectangle to be all $i\in V$ with $i<z$ and $i\to z$ usable. Take its second side to be all $j\in V$ with $j>z$ and $z\to j$ usable. These rectangles cover every nonexceptional pair by the increasing path in Lemma 1. Every increasing incidence between $V,Z$ occurs exactly once. Lemma 2 with $p=1/2$ gives
$$
 S\ge Q.                                                         \tag{2}
$$

**Paths going around the end of the order.** For each $z\in Z$ use two rectangles, one on each side of $z$ in the linear order. On the left, put vertices $x<z$ with usable $x\to z$ in the first side and those with usable $z\to x$ in the second. On the right, put vertices $x>z$ with usable $z\to x$ in the first side and those with usable $x\to z$ in the second. In every case $x\in V$. Each rectangle has disjoint sides by the uniqueness of orientation. These rectangles need only *contain* the pairs witnessed through $z$, so no additional order relation between their two sides is needed.

For a nonexceptional pair $i<j$, the other middle vertex $w$ of Lemma 1 is outside $[i,j]$ in the linear order. If $w>j$, use the left rectangle at $w$. If $w<i$, use the right one. Thus these rectangles also cover every nonexceptional pair. Each increasing incidence occurs once on a first side, and each decreasing incidence once on a second side. Equation (1) gives
$$
 S\log_2\frac1{1-p}+L\log_2\frac1p\ge Q.                        \tag{3}
$$

Write $\alpha=\log_2(1/(1-p))$, $\beta=\log_2(1/p)$. When $0<p<1/2$ we have $\beta>\alpha$, so (2) and (3) imply
$$
 |E(H)|\ge S+L\ge\left(1+\frac{1-\alpha}{\beta}\right)Q .
$$
Let $c$ be the unique solution in $(0,1)$ to $(1+c)\log_2(1+c)-c\log_2 c=1$. The function on the left increases from zero to two, since its derivative is $\log_2((1+c)/c)$. Taking $p=c/(1+c)$ gives $\alpha+c\beta=1$. We have proved the finite inequality
$$
 \boxed{\quad |E(H)|\ge(1+c)m\log_2\frac{m}{D^2+1}\quad} .        \tag{4}
$$

**Theorem 3.** Every saturated triangulation-free graph on a convex $n$-gon has at least $(1+c)n\log_2 n-O(n\log\log n)$ edges.

*Proof.* We may assume $|E(H)|\le2n\log_2 n$, since a larger value gives the assertion immediately. Take $D=\lceil(\log_2 n)^2\rceil$. The number of vertices of degree greater than $D$ is $O(n/\log n)$ by the degree sum, so $m=n-O(n/\log n)$. Substituting into (4) proves the result. $\square$

## 5. An explicit bound for all sizes

Here is a separate exact count for a related ordered graph problem. It gives a lower bound useful before the asymptotic estimate in Theorem 3 takes effect.

**Proposition 4.** Every saturated triangulation-free graph $H$ on a convex $n$-gon has at least
$$
 b(n)=\sum_{j=1}^n\lfloor\log_2 j\rfloor
$$
edges.

*Proof.* Retain the usable increasing edges. For every $i<j$ with $j-i\ge2$, an interior two-edge path through some $k\in(i,j)$ already exists in the retained graph if $ij$ was missing, by Lemma 1. It also exists if $ij$ was retained, by taking the triangle incident with $ij$ in the triangulation of $[i,j]$. The unit edges of the order are retained.

Process the discarded edges in increasing order of length. If $ij$ still lacks an interior two-edge path then $j-i\ge3$. By induction $[i,j-1]$ has a path through some $k$. Adding $kj$ suffices, since $ik$ is present. This adds at most one edge per discarded edge. Thus the resulting ordered graph $F$ has at most $|E(H)|$ edges, contains all unit edges, and has an interior two-edge path for every pair of distance at least two, including its own edges.

For any graph with these properties on $r\ge2$ ordered vertices, let $R_i$ be the last vertex joined to $i$ on its right for $i<r$, and put $p=\min_{i<r}R_i$. Every vertex left of $p$ has an edge to $p$ or beyond it. Choose $i_0$ with $R_{i_0}=p$. For any $j>p$ an interior two-edge path from $i_0$ to $j$ must use an intermediate vertex at most $p$. Consequently the graph of edges $ij$ with $i\le p\le j$ touches every vertex. It is connected. Indeed every edge strictly spanning $p$ factors through an interior vertex, giving a shorter edge spanning $p$ and sharing an endpoint. Iteration reaches an edge incident with $p$. At least $r-1$ edges span $p$.

The two intervals on either side of $p$, excluding $p$, inherit the hypotheses. Conversely their graphs can be joined by the full star at $p$. For a pair from $i\le p-2$ to $p$, use $i+1$ as the intermediate vertex, and likewise on the other side. Thus the minimum $B(r)$ of the ordered graph problem satisfies
$$
 B(0)=B(1)=0,\qquad
 B(r)=r-1+\min_{u+v=r-1}(B(u)+B(v)).
$$
Now $B(r)+2r$ is exactly the minimum sum of leaf depths of a binary tree on $r+1$ leaves. In a minimum tree the depths differ by at most one, since otherwise exchanging a shallowest leaf and the parent of two deepest sibling leaves reduces the sum. A balanced tree realizes these depths. Hence $B(r)=b(r)$ by counting leaves on the two depths, as in [the ordered calculation](Consecutive-exact.md). Apply this to $F$. $\square$

This proposition also implies the logarithmic order of $\sigma(n)$ without the degree argument. The stronger constant in Theorem 3 uses the two different directions of traversal together.

## 6. A correspondence with quartet incompatibility

Place $n$ taxa $x_1,\ldots,x_n$ in cyclic order, and write $P_i=x_ix_{i+1}$ with indices modulo $n$. A diagonal $ij$ of the index polygon corresponds to the quartet $P_i\mid P_j$. A binary phylogenetic tree displays a quartet if there is an edge separating its two pairs. Equivalently the two paths joining their respective leaves are disjoint. In a binary tree failure is equivalent to an edge crossing both pairs, by restriction to the four leaves.

**Proposition 5.** A family of quartets on these cyclically consecutive pairs is compatible if and only if the index polygon admits a triangulation avoiding the corresponding diagonals. In particular the maximum size of a minimally incompatible family in this class is $\binom n2-\sigma(n)$.

*Proof.* Suppose a tree displays the family. Let $C_i$ denote the path joining $x_i,x_{i+1}$. Consecutive paths meet, including $C_n,C_1$. If $C_i,C_j$ meet, with $i<j$ and $j-i\ge2$, the connected union of the intervening paths meets both. Three pairwise intersecting subtrees have a common point, as seen by taking the median of three pairwise meeting points. Hence some $C_k$, $i<k<j$, meets both. Take the triangle $(i,k,j)$ and recurse on the intervals $[i,k]$ and $[k,j]$. Starting at $(1,n)$ this yields a triangulation using only path contacts. It avoids all required quartet diagonals.

Conversely take an avoiding triangulation. Make a vertex per triangle, join triangles sharing a diagonal and attach the leaf $x_i$ at the triangle meeting boundary edge $(i-1,i)$. This is an unrooted binary tree. Each internal edge across a diagonal $ij$ separates the two intervals of boundary edges on its sides, and therefore splits exactly the two consecutive pairs $P_i,P_j$. Since none is a listed diagonal, no tree edge crosses both pairs of a listed quartet. The tree displays all requirements.

The correspondence takes a single deletion of a quartet to allowing the corresponding diagonal. This proves the minimality statement. $\square$

Consequently Theorem 1.3 of [Garber, Keller, Nissenbaum and Aviram](https://arxiv.org/abs/2508.12789) yields minimally incompatible families of quartets of every size from $n-2$ through $n^2/2-Cn\log n$ for all sufficiently large $n$, for a suitable constant $C$. This implication uses only the cycle class. The bound of Theorem 3 on the maximum in that class does not give an upper bound for arbitrary quartet families.

There is also a support characterization. In a minimally incompatible family with all taxa used, the graph of prescribed pairs is connected and has no cut vertex. If it were disconnected, the subfamilies internal to its components would each be compatible by minimality. Gluing their displays as separate branches would also display every quartet with pairs in different components. If a component carried the entire family, all the others would consist of unused taxa. The same argument works at a cut vertex $x$ after adjoining $x$ to each component of the deletion. In each component display, replace the copy of $x$ by an attachment to a common center bearing the single leaf $x$. A path using $x$ does not enter any other component branch. This serves all quartets joining different pieces and gives the same contradiction. Trivial pieces with one or two taxa use the unique trivial tree. In particular, when the graph of prescribed pairs has exactly $n$ edges it is a cycle, so the preceding result applies.

## 7. Checks and subsequent refinements

[The finite checker](audit_polygon.cpp) generates all binary trees and all triangulations through $n=9$. Every tree's set of failed cyclic quartet diagonals contains a triangulation, and every triangulation occurs exactly as the set of failed diagonals of at least one tree. Thus both directions of Proposition 5 hold simultaneously for every cyclic family in these sizes. Independently the checker takes the upward closure of the triangulation masks, enumerates every maximal graph outside this closure, verifies the two directional witnesses and checks Proposition 4. The [counts](polygon-audit.csv) give $\sigma(n)=4,7,10,14,18,23$ for $n=4,\ldots,9$. The counts are for labeled polygons with fixed cyclic order.

A [subsequent stability argument](Strict-polygon.md) proves that the coefficient $1+c$ in Theorem 3 can be increased by a positive absolute constant. In the opposite direction [three small templates](Cyclic-templates.md) and the [polygon conversion](../post-pair/Cyclic-frames.md) give an upper coefficient below $1.641$.
