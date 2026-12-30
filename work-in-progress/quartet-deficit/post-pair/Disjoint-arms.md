# Exact external tests on disjoint trees

> **Working draft · 29 December 2026.** This argument is awaiting review. See the [scope and open questions](../README.md) before using it.

Fix disjoint nonempty sets of taxa called arms $A_1,\ldots,A_t$. In each $A_i$ fix an arbitrary tree $R_i$ on these taxa as **vertices**, with $m_i\ge1$ edges called steps. Put $M=\sum_i m_i$ and allow $b\ge0$ additional taxa, so $n=M+t+b$. Use the following quartet types.

* Every two steps in distinct arms are compared. These comparisons are called the cross grid.
* Two disjoint steps in a common arm may be compared.
* A step $e$ in one arm may be compared with any pair $xy$ entirely outside that arm.

The third type includes the first. It allows the graph of all prescribed pairs to have cycles. All these families are compatible. Make each arm a clade, with its own tree obtained by adding pendant leaves for the labels to the vertices of $R_i$, suppressing degree-two vertices, and refining. A family is irredundant if every member has a private display that displays all the others and fails that member.

Write $H(w_1,\ldots,w_k)$ for the smallest weighted sum of leaf depths over full binary rooted trees with these leaf weights. A single leaf has depth zero. Let $C(R)$ be zero for a tree of a single vertex. On a tree with $r\ge1$ edges let it be $r-1$ plus the minimum sum of the two child costs over single-edge cuts.

**Theorem.** The full spectrum of sizes of irredundant families of the indicated types is the integer interval from $\sum_{i<j}m_i m_j$ to
$$
 \boxed{\binom M2+M(t+b-1)-\sum_i C(R_i)- H(m_1,\ldots,m_t,0^b).}            \tag{1}
$$
Here $0^b$ denotes $b$ zero weights. The maximum is attained by a family whose prescribed-pair graph is a forest. In particular, even when the support may have cycles, the maximum is at most
$$
 D(n)=\binom n2-n\lceil\log_2 n\rceil+2^{\lceil\log_2 n\rceil}-1.
$$
If additional quartet types are allowed, the number of members of the indicated types is still bounded by (1) in any irredundant family containing the cross grid, including any minimally incompatible family. This is by deleting all additional types. The following proof uses the fixed-host bound from [Fixed-host.md](../post-dual/Fixed-host.md) inside each arm. The external part is independent of that result.

## 1. The packing bound

For each step $e$ in $A_i$ let $G_e$ be the graph on all taxa outside $A_i$ with edges $xy$ when $e\mid xy$ is present. It includes all steps of the other arms. It is a forest. A cycle would make any one of its tests redundant, since the other paths on the cycle would give a connected route between its ends avoiding the path of $e$.

Write $c_e$ for the number of components of $G_e$, including isolated vertices. Put $c_i=\min_{e\in R_i} c_e$. Then
$$
 \sum_i 2^{-c_i}\le 1,\qquad\text{with strict inequality if } b>0.       \tag{2}
$$

Indeed, for steps $e,f$ in distinct arms $A_i,A_j$, take a private display failing $e\mid f$. Their two paths meet in a nonempty connected set $J$. In the geometric tree with $J$ removed the four endpoints are in distinct components. Paths from the endpoints to $J$ arrive through different branches, by the definition of the intersection. All other steps of $A_i$ avoid the path of $f$, so $A_i$ is contained in the two components of the endpoints of $e$ by connectedness on either side of $R_i-e$. The same holds for $A_j$ and $f$.

Let $S$ be the union of the leaf sets in the two components containing endpoints of $e$. Then $S$ contains $A_i$, misses $A_j$ and is a union of whole components in each external graph, apart from the respective excluded arm. Indeed all edges of $G_e-f$ and $G_f-e$ have paths avoiding $J$, and the endpoints of $e$ are both inside $S$, those of $f$ both outside.

Choose a uniformly random odd subset $Z$ of the $n$ taxa. The event at $e$ is that $Z$ meets each component of $G_e$ evenly. It has probability $2^{-c_e}$ since the nonempty arm $A_i$ is free to supply the remaining parity. On the event at $e$, $|S\cap Z|$ is odd. On the event at $f$ it is even. Taking a step of minimum $c_e$ in each arm gives (2). If $b>0$ then a singleton subset consisting of an additional taxon realizes none of these events, proving strictness.

There exists a full binary tree with $t+b$ leaves, one for each arm and each additional taxon, in which arm $i$ has depth at most $c_i$. In fact, if $b>0$, first append $b$ sufficiently large lengths to the $c_i$ so the sum in (2) stays at most one. Sort all lengths increasingly and successively take disjoint dyadic intervals of the prescribed sizes from left to right in $[0,1)$. Each left endpoint is a multiple of its interval size. In the resulting binary prefix tree contract vertices having just one child. Thus
$$
 \sum_e c_e\ \ge\ \sum_i m_i c_i\ \ge\ H(m_1,\ldots,m_t,0^b).          \tag{3}
$$

Counting the $n-m_i-1-c_e$ edges of each external forest and correcting for the cross grid counted twice gives
$$
 Q_{\rm ext}
 =\binom M2+M(t+b-1)-\sum_i\binom{m_i}2-\sum_e c_e.
$$
The internal contribution in arm $i$ is at most $\binom{m_i}2-C(R_i)$ by the fixed-host bound. This proves the upper estimate (1).

## 2. Sharpness

Choose a full binary tree attaining the weighted depth minimum. Replace each terminal arm by its host $R_i$ and each other terminal by its single taxon. Bottom up, form a host tree on each larger group by joining its two child hosts by any one bridge. Continue the recursive division inside each arm according to a minimizing sequence for $C(R_i)$.

At each division compare all host edges of one child with all host edges of the other. The resulting family is irredundant by the recursive-star construction in [Forest-exact.md](../post-dual/Forest-exact.md), Section 6. This construction works for every recursive division, without optimality. Delete all comparisons between two bridges. All other comparisons have one of the allowed types, including every cross comparison. For a step $e$ of arm $i$ the graph $G_e$ is exactly the disjoint union of the hosts of the sibling groups on the root path of terminal $i$. Thus $c_e$ equals the depth of that terminal. The internal contributions attain the fixed-host maxima. This proves equality in (1). The full recursive family is supported on a tree, so the bound $D(n)$ from [Forest-exact.md](../post-dual/Forest-exact.md) applies. Deleting any number of nonmandatory tests yields the entire interval.

An explicit criterion for equality with $D(n)$ follows. One can choose the external division and the internal divisions so that all final singleton depths differ by at most one, and every external internal node has at least one terminal child. These conditions suffice because no bridge-against-bridge comparison is then deleted. They are necessary because a choice attaining (1) must already give $D(n)$ before deleting any such comparisons, and the full recursive count attains $D(n)$ exactly when the singleton depths differ by at most one. Any external node having two nonterminal children compares their bridges.

## 3. Testing a prescribed family

The external part admits a polynomial-time characterization with no optimization. For every $e\in R_i$, require that $G_e$ is a forest. For every $e\in R_i,f\in R_j$ with $i\ne j$, require that the four endpoints belong to four different components of
$$
 (G_e-f)\cup(G_f-e).                                             \tag{4}
$$
Together with irredundancy of each internal subfamily, these conditions are necessary and sufficient. Necessity follows from the forest and private-display arguments above. Internal irredundancy can itself be tested by the path decomposition of [Forest-exact.md](../post-dual/Forest-exact.md), Section 1.

To prove sufficiency, first recall the following realization for a host tree on the arm labels. If it must be cut at a step, realize each resulting component in a separate branch of the display by attaching pendant leaves at its vertices and attaching that branch to the rest of the display at its endpoint of the cut step. This preserves all internal comparisons of disjoint steps, including comparisons involving the cut step. Indeed the path of the cut step in each branch uses only the endpoint and its pendant edge. Other arms kept intact in separate branches have all their internal comparisons. Suppression and binary refinement preserve disjoint paths.

For a cross comparison $e\mid f$ place the components in (4) in four groups, one per endpoint, with any spare components assigned arbitrarily. Each of the two active arms splits into the two sides of its selected step. Every other arm stays intact since all its steps are in (4). Form four clades, putting those single-arm branches and any extra taxa in their assigned clades. Join the four clades with the two initial endpoints, one of $e$ and one of $f$, together opposite the two remaining endpoints. The chosen comparison fails. Each edge of $G_e-f$ and $G_f-e$ stays in its assigned clade. Its path cannot meet the path of the step testing it, since it has no endpoint in the corresponding active arm and thus never enters that arm's branch in the clade. All other external tests have a stationary step inside an arm branch and the tested pair outside that arm.

For $e\mid xy$ with $xy$ not a step, remove $xy$ from $G_e$. Its endpoints lie in distinct components, and all other arms remain intact. Use these components to make two clades for $x,y$, assigning spare components to either. Use the two sides of $R_i-e$ as the other two clades. Join the four as before, giving the required private display. Finally a private display inside an arm is used unchanged as a clade, with all other arms separate. This proves sufficiency.

## 4. A sharp family with cyclic support

On eight taxa take $A=a_1a_2a_3a_4$, $B=b_1b_2$, $C=c_1c_2$ as paths. Write $e_i=a_i a_{i+1}$, $f=b_1b_2$, $g=c_1c_2$. Include every cross comparison and $e_1\mid e_3$. Add $e_i\mid h_i$ for $i=1,2,3$ where $h_1=h_3=b_1c_1$ and $h_2=b_2c_2$. This gives $7+1+3=11=D(8)$ tests. Each $G_{e_i}$ is a tree on $B\cup C$ formed by joining $f,g$ with one bridge, and $G_f,G_g$ each have the other two arms as components. The separation check (4) is immediate. The support nevertheless has the cycle $b_1b_2c_2c_1b_1$.

The same example works on $2^h$ taxa for every $h\ge3$, using three balanced paths of respective sizes $2^{h-1},2^{h-2},2^{h-2}$. Compare each step in the largest arm with its own bridge between the other two arms. Use all cross comparisons and balanced internal grids. Taking at least two bridges that with the two arm paths make a cycle gives cyclic support, with the same separation check and exact optimum.
