# Exact maximum for quartets on consecutive pairs

> **Working draft · 29 December 2026.** This argument is awaiting review. See the [scope and open questions](../README.md) before using it.

Let $x_1,\ldots,x_n$ be ordered leaves and put $P_i=x_i x_{i+1}$ for $1\le i\le r=n-1$. Consider only quartets $P_i\mid P_j$ with $i+2\le j$. Every family of them is compatible on the ordered caterpillar. Irredundancy means that for every member there is a binary tree displaying all the other members and failing the chosen one.

**Theorem.** For $n\ge2$, the largest size of such an irredundant family is exactly
$$
 D(n)=\binom n2-nh+2^h-1,\qquad h=\lceil\log_2 n\rceil .
$$
The balanced recursive grids without swaps attain the maximum. This result is about irredundancy. Within this same consecutive-pair class, minimal *definitive* sets all have size $n-3$ for $n\ge4$, as proved in [the earlier note](Consecutive-upper.md).

The proof uses a recursive version of a two-hop transitive-closure spanner of a directed path. We keep track of which edges themselves admit a decomposition. This extra information follows from the private display trees.

## 1. Recursive decompositions of missing edges

Given a family $\mathcal Q$, put a forward edge $ij$ for $1\le i<j\le r$ in $H$ if $j=i+1$ or $P_i\mid P_j$ is absent. Thus
$$
 |\mathcal Q|=\binom r2-|E(H)|.
$$
All unit edges are called good. An edge $ij$ of length at least two is good if there is an $i<k<j$ with both $ik,kj$ good. This is a recursion on length. An interval $[i,j]$ of length at least two is decomposable when such a $k$ exists, regardless of whether $ij$ is an edge.

**Private display lemma.** Every nonedge $ij$ is decomposable.

Indeed take a tree displaying the other listed quartets and failing $P_i\mid P_j$. Write $C_t$ for its path from $x_t$ to $x_{t+1}$. The two paths $C_i,C_j$ meet. We show recursively that for every $i\le a<b\le j$ with $C_a,C_b$ meeting, either $b=a+1$ or $[a,b]$ is decomposable.

If $b\ge a+2$, the connected union $C_{a+1}\cup\cdots\cup C_{b-1}$ meets $C_a$ and $C_b$ at its two ends. These three pairwise intersecting subtrees have a common point, by taking the median of three pairwise meeting points. Thus some $C_k$ with $a<k<b$ meets both $C_a,C_b$. The two shorter pairs $ak,kb$ are edges of $H$. Otherwise the tree would fail another required quartet. By induction each is good, giving the required decomposition. Apply this to $a=i,b=j$.

Equivalently, the polygon with successive vertices $i,i+1,\ldots,j$ admits a triangulation using only diagonals from $H$. Cutting at a triangle incident to the side $ij$ gives exactly the recursion above.

## 2. Eliminating the edges without a decomposition

Call a forward graph *saturated* here if it contains all unit edges and every interval of length at least two, including those whose endpoints are joined by an edge, has a strict interior two-edge path.

**Normalization lemma.** There is a saturated graph on the same ordered vertices with at most $|E(H)|$ edges.

Start with the graph of good edges of $H$. Every nonedge of $H$ and every good nonunit edge already has its strict two-edge path in this graph. Process the remaining intervals in order of increasing length, adding edges and never removing them. There are at most as many remaining intervals as there were discarded edges.

If $[i,j]$ already has a two-edge path, leave it alone. Otherwise its length is at least three. There is a two-edge path $ik,k(j-1)$ for $[i,j-1]$ by induction. Add the single edge $kj$. This gives the needed path $ik,kj$, and the added edge itself has the path $k(j-1),(j-1)j$. The procedure gives saturation, using at most one addition per discarded edge.

## 3. The exact saturated minimum

**Pivot lemma.** A saturated graph on $r\ge2$ vertices has a vertex $p$ such that at least $r-1$ of its edges $ij$ satisfy $i\le p\le j$. In case of equality these edges are exactly the star at $p$.

For $1\le i<r$ let $R_i$ be the largest endpoint of an edge starting at $i$. Set $p=\min_{i<r}R_i$, and fix $i_0$ with $R_{i_0}=p$. Each $i<p$ has an edge to some $j\ge p$. Each $j>p$ is reached from $i_0$ by a two-edge path whose intermediate vertex is at most $p$. Consequently the graph of edges spanning $p$, with directions ignored, has no isolated vertex.

That graph is connected. An edge $ij$ with $i<p<j$ has an interior factorization $ik,kj$. At least one of these shorter edges spans $p$ and shares an endpoint with $ij$. Repeating gives a connection from $ij$ to $p$. Thus at least $r-1$ edges span $p$. If any edge spans $p$ strictly, choose a shortest such edge. Its factorization must use $k=p$, since otherwise one of the factors would be a shorter edge strictly spanning $p$. This gives a triangle. With exactly $r-1$ edges a connected graph has no cycle, proving the equality assertion.

Let $b(r)$ be the minimum size of a saturated graph, with $b(0)=b(1)=0$. The two sides of $p$, excluding $p$ itself, are saturated by restriction to consecutive vertices. Conversely one can join any two saturated sides by the full star at $p$. For a demand ending at $p$ from $i\le p-2$, use $i,i+1,p$, and symmetrically for a demand starting at $p$. Demands strictly spanning $p$ use $p$ itself. Hence
$$
 b(r)=r-1+\min_{u+v=r-1}\bigl(b(u)+b(v)\bigr).
$$
In particular every saturated minimizer consists recursively of full stars.

For its evaluation put $B(n)=b(n-1)+2(n-1)$ for $n\ge1$. Then $B(1)=0$ and
$$
 B(n)=n+\min_{a+b=n,\ a,b\ge1}\bigl(B(a)+B(b)\bigr).
$$
This is the smallest sum of leaf depths of a full binary tree on $n$ leaves. If a deepest sibling pair is at least two levels deeper than a shallowest leaf, exchange that shallowest leaf with the parent of the deepest pair, strictly decreasing the sum. Thus optimal depths differ by at most one. Balanced recursive division realizes such depths, with $2^h-n$ leaves at depth $h-1$ and the others at $h$. It follows that
$$
 B(n)=n(h+1)-2^h,\qquad b(n-1)=n(h-1)-2^h+2 .
$$
Equivalently $b(r)=\sum_{i=1}^r\lfloor\log_2 i\rfloor$.

By Sections 1 and 2,
$$
 |\mathcal Q|\le\binom{n-1}{2}-b(n-1)=D(n).
$$

## 4. Attainment

Divide each leaf interval into balanced consecutive halves down to singletons. At each division into $A,B$ include all quartets on a consecutive pair of $A$ against a consecutive pair of $B$. Their complement graph has the full star at the index separating $A$ and $B$ and recurses independently on both lists of internal indices. Hence these quartets number exactly $D(n)$.

For deletion at some division, split those two child lists at the specified pairs. Make each of the resulting four chunks a full branch obtained by cutting its child's ordered caterpillar. Group the two initial chunks against the two final chunks. The omitted cell fails and every other cell of that grid has a pair within one chunk, so is displayed. Both child restrictions are unchanged, preserving their descendant grids. Place the leaves preceding this interval in a separate ordered branch on the initial side with all prefixes clades, and those following it in a separate ordered branch on the final side with all suffixes clades. A grid in a disjoint interval lies inside one of these branches. Every ancestor grid has its pair from the opposite child separated by an appropriate prefix or suffix edge. This proves irredundancy.
