# A second-order bound when all prescribed pairs are consecutive

> **Working draft · 29 December 2026.** This argument is awaiting review. See the [scope and open questions](../README.md) before using it.

The [exact argument](Consecutive-exact.md) strengthens this asymptotic bound to the balanced formula. The proof below also applies to ordinary directed two-hop spanners, without requiring factorizations of their own edges.

Let $x_1,\dots,x_n$ be ordered leaves and write $P_i=x_i x_{i+1}$ for $1\le i\le r=n-1$. Let $A(n)$ be the largest size of an irredundant family of quartets $P_i\mid P_j$ with $j\ge i+2$. Irredundant means each deletion permits a binary display violating the deleted quartet. Every such family is compatible on the ordered caterpillar.

**Theorem.** We have
$$
 A(n)=\binom n2-n\log_2 n+O(n).
$$
Thus in this class the logarithmic loss of the balanced recursive grid has the optimal leading coefficient. This class is narrower than the full problem of [minimal definitive families](Quartet-grids.md), in which the pairs need not be consecutive.

## 1. From private displays to two-step paths

Put a forward edge $i\to j$ on $1,\dots,r$ whenever $i<j$ and either $j=i+1$ or the quartet $P_i\mid P_j$ is absent. Call this directed graph $H$. Each pair $i<j$ has a directed path of at most two edges in $H$.

Only a listed quartet needs checking. In its private tree write $C_t$ for the path from $x_t$ to $x_{t+1}$. The paths $C_i,C_j$ meet since their quartet fails. The union of $C_{i+1},\dots,C_{j-1}$ is connected, meets $C_i$ at $x_{i+1}$ and meets $C_j$ at $x_j$. Three pairwise intersecting subtrees of a tree have a common vertex, as witnessed by the median of three pairwise meeting points. Thus some $C_k$ for $i<k<j$ meets both $C_i$ and $C_j$. Neither of the pairs $i,k$ and $k,j$ can be a required quartet since all the others are displayed. This gives the two edges of $H$.

## 2. An edge count with logarithmic leading coefficient one

**Lemma.** A forward graph on $r$ ordered vertices joining every ordered pair $i<j$ by a directed path of at most two edges has at least
$$
 r\log_2 r-O(r)
$$
edges.

Use natural logarithms in the proof. For each $i<j$ take one such path, choosing the direct edge when available. For $d=j-i$ give it weight
$$
 w(d)=\frac{(1-(T/d)^{1/3})_+}{d}
$$
where $T$ is a sufficiently large absolute integer fixed below. The sum of the weights of all pairs is $r\ln r-O(r)$, by comparison with $\sum_{d=1}^{r-1}(r-d)/d$ and convergence of $\sum_{d\ge1}d^{-4/3}$.

A direct path of length $d$ will cost $w(d)$ against its own edge. For a two-edge path charge the longer edge, breaking ties arbitrarily. Its length $L$ satisfies $d/2\le L<d$. For this edge classify each endpoint as high if it has at least $L^{1/3}$ incident edges of length at most $2L$, and low otherwise. The classification is fixed for each edge, independently of the paths charging it.

We treat three cases for a two-edge path.

1. **The middle vertex is low.** These paths together cost $O(r)$. To see this, group their charged lengths by $2^h\le L<2^{h+1}$. For a given middle vertex with any such path, choose the largest charged length $L_*$ in this group at which it is low. Both incident edges of every path counted here have length at most $2L_*$, so the number of such paths at this middle vertex is at most $(L_*^{1/3})^2\le 2^{2(h+1)/3}$. Each has weight at most $2^{-h}$. Summing the resulting geometric series over $h\ge0$ gives a constant per vertex.

2. **The outer endpoint of the charged edge is high and the middle vertex is high.** Redistribute the weight equally to all edges incident to the outer endpoint of length at most $2L$. A receiving edge of length $t$ has at most two endpoints, and for each endpoint there are at most two possible other end vertices of a demand at distance $d$. Each such demand gives this edge at most $1/(dL^{1/3})\le 2^{1/3}d^{-4/3}$. Also $d>T$ whenever a weight is positive, and $d\ge t/2$. Thus for an absolute constant $C$ the weight received by each edge from this case is bounded by
$$
 4\cdot 2^{1/3}\sum_{\substack{d>T\\d\ge t/2}}d^{-4/3}
 \le C\max(T,t)^{-1/3}.                                      \tag{1}
$$
This bound counts only the two possible positions of the *other demand endpoint* for each fixed outer endpoint and distance. There is just one selected path for each demand.

3. **The middle vertex is high and the outer endpoint low.** Keep the charge on the longer edge. For an edge of length $t$, the middle endpoint is determined once and for all, as only one endpoint is high. The other edge continues in the prescribed direction and has length $1,\ldots,t$. Hence the total retained charge on this edge is at most
$$
 (1-(T/(2t))^{1/3})_+\sum_{s=1}^t\frac{1}{t+s}
 \le (\ln 2)\,(1-(T/(2t))^{1/3})_+.                           \tag{2}
$$

The direct-path charge is at most $\max(T,t)^{-1/3}$ on an edge of length $t$. The unused part of $\ln 2$ in (2) is at least
$$
 (\ln 2)\,(T/2)^{1/3}\max(T,t)^{-1/3}.
$$
Once $T$ is fixed large enough that $(\ln 2)(T/2)^{1/3}\ge C+1$, this pays for both (1) and the direct-path charge. Summing all costs gives
$$
 r\ln r-O(r)\le |E(H)|\ln 2+O(r),
$$
which proves the lemma.

## 3. The matching family

Since exactly $\binom r2-|E(H)|$ quartets are listed, the lemma gives the upper bound.

For the lower bound use all grids at balanced consecutive binary divisions of the leaf order, with no replacement at any division. Each cell is a quartet on two consecutive pairs in the original order. Every cell is indispensable. Divide the two child lists at its selected pairs, and put their two initial chunks on one side and their two final chunks on the other. Make each chunk a full branch obtained by cutting that child's ordered caterpillar, preserving all descendant grids. Put the leaves preceding the active interval into one more branch on the initial side with all prefixes clades, and those following it in a branch on the final side with all suffixes clades. Every ancestor grid then has its pair in the opposite child separated by one of these prefix or suffix edges. Disjoint grids lie in these extra branches. The other cells of the selected grid have at least one pair within a single chunk and so are displayed. The omitted cell fails.

The number of quartets is $D(n)=\binom n2-n\lceil\log_2 n\rceil+2^{\lceil\log_2 n\rceil}-1$ by the same recurrence as in [Section 4 of the grid note](Quartet-grids.md). This proves the lower bound.

## 4. Definitiveness within the consecutive-pair class

A definitive family on these pairs must contain every quartet $P_i\mid P_{i+2}$, $1\le i\le n-3$. Indeed the caterpillar displays the family, and its internal edge separating the first $i+1$ leaves from the rest can be distinguished in this class only by that quartet. Interchanging branches across an undistinguished edge would give another display.

Conversely these $n-3$ quartets already determine the whole caterpillar. Induct by removing the first leaf. In the prescribed tree on $x_2,\ldots,x_n$, the path $x_3$ to $x_4$ contains the neighbor of $x_2$, so the new requirement $x_1x_2\mid x_3x_4$ forces attachment of $x_1$ on the edge of $x_2$. The three-leaf starting tree is unique. Hence in this more restricted class every inclusion-minimal definitive family has exactly $n-3$ members.
