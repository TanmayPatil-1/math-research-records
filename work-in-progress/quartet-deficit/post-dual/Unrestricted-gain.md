# A positive linear improvement for unrestricted irredundant quartets

> **Working draft · 29 December 2026.** This argument is awaiting review. See the [scope and open questions](../README.md) before using it.

**Theorem.** There exist absolute constants $\eta>0$ and $n_0$ such that for $n\ge n_0$ any compatible irredundant family of quartets on $n$ leaves has size at most
$$
 \boxed{\binom n2-(3+\eta)n}.
$$
Here compatibility means that a binary tree displays the entire family. Irredundancy means that for each quartet a private binary tree displays all other members and fails this one. The theorem places no restriction on the common tree or the graph of prescribed pairs.

Equivalently the excess $\epsilon=\binom n2-3n+7-|\mathcal Q|$ is bounded below by a positive multiple of $n$ for large $n$. Below we exclude a sequence with $\epsilon=o(n)$. Small numerical constants are inessential. All asymptotic error estimates with a fixed block size $m$ are taken along that sequence **after** $m$ has been fixed.

The proof has three steps. First a rank objective chooses a short list of trees covering many changes. Second, the number of separate new regions along this list is small. This permits simultaneous projection of a large number of leaf blocks onto a pair of tensor factors. Finally, contrasts between two external leaves constrain the rank of these projections. Compatibility of the splits within each owner tree makes it impossible to saturate the resulting bounds.

## A. Tree spaces and elementary rank bounds

Let $V$ be the binary vector space with one coordinate per unordered pair of distinct leaves. For a set $D$ write $c(D)$ for its clique vector. Write $g(x)$ for the additive matrix $g(x)_{ij}=x_i+x_j$. The additive matrices have dimension $n-1$. A quartet $ab|cd$ gives the functional
$$
 f(v)=v_{ac}+v_{ad}+v_{bc}+v_{bd}.
$$
It kills every additive matrix and the all-ones vector, and $f(c(D))$ indicates precisely that the split $D|D^c$ cuts both prescribed pairs. A binary tree fails a quartet exactly when one of its edges cuts both pairs, by restricting to the four leaves.

Write $E(T)$ for the $n-3$ nontrivial splits of a binary tree $T$. Two splits are compatible if some pair of their sides is disjoint. A pairwise compatible system is represented by a tree, uniquely if degree-two vertices are suppressed. Indeed the sides avoiding a reference leaf form a laminar family. Adding all singletons and the full set of nonreference leaves gives the rooted inclusion tree. A system with $n-3$ nontrivial splits is binary, and every smaller system extends to one by resolving vertices. Refinements at distinct vertices are independent.

Let $P(T)$ be spanned by all additive matrices, the all-ones vector and the cliques of the nontrivial split sides of $T$. It suffices to take either side since complementing a clique adds an additive matrix and the all-ones vector. Restriction to any subset $Y$ of at least three leaves carries $P(T)$ onto the space of the induced binary tree $T|_Y$. For a split set $B$ define $\Delta_B$ to collect all quartet evaluations with a prescribed pair on each side of some member of $B$.

**Projection lemma.** The dimension of $P(T)$ is $2n-3$. The rank of $\Delta_B$ on $P(T)$ equals the number of internal splits of $T$ incompatible with at least one member of $B$. The kernel on $P(T)$ is spanned by the additive matrices, the all-ones vector and the cliques of the compatible splits.

To prove this choose a reference leaf $r$ and subtract an additive matrix to make all entries incident with $r$ zero. On the remaining leaves the tree space is now spanned by the cliques of the descendant sets $S_u$ at all internal vertices, including the root adjacent to $r$. For a sum of these cliques with coefficients $c_u$, put $p_u$ equal to the sum of the coefficients at $u$ and its ancestors. A pair coordinate is $p_u$ at its least common ancestor $u$. All $p_u$ are read off this way, proving the dimension.

If $\Delta_B v=0$, then for each nonreference side $A$ of a split of $B$ the entries $v_{ij}$ with $i\in A$ agree for each fixed nonreference $j\notin A$, by using quartets involving $r$. Suppose $S_u$ is incompatible with $A$. Choose $i\in S_u\cap A$, $j\in S_u\setminus A$ in different child subtrees, and let $u'$ be the parent of $u$. If the sibling subtree contains $k\in A$, then $p_u=v_{ij}=v_{kj}=p_{u'}$. Otherwise take $k\in A\setminus S_u$ and $j'$ in the sibling subtree. Now $k$ is outside $S_{u'}$, so
$$
 p_u=v_{ij}=v_{kj}=v_{kj'}=v_{ij'}=p_{u'}.
$$
In either case $c_u=0$. Conversely all compatible clique vectors are killed by $\Delta_B$, proving the lemma.

**Independent quartet rows.** Given any chosen pairs of distinct internal vertices of one binary tree, choose one quartet for each pair $u,v$ by using leaves in the two outward branches at each end of the connecting path. The resulting rows are independent. For the test at $u,v$ take the clique of the union of one outward branch at each end. This evaluates to one on the associated quartet. Any other quartet evaluating to one has its two disjoint prescribed paths both crossing the cut. They use different boundary edges of the union, so one passes through $u$ and the other through $v$. Their connecting path is contained in $[u,v]$, and at equal length the vertex pair is the same. This proves independence by triangularity. In particular all $\binom{n-2}2$ pairs give a basis for the annihilator of $P(T)$.

**Kernels.** Let $K$ be the common kernel of our listed quartet rows. The private trees give rank one for their spaces modulo $K$, with independent images, by the crossing-split test. Hence $\dim K=\binom n2-|\mathcal Q|$. Fix a common tree $T_0$, put $E=E(T_0)$, and let $W$ be the sum of the spaces of all available trees, meaning trees with rank at most one modulo $K$. Then $P(T_0)\subseteq K$ and $W+K=V$.

The next estimate applies to **any** subspace $K$ containing one tree space and with $W+K=V$ for this definition of $W$. These two properties persist under restriction to fewer leaves, since tree spaces project to tree spaces, and quotient ranks cannot increase. For $n\ge4$ set $\epsilon=\dim K-(3n-7)$. We have
$$
 \epsilon\ge0,\qquad w=\operatorname{codim}W\le2\epsilon+2,\qquad
 \operatorname{rank}\Delta_B K\ge |B|-1\quad(B\subseteq E). \tag{A}
$$

Here are the details. Call a tree genuine if its space lies in $K$, and let $M$ be the common internal splits of all genuine trees. For each attainable line modulo $K$ choose a tree attaining it and maximizing the number of retained splits of $M$. Include also all genuine trees, and in addition single-edge nearest-neighbor interchanges at each member of $M$ in $T_0$. The latter keep all other splits and have rank one modulo $K$, since they cannot be genuine. Their inclusion ensures coverage of $M$ even if a chosen maximizing tree for the same line keeps more mandatory splits. Write $W'$ for the sum of this collection, so $W'\subseteq W$ and $K+W'=V$.

Link two members of $M$ if some chosen nonzero-line tree misses them both. Let $c$ be the number of components of this graph, zero for $M=\varnothing$, and $c_B$ the number of components contained in $B$. We first obtain
$$
 \operatorname{rank}\Delta_B(W'\cap K)\ge |B|-c_B.
$$
Track the survivors of $B$ as trees are added. If the next tree misses $d$ surviving splits, at least $d$ of its splits are incompatible with the survivors. Indeed deleting the incompatible splits and inserting the missing ones gives a compatible system with at most $n-3$ splits. Projection onto the survivors kills all earlier spaces. Thus by the projection lemma each genuine tree earns at least $d$ and each nonzero-line tree at least $d-1$ new dimensions in the indicated rank, the latter after intersecting $K$.

Use genuine trees first, leaving $B\cap M$. Within each component of $M$ order the nonempty change sets by connected growth, starting with a set containing a member outside $B$ if possible. Whenever the next change set contains a previously missing member of $M$ or one outside $B$, the gain is at least $d$ for $d>0$. Indeed if exactly $d$ incompatible splits were removed, the compatible replacement would be binary. Its tree space still has rank at most one modulo $K$ and is still missing a member of $M$, so attains the original nonzero line. It has strictly more members of $M$, a contradiction. No member of $M$ was removed because the survivors are in $M$. The extra singleton interchanges cannot occur here with $d>0$. Thus only the first tree in each component wholly contained in $B$ can cost one dimension, as asserted.

For each pair of components contained in $B$ take one edge from each and use the independent quartet construction at their far endpoints. Each resulting row is a coordinate of $\Delta_B$, vanishes on $W'$ because all chosen trees keep at least one of the two splits, and the rows remain independent on $K$ since $K+W'=V$. The corresponding vertex pairs are distinct since the two edges are the first and last on the connecting path. This recovers $\binom{c_B}2$ further dimensions on $K$, proving the projection bound in (A). Also $W'\cap K$ contains $P(T_0)$, so at $B=E$ its dimension is at least $2n-3+n-3-c$. Writing $w'=\operatorname{codim}W'$ gives
$$
 \binom c2\le w'=\dim K-\dim(W'\cap K)\le\epsilon+c-1.
$$
These inequalities imply $\epsilon\ge0$ and $w\le w'\le2\epsilon+2$, proving (A).


## B. Distance from a sum of two tree spaces

On a set of $s$ leaves let $J$ be a subspace containing two tree spaces $P_0,P_1$. Suppose a collection of further tree spaces maps onto a spanning set of the quotient by $J$, each space having rank at most one in that quotient. There is no condition on which splits witness that line. Put
$$
 L=\dim J/(P_0+P_1).
$$
Then
$$
 L\ge s/18-2. \tag{B}
$$

The result is immediate if $s\le36$. Choose a balanced split in each tree, each side having at least $s/3$ leaves. Take the largest branch at a vertex centroid, which exists by moving to a side containing more than half the leaves as long as possible. Choose two opposite cells $A,B$ of the intersections with $a=|A|,b=|B|\ge s/9$ and $t=a+b\ge4s/9$. Indeed the pairing of larger total size works unless a cell has size below $s/9$, in which case the opposite pairing has each cell at least $2s/9$. Restrict everything to $A\cup B$ and write $J'$ for the restricted kernel. Both restricted trees have the split $A|B$. In particular $\dim J'\le 3t-7+L$ by the projection lemma, since at most $t-4$ nontrivial splits of the second tree are new, and $J'$ projects into
$$
 U\otimes V_B,\qquad
 U=\mathbb F_2^A/\langle\mathbf1\rangle,\quad V_B=\mathbb F_2^B/\langle\mathbf1\rangle
$$
with rank $d\le L$, by taking the cross rectangle modulo row and column additions. Denote its image by $M$. Every split projects to the tensor of its two side indicators, nonzero precisely at incompatible splits.

In $M$ form the span of (i) all its rank-one tensors and (ii) sums of the tensors of two adjacent incompatible edges of one of the further trees when the two tensors have the same nonzero residue modulo $M$. Choose a basis from these generators, of size $d_0\le d$, and collect all their factor spaces on the two sides into $U_0,V_0$, each of dimension at most $2d_0$. Thus every generator has both its row and column spaces contained in the indicated spaces.

Consider any split of a further tree whose tensor survives the double quotient $(U/U_0)\otimes(V_B/V_0)$. Both its factors lie outside the indicated spaces. It cannot have an adjacent incompatible edge with the same nonzero residue. The two tensors are independent by the projection lemma at the split $A|B$, since the tensor projection is equivalent to all quartet rows across it. They either share a factor, which is included by their rank-one sum, or have both pairs of factors independent, in which case both factors are included by their rank-two sum. It cannot have an adjacent incompatible edge with zero residue either. If a factor is shared, it was already included. Otherwise the third branch has both factors nonzero, the sums of the two corresponding factors, so also gives an incompatible edge. This third edge cannot have nonzero residue by the preceding argument and the rank-one hypothesis. Thus both adjacent edges are in $M$, forcing the original factors into the indicated spaces by addition. The incompatible edges form a connected subtree, since they are the edges in the intersection of the two minimal subtrees spanning $A$ and $B$. Thus the surviving split is the unique incompatible edge. Every compatible split of its tree lies in $J'$ up to its clique representation, because the nonzero line from that tree projects nontrivially modulo $M$.

The four incident branches at this incompatible edge give two pure clades on $A$ and two on $B$. Summing the cliques of the two pure $A$ clades with the clique of $A$ shows that the additive vector on $A$ given by the first factor, extended by zero elsewhere, belongs to $J'$. The same holds on $B$.

If $2L\ge\min(a-1,b-1)$, (B) already follows. Otherwise the surviving factors span $U/U_0$ on the first side and $V_B/V_0$ on the second. In fact, if the first span were proper, projection to a one-dimensional missing factor would require $M$ to cover a space of dimension at least $b-1-2d_0>d-d_0$. But the chosen $d_0$ basis elements die in the double quotient. The second side is identical. Thus $J'$ contains at least $a-1-2d$ dimensions of padded additive vectors on $A$, and $b-1-2d$ on $B$.

The hereditary estimate (A) gives $\dim J'|_A\ge3a-7$. Restriction cannot increase the quotient dimension $L$. Subtracting $L$ and then the $a-1$ dimensions of the additive matrices shows that the two restricted trees on $A$ contribute at least $2a-6-L$ dimensions modulo additive matrices. Every such direction can be realized supported in $A$ in $J'$, by taking cliques inside the corresponding side of the common split. The same holds in $B$. Together with the padded additive directions and the raw cross rank $t-1+d$ this yields
$$
 3t-7+L\ge\dim J'\ge4t-15-2L-3d,
 \qquad L\ge(t-8)/6.
$$
This proves (B).

## C. A list of available trees and its common splits

Take a list of $h$ available trees in addition to $T_0$, with sum of spaces $S$ and common internal splits $B\subseteq E$. Write $U=E\setminus B$ for the union of the change sets. Set
$$
 \Phi=\dim S-(2n-3)-|U|-h.
$$
We have $-h\le\Phi\le\epsilon$. The upper bound follows from $S\subseteq\ker\Delta_B$ and (A), since
$$
 \dim S\le h+\dim K-\operatorname{rank}\Delta_B K
 \le h+3n-7+\epsilon-|B|+1.
$$
For the lower bound, if an appended tree misses $j$ of the old common splits, projection onto $B$ gives at least $j$ new dimensions, by the compatible replacement count in Section A.

Fix a subset $Y$ of at least four leaves. Let $b$ count the distinct nontrivial restricted splits from $B$. On appending an available tree $T$, write primes for the new list parameters and put $r=\dim (S'|_Y)/(S|_Y)$. We claim
$$
 \Phi'-\Phi\ge r-1-(b-b'). \tag{C}
$$
Indeed if $\ell$ internal splits of $T$ are incompatible with $B$, delete those splits, insert the $j$ missing members of $B$ and complete to a binary tree using $\ell-j$ further splits. Among the $j$ insertions at most $b-b'$ distinct nontrivial directions on $Y$ are absent from the compatible part of $P(T)$. That compatible part thus restricts to a space of dimension at least $2|Y|-3-(\ell-j)-(b-b')$, by restricting the completed binary tree. It contributes at least $r-(\ell-j)-(b-b')$ dimensions modulo $S$ in $\ker\Delta_B$. The incompatible part contributes $\ell$ further dimensions via $\Delta_B$. Subtracting $j+1$ yields (C).

Append trees with $r\ge2$ until none remains. Their total restricted rank gain is at most $2(\epsilon+h+b)$ by summing (C), where $h,b$ refer to the starting list. Adding any complement of $W|_Y$ at the end gives a space $J$ containing the initial $S|_Y$ with
$$
 \dim J/(S|_Y)\le 2(\epsilon+h+b)+w. \tag{D}
$$
The quotient by $J$ is spanned by the images of the restricted available tree spaces, each now of rank at most one. When the starting $b$ is zero, one may instead bound the restricted gain by twice the actual increase in $\Phi$ during the additions.

In particular every connected component $R$ of the changes $E\setminus E(T)$ of a single available tree has at most $108(\epsilon+1)$ edges. One may take the changes of $R$ alone. Indeed contract all changed edges of $T_0$, and refine each resulting vertex as in $T_0$ except the one for $R$, where the resolution of $T$ is used. This gives an available tree $T_1$ whose space lies in $P(T_0)+P(T)$. Keep one leaf in each of the $s=|R|+3$ incident branches of $R$. All common splits of $T_0,T_1$ restrict trivially, so $b=0$. Apply (D) to these two trees with $h=1$. By (B),
$$
 s/18-2\le 2(\epsilon+1)+w,
$$
which gives the asserted estimate.

For the rest of the proof assume $\epsilon=o(n)$. Choose a list maximizing
$$
 \Theta=\Phi-h/4=\dim S-(2n-3)-|U|-\tfrac54 h ,
$$
and among maximizers minimize the sum of the sizes of its change sets. The empty list gives zero, and $\Theta\le\epsilon-h/4$, so the maximum exists with $h\le4\epsilon=o(n)$.

We have $|U|=\Omega(n)$. To see this, take a maximal packing of edge-disjoint paths of length $90$ in the internal tree of $T_0$. There are $\Omega(n)$ paths, because deleting them leaves at most $1+90M$ components for $M$ packed paths, each of bounded size by the degree bound and maximality. For each path choose one leaf per incident branch. The sum of the codimensions of $W$ on these restrictions is at most $w=o(n)$. Indeed the annihilator on each restriction is spanned inside the space of the independent quartet rows from its path, since the restricted tree space of $T_0$ lies in the restricted $W$. All these row bases are jointly independent by Section A, as two edge-disjoint paths cannot have two common vertices.

If one of these paths is wholly inside $B$ and the restriction of $W$ there has full dimension, some available tree changes every edge of the path. Otherwise the endpoint quartet vanishes on $W$. Append that tree at cost at most one in $\Phi$. The restricted sum is now a sum of just two tree spaces, since the initial list retained all path edges. The remaining common splits restrict trivially. Append further trees with $r\ge2$ as above. If the total increase of $\Phi$ in these further steps is $g$, at most $g$ trees were added in them and the restricted rank gain is at most $2g$. By (B), $2g\ge93/18-2>3$. Thus $g\ge2$, giving an overall increase in $\Theta$ of at least $g-1-(g+1)/4>0$, a contradiction. So all but $o(n)$ of the packed paths meet $U$, proving the claim.


## D. New edges and compatible replacements

For step $i$ put $R_i=E\setminus E(T_i)$. Order this maximizing list in any way. When adding $T_i$, write $U_-$ for the union of the preceding change sets and
$$
 X_i=R_i\setminus U_-,\qquad
 \ell_i=\#\{\text{splits of }T_i\text{ incompatible with some member of }X_i\},\qquad
 \delta_i=\ell_i-|X_i|.
$$
The inequality $\ell_i\ge |X_i|$ follows by compatible completion. Every other still common split already occurs in $T_i$. Thus at this step the projection on all still common splits, zero on the old summands, has rank $\ell_i$ on $P(T_i)$. Consequently
$$
 0\le\sum_i\delta_i\le\dim S-(2n-3)-|U|\le\epsilon+h. \tag{D1}
$$

For clarity we describe a partially resolved tree $G_i$. Start with every internal split of $T_i$ compatible with $X_i$, then insert every member of $X_i$. These distinct splits are pairwise compatible and give a tree with total deficit $\delta_i$, where a vertex of degree $d\ge3$ has deficit $d-3$. This total follows by counting internal splits. Delete the edges coming from $T_i$ in $G_i$, leaving components of $X_i$ edges and possibly isolated vertices. Count only the components with at least one $X_i$ edge. Call one tight if all its vertices have degree three in $G_i$. Let $q_i$ be the number of counted components and $z_i$ the number of tight ones. We have
$$
 q_i\le z_i+\delta_i . \tag{D2}
$$

A tight component $Q$ admits a replacement inside the original $T_i$. Contract the $X_i$ edges in $G_i$. The remaining tree is precisely the partially resolved tree obtained by keeping the compatible splits of $T_i$. Any unresolved vertex of this contraction comes from a nonempty fresh component. Otherwise a split resolving that vertex in $T_i$ would still be compatible with all fresh edges and would already have been included. Both $G_i$ and $T_i$ refine it. At the vertex corresponding to $Q$, use the resolution from $G_i$, which is binary by tightness. Elsewhere keep the resolution of $T_i$. This restores precisely the $|Q|$ genuine edges of $Q$, replacing the same number of old $T_i$ splits. Here $|Q|$ counts edges. All other splits of $T_i$ remain. In particular no shared split is lost. The new tree is available because every inserted split belongs to $T_0$. Different tight components in the same step can be replaced independently.

Let $a_Q$ count the edges of $Q$ not in any other change set of the **whole** maximizing list. The replacement decreases $|U|$ by $a_Q$. Therefore it decreases $\dim S$ by at least $a_Q+1$. Otherwise it would improve $\Theta$, or preserve $\Theta$ while strictly decreasing the secondary criterion.

Now make all the tight replacements at once, over all steps. Their combined rank loss is at least the sum of the individual rank losses. Indeed represent $S$ by the list of generating cliques, giving repeated generators distinct indices, together with the fixed tree space $P(T_0)$. The inserted cliques are already in that fixed space. The deletions remove disjoint index sets. Rank loss on deleting disjoint sets is superadditive by submodularity of linear rank. The combined support loss is exactly $\sum_Q a_Q$, since each edge belongs to only one of the disjoint fresh sets $X_i$. The new rank is at least $2n-3+|U|-\sum_Q a_Q$ by the elementary projection argument for every tree list. Thus
$$
 \sum_i z_i\le \dim S-(2n-3)-|U|\le\epsilon+h,\qquad
 \sum_i q_i\le 2(\epsilon+h). \tag{D3}
$$
The use of the maximizing list here avoids any assumption that changes satisfy a strict Hall inequality.

### Counting components in the original internal tree

The components in (D2) use $G_i$. Let $x_i$ instead count the connected components of $X_i$ in the internal tree of $T_0$, with adjacency at a common vertex. We show
$$
 \sum_i x_i=O(\epsilon+1) \tag{D4}
$$
for **every ordering**.

Fix a step and work separately in each connected component $R$ of $R_i$ meeting $X_i$. Contracting the change components gives a common partially resolved tree, refined independently at its vertices by $T_0,T_i$. The same is true of $G_i$, since the splits in $E\setminus R_i$ are retained. In the local binary tree for $R$ the internal edges of $T_0$ are just $R$, and the leaves stand for its incident branches. In the corresponding local tree of $G_i$ the internal edges are the fresh splits $X=X_i\cap R$ and the other, compatible, splits from $T_i$.

Contracting all old edges $D=R\cap U_-$ in the local tree of $T_0$, or all compatible $T_i$ edges in the local tree of $G_i$, gives the same tree of splits $X$. Mark its vertices obtained by contracting nonempty components of $D$. Write $d$ for their number and $q$ for the number of fresh edge components in the local $G_i$. A marked vertex lifts in $G_i$ to a connected vertex set, possibly a singleton. At every nonmarked vertex the local refinement is trivial as its degree was three.

There are at most $q+d$ vertices of $G_i$ in these marked lifts incident to a fresh edge. Indeed the incidence graph between the $q$ fresh components and the $d$ lifts, joining two if they meet, is a forest. Two such subtrees meet in at most one vertex because their edge sets are disjoint. In a cycle one could concatenate the internal paths between meetings to produce a closed trail in the tree, impossible. Degree at each meeting is three plus its deficit. Consequently at most $3(q+d)$ plus the local deficit many fresh edge ends touch a marked vertex after contraction. Every component of fresh edges in $T_0$ touches such a vertex when $D\ne\varnothing$, by connectedness of $R$. If $D=\varnothing$ there is just one fresh component in $T_0$ and $q\ge1$. Thus, summing these local counts,
$$
 x_i\le 3q_i+3d_i+\delta_i ,
$$
where $d_i$ is the sum of the local $d$.

To bound the $d_i$, let $A_i$ be the union of those components of $R_i$ meeting $X_i$. Their number $c(A_i)$ is at most $q_i$. Take edge sets as geometric subforests, including all their endpoints, and write $c$ for component count, zero on the empty set. Their intersection $U_-\cap A_i$ has at least $d_i$ components, allowing isolated vertices. By additivity of Euler characteristic for forests,
$$
 d_i\le c(U_-)+c(A_i)-c(U_-\cup A_i).
$$
Since $U_-\cup A_i=U_-\cup R_i$, summing telescopes to $\sum_i d_i\le\sum_i q_i$. Equations (D1) and (D3) now prove (D4).



## E. Disjoint paths and the rank budget

Fix the maximizing list and the ordering in Section D. Recall that
$$
 |U|=\Omega(n),\qquad
 \sum_i(x_i+q_i+d_i+\delta_i)=O(\epsilon+1)=o(n), \tag{1}
$$
and that each connected component of a single change set has size $O(\epsilon+1)=o(n)$. Fix a sufficiently large constant integer $m\ge6$.

Pack vertex-disjoint paths of length $m+10$ entirely within the individual fresh components of the original tree. There are $\Omega_m(n)$ such paths. Indeed after deleting the vertices of a maximal packing, the remaining components have bounded size depending only on $m$, and their number is at most $\sum_i x_i+3(m+11)\#\{\text{paths}\}$, since the total incident degree of all fresh components at any vertex is at most three. Contract these paths to points, and keep the ones of degree at most six in the minimal subtree spanning the points. At least half remain by the degree sum of a tree. Write $p=\Omega_m(n)$ for the number kept. For each retained path select $m$ distinct off-path branches at **interior vertices** not leading to any other packed path and choose one leaf in each. At least $m+9-6$ such choices are available. We avoid the endpoint branches because retention of the path splits fixes the union of the two end branches there, whereas every interior branch is fixed separately. Denote these blocks of leaves by $B_1,\ldots,B_p$. They are pairwise disjoint. The incident branches of each path leading to other blocks number at most six. Label them by distinct numbers from 1 to 6, separately at each path. Write $t_i(j)$ for the number at block $i$ leading to block $j$.

Each block has as owner the **connected component** of one change set in which its path was first changed. The owner tree means the tree at that step. Each owner has $o(p)$ blocks, since its size is $o(n)$ and $m$ is fixed. For clarity we use indices $a$ for steps and $i,j,k$ for blocks in what follows.

Let $S_*$ be generated by $P(T_0)$ and just the cliques of the $\ell_a$ splits incompatible with $X_a$ in each $T_a$. Its dimension is $2n-3+\sum_a\ell_a$. Indeed at step $a$ projection onto $X_a$ kills all earlier spaces and is injective on these $\ell_a$ generators by the projection lemma. Thus $S_*\subseteq S$ and $\dim S/S_*\le\epsilon+h$.

Restrict to the union of the chosen blocks. Every remaining common split either leaves every block intact or separates a single chosen leaf from everything else. Indeed all selected path edges are missing from the common splits, and a cut inside any selected private branch separates at most its one chosen leaf. The distinct nontrivial restrictions therefore number at most $p$. By (D) and $\dim S/S_*\le\epsilon+h$, there is a space $J$ on the chosen leaves containing $S_*'$ (the restriction of $S_*$) such that
$$
 \dim J/S_*'\le 2p+o(n), \tag{2}
$$
and the quotient is spanned by further tree spaces of rank at most one modulo $J$. All split statements about original trees below are made before restriction and then projected to the chosen leaves.


## F. Restriction to the earlier blocks

Put $V_i=\mathbb F_2^{B_i}/\langle\mathbf1\rangle$. For a subset of leaves, its **profile** consists of its indicators on the blocks modulo constants separately on each block. Its profile is unchanged by complementation. For a generator at step $a$ in $S_*$ take just the profile on blocks whose owner step is strictly earlier, extending by zero on the other blocks.

**Claim.** These earlier-block profiles, over all steps and all the indicated generators, lie in a single space $Z\subseteq\bigoplus_i V_i$ of dimension $o(n)$.

Here is a proof keeping track of the attachment points. Contract in $T_0$ all the old edges $U_-$ before step $a$ to form $H$. Mark the vertices obtained by contracting nonempty old components. The tree $G_a$ of Section D refines $H$, since it contains the entire old common split set $E\setminus U_-$. A marked vertex lifts in $G_a$ to a connected vertex set, possibly a singleton. Every old block path collapsed to a marked vertex $v$. Its chosen leaves occur through distinct incident branches of $v$, each containing no other chosen leaf. In fact the marker leaf was chosen in an off-path branch containing no other block or marker. Contraction can move the attachment point farther out within that branch, preserving this property.

Let $F$ range over the $q_a$ components of fresh edges $X_a$ in $G_a$. Each generator used at step $a$ is a split resolving the vertex obtained by contracting one such $F$. Thus it divides the incident branches of $F$ into two classes. The marked lifts incident to $F$ meet it in individual vertices. If $b_a$ old components are adjacent in $T_0$ to fresh edges, there are at most $q_a+b_a$ such meetings in total. This follows from the same forest-of-incidences argument as Section D. Only marked vertices incident to fresh edges of $H$ can occur. Moreover $\sum_a b_a\le\sum_a x_a$. Indeed $X_a$ and $U_-$ have disjoint edges, so their geometric intersection consists of vertices and has cardinality $c(U_-)+x_a-c(U_-\cup X_a)$ by Euler characteristic. Every adjacent old component contributes at least one such vertex, and summing telescopes. The sum of the degrees in $G_a$ at all the meeting vertices is at most $3(q_a+b_a)+\delta_a$.

Fix $F$. For a marked vertex whose lift meets $F$ at $v'$, consider the earlier blocks collapsed to that marked vertex. The route to each chosen leaf goes through one direction at $v'$. If the direction is not an edge of $F$, all these leaves in that direction receive the same value in every chosen resolution split of $F$. If the direction is an edge of $F$, it projects to a single incident branch of the marked vertex in $H$. That branch can contain at most one such chosen leaf, by the distinct private branches just described. Thus the dimension needed on these earlier blocks is at most the degree of $v'$.

For an earlier block whose marked lift does not meet $F$, the whole of $F$ is in a single branch from its marked vertex in $H$. A resolution split of $F$ can cut that block only if this branch contains one of its chosen leaves. Then only this one leaf may have a value different from the others. There is at most one such earlier block over all the nonmeeting lifts. Indeed any two branches of this kind containing $F$ would either be nested, putting another marked path inside a private branch, or cover the tree between them, putting other chosen leaves in a private branch. If the marked vertices coincide the directions coincide and their branch contains only one chosen leaf. So this case costs at most one more dimension per $F$.

Summing these bounds gives
$$
 \dim Z\le\sum_a\big(3(q_a+b_a)+\delta_a+q_a\big)=o(n),
$$
as claimed.

Here and below a split cutting a **future** block can cut no other block if it is compatible with all the edges on that block's path. This is because either it is a path split, or it lies inside one of the path's incident branches. In the latter case it can cut the block only inside a private branch containing one chosen leaf. The same fact applies to a split of $T_0$. At a single step, no split can cut blocks of two different current owners, since a retained original edge separates the corresponding components and their chosen blocks.


## G. Contrasts between external anchors

For an external leaf $r$ and another external leaf $y$, consider on a block $B_i$ the linear map
$$
 C_i(r,y)(v)=(v_{xr}+v_{xy})_{x\in B_i}\pmod{\mathbf1}.
$$
On a clique this is its profile on $B_i$ if the split separates $r,y$, and zero otherwise. Additive matrices and the all-ones direction map to zero.

In the owner tree of block $i$, restricted to its $m$ chosen leaves, take the $m-3$ internal edges. For each such edge $e$, choose an actual split of the owner tree inducing it. Write $z_{ie}\in V_i$ for its profile and $s_{ie}(y)\in\{0,1\}$ for its side on any external leaf $y$, choosing a side arbitrarily. For any fixed $r,y$ the contrast space of the owner tree on this block lies in
$$
 \operatorname{span}\{z_{ie}:s_{ie}(r)\ne s_{ie}(y)\}
$$
up to at most four additional directions. Indeed actual splits projecting to a given internal edge form a path after pruning the unchosen leaves. Unless $r$ or $y$ attaches along this path, all these splits have the same separation value on the two anchors. At most two internal edges are exceptional. A pendant edge of the restriction can contribute only if one of the two anchors attaches along its path or at the corresponding leaf end, giving at most two further directions.

Fix three distinct blocks with $r\in B_k$, $y\in B_j$. If $t_i(k)=t_i(j)$, both anchors attach in the same incident branch at the path of $i$ in $T_0$. The contrast vanishes on $B_i$ for $P(T_0)$ and for all summands from steps before its owner, since those trees retain this path and the anchor branch contains no chosen leaf of $B_i$. For summands from after its owner, the profile on $B_i$ is covered by the claim in Section F.

More precisely, for a set $\mathcal A$ of blocks containing neither $j$ nor $k$, use the simultaneous map $C_{\mathcal A}(r,y)$ with all their contrasts. For $i\in\mathcal A$ put
$$
 H_i(r,y)=
 \begin{cases}
 V_i & t_i(k)\ne t_i(j),\\
 \operatorname{span}\{z_{ie}:s_{ie}(r)\ne s_{ie}(y)\} & t_i(k)=t_i(j).
 \end{cases}
$$
Then
$$
 C_{\mathcal A}(r,y)J\ \subseteq\ \bigoplus_{i\in\mathcal A}H_i(r,y)+D_{\mathcal A}(r,y),
 \qquad \dim D_{\mathcal A}(r,y)\le6p+o(n). \tag{3}
$$
The error terms are at most four directions per block at its owner step, the projection of $Z$ for all the contributions from later steps, and (2) for the remaining summands. In using $Z$, the separation scalar of a fixed split and fixed anchors is the same for every block. Thus there is only one projected copy of $Z$, not one per block.

## H. A two-sided rank obstruction

Fix $k$, $r\in B_k$, and any partition of the other blocks into two classes $\mathcal A,\mathcal B$ that puts each owner entirely in one class. Put $A=\bigoplus_{i\in\mathcal A}V_i$, $B=\bigoplus_{j\in\mathcal B}V_j$. Project pair space onto $A\otimes B$ by taking all the cross rectangles of the two classes modulo row and column additions on each rectangle. A clique maps to $u\otimes v$ for its profiles on the two classes.

Let $A_0,B_0$ be the projections of $Z$ to the two classes. Modulo $A_0,B_0$ on the two factors, the entire image of $S_*'$ is zero. Indeed a generator cutting a future block cuts no other block, and a split at a current step cuts current blocks in at most one class. On the other class only earlier profiles can then occur. The same conclusion holds for the initial tree. Thus the image $M$ of $J$ in $(A/A_0)\otimes(B/B_0)$ has dimension at most $2p+o(n)$. Choose a basis from the tensors of rank at most two in $M$ for their span, and enlarge $A_0,B_0$ to $A_1,B_1$ by including their factor spaces. Then $\dim A_1,\dim B_1\le4p+o(n)$.

Call a split in one of the further trees active when its tensor survives in $(A/A_1)\otimes(B/B_1)$. The active tensors together with $M$ span this final quotient. We give the detail of a useful consequence for any active tensor. In the following description the profiles of individual branches are first taken **modulo $A_0,B_0$**.

Fix an active split with tensor $u\otimes v$. Its clique is outside $J$, and all other edges in the same tree either have clique in $J$ or have precisely the tensor $u\otimes v$. Indeed a distinct tensor with this same nonzero residue modulo $M$ has rank-one or rank-two sum with the first, forcing a factor of the first into the corresponding enlarged space. This is impossible. An adjacent inactive edge must have zero tensor. Otherwise both its factors would be in the enlarged spaces, and the third edge, by addition of factors at a trivalent vertex, would be active with different factors. At any vertex with two incident active edges the third has both factors zero by addition. Thus the active component is a path. Its two ends have incident branches $P_1,Q_1$ and $P_2,Q_2$, with respective factors $(u,0),(0,v)$ at each end. The cliques of these four branches belong to $J$. Also the sum of the extreme path cliques on nested sides belongs to $J$, since the tree maps to a line modulo $J$.

If the fixed anchor $r$ lies in $P_1$, take the clique of $P_1$. For **every leaf $y$ of $Q_1$** in a $\mathcal B$ block, its contrast with $r$ gives $u$ modulo $A_0$. Moreover $v$ is the sum of the singleton indicators of just those leaves $y$, modulo $B_0$. The same argument applies at the second end if $r\in P_2$. If $r$ hangs off the interior of the path, take the sum of the two extreme cliques. For every $y$ of $Q_1$ the separation value is one at one extreme and zero at the other, so its contrast again gives $u$. If $r$ belongs to a $Q$ branch instead, exchange the two classes. These arguments do not require any branch profile to vanish before quotienting by $A_0,B_0$.

It follows that in the final quotient every active tensor lies in the image of the sum of the following spaces, writing $\bar e_y$ for the indicator of leaf $y$ modulo constants on its block:
$$
 \sum_{j\in\mathcal B,\,y\in B_j} C_{\mathcal A}(r,y)J\otimes\bar e_y,
 \qquad
 \sum_{i\in\mathcal A,\,x\in B_i}\bar e_x\otimes C_{\mathcal B}(r,x)J.
$$
For distinct $i,j,k$ and $r\in B_k$ put
$$
 \begin{split}
 L_{ij}(r)&=\sum_{y\in B_j}H_i(r,y)\otimes\bar e_y
      +\sum_{x\in B_i}\bar e_x\otimes H_j(r,x),\\
 \lambda_{ij}(r)&=(m-1)^2-\dim L_{ij}(r).
 \end{split} \tag{4}
$$
These are symmetric in the two blocks up to interchanging tensor factors. By (3), the codimension in $A\otimes B$ of the sum of these $L_{ij}(r)$ over the cross pairs is at most
$$
 20mp^2+o(n^2). \tag{5}
$$
Indeed quotienting by $A_1,B_1$ on the two sides loses at most $(4p+o(n))mp$ dimensions, the residual $M$ costs at most $2p+o(n)$, and the errors of (3) cost at most $(6p+o(n))mp$ since there are at most $mp$ leaf anchors in total. The rectangles are in direct sum, so (5) bounds $\sum_{i\in\mathcal A,j\in\mathcal B}\lambda_{ij}(r)$.

Assign each owner an independent fair color to generate the two classes. Every pair of different owners occurs across the classes with probability one half. Pairs of the same owner number $o(p^2)$ because each has $o(p)$ blocks. Averaging also over $r\in B_k$ and summing over $k$ gives
$$
 \sum_k\sum_{\{i,j\}\subseteq[p]\setminus\{k\}}
 \mathbb E_{r\in B_k}\lambda_{ij}(r)
 \ \le\ 40mp^3+o(m^2p^3). \tag{6}
$$
Here and below the expectation is uniform, and $p=\Omega_m(n)$ justifies replacing the error terms for fixed $m$.


## I. Averaging the permitted directions

We prove that the left side of (6) is at least $\gamma m^2p^3-o(m^2p^3)$ for an absolute $\gamma>0$ and all sufficiently large fixed $m$. We may give weights at most one to the summands.

For a triple of distinct blocks, say a block $i$ sees the other two $j,k$ together if $t_i(j)=t_i(k)$. At most one of the three can fail to do so. This follows by contracting the disjoint paths to points in a tree. At most one point lies between the other two. For the summand with center $k$ and endpoints $i,j$, use weight zero unless both endpoints see the other blocks together. In that case use weight one if $k$ sees them apart, and one half if all three see the others together. Thus for fixed endpoint $i$ and unordered pair $j,k$ seen together by it, the total weight of the choices having $i$ as an endpoint is exactly one. Write $\Lambda$ for the weighted sum on the left of (6).

For a fixed $i$, partition the other blocks into cells $C$ by the value of $t_i$. Write $b_C$ for the number of blocks in a cell, with $i$ understood as part of the cell's index. For an internal edge $e$ of the restricted owner tree on $B_i$ let $p_{Ce}$ be the fraction of the $m b_C$ leaves of that cell with $s_{ie}(y)=1$. Define
$$
 I=\sum_C b_C^2\sum_e(p_{Ce}-1/2)^2.
$$
The sum ranges over all nonempty cells at all endpoints.

The total weight of the triples is $\frac12\sum_C\binom{b_C}2$, by counting the two endpoints. For a positively weighted triple, (4) bounds the dimension of $L_{ij}(r)$ above by the sum, over the two endpoints, of the counts
$$
 \sum_e\#\{y\in B_j:s_{ie}(r)\ne s_{ie}(y)\}
$$
at endpoint $i$, with the analogous expression at $j$. The expectation at $i$ is symmetric in the two blocks $j,k$, so it is counted once for their unordered pair in that cell. Summing over unordered pairs in $C$, the contribution for edge $e$ is at most $m b_C^2p_{Ce}(1-p_{Ce})$, by counting all pairs of differently marked leaves and dividing by $m$. Consequently
$$
 \begin{split}
 \Lambda
 &\ge \frac{(m-1)^2}{4}\sum_C (b_C^2-b_C)
       -\frac{m(m-3)}4\sum_C b_C^2 +m I\\
 &\ge m I - m^2 p^2.
 \end{split} \tag{7}
$$

If $I$ is small, the tags in each cell can be replaced inexpensively by a single tag. Indeed in each cell $C$ choose a reference edge with smallest $|p_{Ce}-1/2|$ and denote its tag by $\sigma_C$. Since any two actual owner-tree splits are compatible, after possibly complementing a tag its one-set and the reference one-set are nested on the cell. Hence the fraction of disagreements with the reference tag after this choice is at most $2|p_{Ce}-1/2|$. Complementing a tag never changes its separation value.

Use the reference tags to define replacement subspaces at an endpoint $i$. For an aligned triple with $j,k$ in its cell $C$, allow the whole $V_i$ at $y\in B_j$ if $\sigma_C(y)\ne\sigma_C(r)$, and zero otherwise. The change from the original permission can lose at most one old direction per edge and leaf for which the binary separation value changes. Such a change requires at least one of $r,y$ to be among the disagreements with the reference. Summed with the preceding weights, the total possible loss is bounded by
$$
 2m\sum_C b_C^2\sum_e |p_{Ce}-1/2|
 \ \le\ 2m\sqrt{I\,m p^3}. \tag{8}
$$
For the first inequality within this estimate, each disagreeing leaf pairs with at most $mb_C$ leaves, and the expectation divides by $m$. For the second use Cauchy–Schwarz and $\sum_C b_C^2\le p^3$.

Write $a_{ij}(r)$ for the number of leaves $y\in B_j$ whose reference tag at $i$ agrees with that of $r$. In the reference permission space, quotienting by the permitted singleton directions in each factor leaves codimension at least
$$
 (a_{ij}(r)-1)_+(a_{ji}(r)-1)_+
 \ \ge\ a_{ij}(r)a_{ji}(r)-2m.
$$
Indeed in each block the indicators of the disagreeing leaves span at most their number of dimensions in the $(m-1)$-dimensional factor.

There is an absolute $\rho>0$ such that for all sufficiently large $p$,
$$
 \sum_{\text{weighted triples}}\mathbb E_{r\in B_k}
       [a_{ij}(r)a_{ji}(r)]\ge \rho\,m^2p^3. \tag{9}
$$
To see this, choose a uniform representative $y_i$ independently in every block. Color each unordered pair $i<j$ by the ordered data
$$
 (t_i(j),\,\sigma_{C_i(j)}(y_j),\,t_j(i),\,\sigma_{C_j(i)}(y_i)),
$$
where $C_i(j)$ is the cell at $i$ containing $j$. There are at most $144$ colors. Every such coloring has at least a fixed positive fraction of monochromatic triangles. For completeness, a sufficiently large fixed complete graph has one by repeatedly taking a vertex and retaining its largest monochromatic neighborhood among the remaining vertices. With $144$ colors one can take $145$ successive vertices with a nonempty remainder by starting large enough. Two of the vertices use the same color and form a monochromatic triangle with a vertex of the remainder. Double-count all subsets of that fixed size to obtain the positive fraction. For any monochromatic triangle $i<k<j$, both endpoints see the others together, and both reference tags agree at the indicated representatives. Its weight is at least one half. Conditioning on $r=y_k$ and then averaging gives (9).

Combining (8) and (9), and using that the total weight is at most $p^3$, gives
$$
 \Lambda\ge \rho m^2p^3-2mp^3-2m\sqrt{I\,m p^3}. \tag{10}
$$
If $I\ge(\rho^2/64)mp^3$, use (7). Otherwise the last term of (10) is at most $(\rho/4)m^2p^3$. In either case, for a sufficiently large absolute choice of $m$ and then for $p$ sufficiently large, $\Lambda$ exceeds $40mp^3+o(m^2p^3)$, contradicting (6). This proves the theorem.


## J. Scope

The proof actually shows $\dim K\ge(3+\eta)n$ for sufficiently large $n$ for every binary pair subspace $K$ containing a tree space such that the images of all tree spaces of quotient rank at most one span the quotient. The only use of the original quartet family was to establish these hypotheses and identify its size with the quotient dimension.

For a minimally incompatible family delete one member. The remainder is compatible and irredundant, by the private displays of the original family. This costs just one in the upper bound. The same statements hold for characters whose states must have disjoint minimal subtrees. A violated character on a binary tree admits a violated quartet, by taking two paths through a common vertex of two state subtrees. A singleton state cannot meet another state's span. Conversely, display of the character implies display of every such quartet. Choosing one violated quartet per private display gives a compatible irredundant family of the same size, with distinctness forced by the private displays. For minimally incompatible character families, first delete one member as above.

The positive constant here is not optimized. The argument uses a fixed block size chosen after a finite Ramsey bound, and a path packing constant depending on that size. It does not give the conjectured deficit of order $n\log n$.
