# A simultaneous estimate on many disjoint paths

> **Working draft · 29 December 2026.** This argument is awaiting review. See the [scope and open questions](../README.md) before using it.

This strengthens [Subtree-increment.md](Subtree-increment.md). The gain over the earlier unrestricted linear projection bound has asymptotic order at least $n^{1-o(1)}$.

**Theorem.** There exists an absolute constant $C$ such that any compatible irredundant quartet family on $n\ge4$ leaves satisfies
$$
 \epsilon+1\ge n\exp\big(-C\sqrt{\log n}\big),\qquad
 \epsilon=\binom n2-3n+7-|\mathcal Q|.
$$
No prescribed-pair graph or common tree shape is assumed.

## 1. The list of trees

All notation is that of [Subtree-increment.md](Subtree-increment.md), abbreviated SI. Use the binary pair space, additive matrices, and split cliques. The selected trees after localization, together with the genuine tree $T_0$, span $W$ of codimension $w\le2\epsilon+2$. For any list of $h$ localized trees, always including $T_0$ in addition, let $S$ be its sum of tree spaces, $B$ its common splits, and
$$
 \Phi=\dim S-(2n-3)-|E(T_0)\setminus B|-h\le\epsilon.
$$
Also $\Phi\ge-h$, since the split projections at each successive common set show that adding one tree costs at most one in potential.

We first extend the SI restriction inequality. Fix an arbitrary set $Y$ of at least four leaves. Let $b$ count **distinct nontrivial** restricted splits in $B|_Y$. Append any localized tree and use primes for the new parameters. We have
$$
 \Phi'-\Phi \ \ge\ \dim (S'|_Y)/(S|_Y)-1-(b-b'). \tag{1}
$$
Indeed in the proof of SI (3) we insert the missing members of $B$ in place of the incompatible splits. Among these insertions at most $b-b'$ new directions can appear on $Y$ that were absent from the compatible part of the appended tree. The others restrict trivially or duplicate splits that survive. This is the only change in the proof.

Start from any list. Append localized trees with restricted rank gain at least two until no further such tree exists. The total of the rank gains is at most $2(\epsilon+h+b)$ by summing (1). Adjoin also any complement to $W|_Y$. This proves the following.

**Completion lemma.** There is a space $J\supseteq S|_Y$ such that
$$
 \dim J/(S|_Y)\le 2(\epsilon+h+b)+w . \tag{2}
$$
The quotient by $J$ is spanned by the images of available tree spaces on $Y$, each of rank at most one in this quotient. The individual images need not be distinct.

By SI Sections 3 and 4 there is a list of $h\le3\epsilon$ localized trees whose connected change sets $R_i$ in the internal tree of $T_0$ have size at most $108(\epsilon+1)$ each and whose union covers at least $c_0 n-O(\epsilon+1)$ edges for an absolute $c_0>0$. To see the last assertion, take the maximal edge-disjoint path packing in that proof. It has cardinality at least $c_0 n-1$ and all but at most $w$ of the paths meet the union. In what follows any sublist of this list may be used in (2).

## 2. An estimate for many groups with one exceptional tree each

Here is the linear algebra statement used below. Suppose the leaf set $Y$ consists of a reference leaf $c$ and disjoint blocks $X_i$ of a common size $m\ge60$. Let $S_0$ be a sum of tree spaces on $Y$, including a fixed tree $T_0$, and let $J\supseteq S_0$ have the rank-one quotient spanning property in the completion lemma. Set
$$
 D=\dim J/S_0 .
$$
Assume the following properties.

1. For each block there is an exceptional tree among the summands. All other summands agree with $T_0$ on the joint anchored projections to $X_i$ at $c$ and at each other external leaf $b$, meaning that their spaces have the same image as $P(T_0)$ under the pair of maps defined below.
2. The blocks can be divided into two classes $\mathcal A,\mathcal B$ so that no split in any summand cuts both a block in $\mathcal A$ and a block in $\mathcal B$. Cutting a block means meeting it on both sides.

For an external leaf $r$, the anchored projection of a matrix $v$ on a block $X_i$ has coordinates
$$
 v_{xx'}+v_{xr}+v_{x'r}\qquad (x\ne x'\in X_i),
$$
taken modulo the all-ones vector on the pairs of that block. The additive matrices $g_i(u)_{xx'}=u_x+u_{x'}$ give an injective map from the space $U_i=\mathbb F_2^{X_i}/\langle\mathbf1\rangle$ into this quotient. Let $d_i$ be the dimension of the subspace of $U_i$ whose additive matrices occur in the $c$-anchored projection of $S_0$.

Assume in addition that either all $d_i\le(2/3)(m-1)$ or all $d_i>(2/3)(m-1)$. Write
$$
 U=\bigoplus_{i\in\mathcal A}U_i,\qquad V=\bigoplus_{j\in\mathcal B} U_j,\qquad
 a=\dim U,\quad b=\dim V .
$$
We will prove
$$
 D\ge \min(a,b)/100. \tag{3}
$$
All subsequent arguments in this section use only these abstract assumptions.

### 2.1. Bounds from a second anchor

For a single block and any external anchor $r$, the image of one tree has dimension $m-2$ in the stated projection. This follows by restricting to the block and $r$, anchoring at $r$ and quotienting by the all-ones direction. For the pair of projections at $c,r$, the image has dimension at most $m-1$, by the same argument on the block and both anchors. Hence a single tree has at most one dimension in the second projection when the first is required to be zero.

Write $E_0,E_1$ for the two individual $c$-anchored images on block $i$, from $T_0$ and the exceptional tree. Modulo additive matrices either image has dimension $m-3$, the internal-split count after restriction to the block. Thus
$$
 \dim(E_0+E_1)\ge m-3+d_i,\qquad
 \dim(E_0\cap E_1)\le m-1-d_i .
$$
When a sum of the two projections at $c$ cancels, the common value lies in the intersection, with at most one further dimension at $r$ from each tree. Consequently the space of possible second projections of $S_0$, conditional on a zero $c$-projection, has dimension at most $m+1-d_i$.

For $J$ these estimates give two simultaneous bounds. On the $\mathcal A$ blocks, let $L_{\mathcal A}$ denote the space of vectors $u\in U$ whose additive matrices occur simultaneously at anchor $c$ from a vector of $J$. For any $r$ in a $\mathcal B$ block let $L_{\mathcal A}(r)$ denote the corresponding simultaneous space at anchor $r$, with all the $c$-projections on $\mathcal A$ zero. Then
$$
 \dim L_{\mathcal A}\le D+\sum_{i\in\mathcal A}d_i,\qquad
 \dim L_{\mathcal A}(r)\le D+\sum_{i\in\mathcal A}(m+1-d_i). \tag{4}
$$
The analogous bounds hold with the two classes exchanged. In each instance extension by a space of dimension $D$ increases the rank after homogeneous linear restrictions by at most $D$.

### 2.2. A tensor projection and a path in a further tree

Project the pair space to $U\otimes V$ by taking each cross rectangle $X_i\times X_j$, for $i\in\mathcal A$, $j\in\mathcal B$, modulo row and column additions. This map is onto. Condition 2 implies the image of $S_0$ is zero, so the image $M$ of $J$ has dimension at most $D$. A split with side $S$ projects to $u\otimes v$ for the indicator restrictions on the two classes, taken modulo constants separately on each block.

Choose a basis from all tensors in $M$ of ranks one or two for the span of those tensors. Let $U_0\subseteq U,V_0\subseteq V$ contain all their factor spaces, of dimensions at most $2D$ each. The row and column spaces of every tensor of rank at most two in $M$ are thus included. A split of a further tree is called active here when its tensor survives in $(U/U_0)\otimes(V/V_0)$.

Fix any active split of a further tree, with tensor $u\otimes v$. Its clique is outside $J$, and the image line of its tree modulo $J$ projects nontrivially modulo $M$. Every other split of this tree either lies in $J$ in clique representation or has tensor exactly $u\otimes v$. Indeed the latter alternative only requires excluding a distinct tensor with the same nonzero residue modulo $M$. Two distinct nonzero tensors sharing a factor have a rank-one sum containing that factor, and otherwise their rank-two sum contains both pairs of factors. In either case the original tensor could not survive.

The component of active edges containing the chosen split is a path. At a vertex of an active edge, the three pairs of factors sum to zero on each side. An adjacent nonactive edge cannot have a nonzero tensor. If it did, both its factors would be in $U_0,V_0$, and the third edge would be active with different factors. Thus adjacent edges are either active with the same factors or have at least one zero factor. Two incident active edges have an intervening branch with both factors zero. At either endpoint of the component there are two branches, one with factors $(u,0)$ and the other with $(0,v)$, since their sum is $(u,v)$ and both tensors vanish. This applies also to pendant branches, whose clique on the singleton side is zero.

Let $P_1,P_2$ denote the two end branches with factors $(u,0)$ and $Q_1,Q_2$ the other two end branches, with factors $(0,v)$. Let $N$ be the set of leaves hanging off the interior of the path. The four branch cliques belong to $J$. The two extreme path cliques on nested sides have sum in $J$ as well. For each $i$ with $u_i\ne0$, the sets $P_1,P_2$ divide $X_i$ into two nonempty complementary parts, since they are disjoint and their indicators agree modulo constants. Every $X_i$ with $u_i=0$ is wholly contained in one end branch or wholly in $N$. The statements for the $Q$ branches are the same.


### 2.3. One of two anchored conditions

Write $H_P=c(P_1)+c(P_2)$, where $c(S)$ now denotes a clique vector. For any anchor outside $P_1\cup P_2$, its anchored projection on the $\mathcal A$ blocks is precisely the array of additive matrices $g_i(u_i)$ modulo constants. This follows by adding the two complementary cliques when $u_i\ne0$. For an anchor in $P_1\cup P_2$ this same projection is zero, because the additional row and column terms cancel the additive matrix. Both statements include the constant blocks. Define $H_Q$ similarly.

It follows that $u\in L_{\mathcal A}$ or $v\in L_{\mathcal B}$, since $c$ cannot belong to both unions of end branches. We also have the following alternative:
$$
 \begin{split}
 &u\in L_{\mathcal A}(r_j)\text{ for all }j\in\mathcal B\text{ with }v_j\ne0,\\
 &\hspace{20mm}\text{or}\\
 &v\in L_{\mathcal B}(r_i)\text{ for all }i\in\mathcal A\text{ with }u_i\ne0,
 \end{split} \tag{5}
$$
where $r_i$ is an arbitrary fixed representative of block $i$. If $c$ is in a $P$ branch the first holds, witnessed by $H_P$, and a $Q$ branch gives the second. If $c\in N$, add to $H_P$ the sum of the two extreme cliques on nested sides. These sides differ precisely on $N$. Their sum makes no contribution on the nonconstant $\mathcal A$ blocks at an anchor $r_j$ as above, since both that anchor and these blocks lie outside $N$. At $c$ the sum contributes the additive matrix $g_i(u_i)$ via the row and column terms. Constant blocks again contribute zero modulo constants. Thus the first alternative holds also in this case.

### 2.4. Counting the surviving tensors

Let $Z$ denote the span of all the active tensors, in $U\otimes V$ before the double quotient. If $D<\min(a,b)/100$, their images must span at least
$$
 (a-2D)(b-2D)-D > 0.94ab \tag{6}
$$
dimensions, since all further tree spaces together with $J$ span pair space. Here the case $a=0$ or $b=0$ is vacuous.

If the $d_i$ are all at most $(2/3)(m-1)$, the first anchor condition puts $Z$ in
$$
 L_{\mathcal A}\otimes V + U\otimes L_{\mathcal B}.
$$
Its codimension is at least $(a/3-D)(b/3-D)>0.10ab$ by (4). This contradicts (6).

If the $d_i$ are all larger, (5) puts $Z$ in the sum of
$$
 \bigoplus_{j\in\mathcal B} L_{\mathcal A}(r_j)\otimes U_j,\qquad
 \bigoplus_{i\in\mathcal A} U_i\otimes L_{\mathcal B}(r_i).
$$
The first space has dimension at most $(a/3+2a/(m-1)+D)b$ and the second has the analogous bound. Their sum has dimension below $0.8ab$ for $m\ge60$, again a contradiction. This proves (3).

## 3. Exclusively touched paths

Fix $m=10000$ and $k=m+10$. In the internal tree of $T_0$ consider a collection of vertex-disjoint paths of length $k$. For a given sublist of the list from Section 1, suppose each path is entirely covered by a single change set of that sublist, and no other change set of that sublist meets the path in an edge. Then the number of these paths is $O(\epsilon+1)$.

Here are details of the geometry and constants. Write $q$ for the number of paths, and choose an arbitrary reference leaf $c$. Contract the paths to points in the full tree, and consider the minimal subtree connecting these points and $c$. At most $q/2$ of the points have degree greater than six. Indeed in this subtree all unmarked vertices have degree at least two, and the degree sum on the $q+1$ marked vertices is at most $2q$. Keep the paths of degree at most six. On each such path choose $m$ distinct off-path branches at its interior vertices not leading to $c$ or to any other path, and one leaf in each. This is possible since a length-$k$ internal path has $k-1$ interior vertices. These chosen blocks are disjoint.

For a path $P$ with block $X_i$, every tree retaining $P$ agrees with $T_0$ on its joint anchored projections to $X_i$ at $c$ and at any external chosen leaf. Indeed all chosen block leaves are in distinct off-path branches, with no external chosen leaf there. Each external anchor has a prescribed attachment vertex along the path, with both endpoint branches treated as a single attachment at that endpoint. The path splits fix the resulting restricted rooted trees. If both anchors are in the same branch the two projections agree on every tree vector, as is also seen directly by anchoring each split clique. More explicitly, retaining the path fixes the tree obtained by contracting each interior branch to a leaf and doing the same to the union of the two end branches at each endpoint. Edges internal to an incident branch with at most one block leaf give zero modulo constants in both projections. The same holds for branches with no block leaves regardless of the positions of the anchors in them. This verifies condition 1.

A split of a tree retaining $P$ that cuts $X_i$ cannot cut a different chosen block. If the split is on the path, the other block lies entirely in one incident branch. Otherwise the split must be internal to a branch containing a chosen block leaf, and this branch contains no external chosen leaf. Thus condition 2 holds whenever the two classes of blocks have disjoint sets of exceptional trees. This argument uses the fact that the exceptional tree for one block may also be exceptional for other blocks in its class.

Compute $d_i$ with the common anchor $c$ and the given sublist. Keep the larger of the two types from Section 2, giving $t\ge q/4$ blocks. These $d_i$ do not change upon discarding any of the other blocks, by restriction. If any one exceptional tree owns at least $t/3$ of the retained blocks, then $(t/3)k\le108(\epsilon+1)$ since the paths are disjoint. Otherwise partition the blocks by whole owners into two classes of size at least $t/3$ each, by accumulating owners until that threshold is reached.

Take $Y$ to consist of just the retained blocks and $c$. The only nontrivial restrictions of common splits of the sublist to $Y$ divide whole blocks and the reference leaf. Indeed all path edges of the kept blocks are absent from the common set. Inside each of their private incident branches there is at most one chosen leaf. Consequently the number $b$ in (2) is at most $t$ by compatibility of the restricted splits on $t+1$ objects. Applying (2) and (3) gives
$$
 \frac{t(m-1)}{300}\le 2(\epsilon+3\epsilon+t)+2\epsilon+2,
$$
which proves the claim on $q$.


## 4. Extracting an exclusive sublist

Discard from the original list the trees whose change sets have fewer than $2^{2k+5}$ edges. This costs $O(\epsilon)$ covered edges. The union of the remaining change sets has size
$$
 N\ge c_0 n-O(\epsilon+1).
$$
If $N=0$ we are done. Assume $N>0$ and let $h$ now count the remaining trees. Write $\mu(e)$ for the number of their change sets containing an edge $e$ of the union. This is an integer between $1$ and $h$. Use edge distance in the internal tree, with incident edges at distance one.

Every change set containing $e$ contains a length-$k$ path through $e$. In fact the change set is connected, and a degree-three tree of diameter less than $2k+2$ has fewer than $2^{2k+5}$ edges. From the edge one can therefore extend at least $k$ steps toward some extremity. The number of candidate paths for any $e$ is bounded by a constant $C_1$ depending only on $k$. Thus some path $P_e$ is entirely covered by at least $\mu(e)/C_1$ of the change sets.

Put $L=\exp(\sqrt{\log(h+2)})$. Call an edge of the union good if every edge $f$ of the union at distance at most $k$ satisfies $\mu(f)\le L\mu(e)$. From any edge one reaches a good edge by at most $\log h/\log L$ jumps of length at most $k$, since every jump increases the positive multiplicity by a factor greater than $L$. Balls of radius $r$ in a degree-three tree contain at most $C_2 2^r$ edges. Hence the good edges number at least
$$
 N \exp(-O(\sqrt{\log(h+2)})).
$$
Greedily thin these good edges to pairwise distances greater than $2k+2$, losing only a constant factor. Their chosen paths are vertex-disjoint.

For each retained edge $e$, write $s_e$ for the number of remaining change sets meeting $P_e$ in at least one edge. There are at most $kL\mu(e)$ of them. Take the most populous dyadic class of these numbers, with $2^j\le s_e<2^{j+1}$, losing a factor at most $1+\log_2 h$. Sample each tree independently with probability $p=2^{-j-1}$. For each of the paths in this class the probability that exactly one sampled change set meets it and that this set covers the entire path is at least
$$
 \frac{\mu(e)}{C_1}\,p(1-p)^{s_e-1}
 \ \ge\ \frac{1}{8C_1 kL}.
$$
Indeed $p\ge1/(2s_e)$ and $(1-p)^{s_e-1}\ge1/4$. By linearity of expectation a sublist exists with at least $N\exp(-O(\sqrt{\log(h+2)}))$ paths as in Section 3. Thus
$$
 N\le(\epsilon+1)\exp(O(\sqrt{\log(h+2)})).
$$
Combining with the lower bound for $N$ and $h\le 3\epsilon\le 3\binom n2$ proves the theorem.

