# Controlling the number of newly changed components

> **Working draft · 29 December 2026.** This argument is awaiting review. See the [scope and open questions](../README.md) before using it.

A variational choice of the tree list strengthens the conclusion of [Simultaneous-paths.md](Simultaneous-paths.md), abbreviated SP. The definitions of $W,\epsilon,T_0,E$ and the rank and restriction estimates are those of [Subtree-increment.md](Subtree-increment.md), abbreviated SI.

**Theorem.** There is an absolute constant $C$ such that every compatible irredundant quartet family on $n\ge4$ leaves satisfies
$$
 \epsilon+1\ \ge\ \frac{n}{C\log(n+2)},\qquad
 \epsilon=\binom n2-3n+7-|\mathcal Q|.
$$

## 1. Choosing the list by a rank objective

Call a binary tree available if its tree space has rank at most one modulo $K$. Consider any list of $h$ available trees in addition to $T_0$. Write $S$ for the sum of their tree spaces, $R_i=E\setminus E(T_i)$ for their change sets, $U=\bigcup_i R_i$ and $B=E\setminus U$. Set
$$
 \Theta=\dim S-(2n-3)-|U|-\tfrac54 h .
$$
The initial empty list gives zero. The proof of the SI potential upper bound applies verbatim and gives $\Theta\le\epsilon-h/4$. Choose a list maximizing $\Theta$, and among maximizers minimize $\sum_i |R_i|$. Such a list exists because $h\le4\epsilon$ is necessary to attain a nonnegative score. There is no requirement that individual $R_i$ be connected.

The following facts remain true for this list.

* Its union $U$ has size at least $c_0 n-O(\epsilon+1)$, with an absolute $c_0>0$. In fact take the path packing from SI Section 4. On any still common path of length $90$ with zero restriction codimension of $W$, the SI extension would increase the unpenalized potential $\Phi=\Theta+h/4$ by at least $g-1$ while adding at most $g+1$ trees, for an integer $g\ge2$. This increases $\Theta$, impossible.
* Every connected component of each $R_i$ has size at most $108(\epsilon+1)$. The tree obtained by using that component alone is available by the localization argument, so the proof of SI (5) applies. It uses only the availability of the initial tree and the spanning and quotient properties of the original collection for the subsequent additions.
* For every sublist, the completion lemma SP (2) holds with that sublist's size $h'$ and its number $b$ of distinct nontrivial common splits on restriction. In applying the lemma we may still use the original available trees spanning $W$. All trees of the sublist are themselves available. If their spaces extend beyond $W$, adding a complement of $W|_Y$ still suffices for the required spanning assertion.

## 2. New edges and compatible replacements

Order this maximizing list in any way. When adding $T_i$, write $U_-$ for the union of the preceding change sets and
$$
 X_i=R_i\setminus U_-,\qquad
 \ell_i=\#\{\text{splits of }T_i\text{ incompatible with some member of }X_i\},\qquad
 \delta_i=\ell_i-|X_i|.
$$
The inequality $\ell_i\ge |X_i|$ follows by compatible completion. Every other still common split already occurs in $T_i$. Thus at this step the projection on all still common splits, zero on the old summands, has rank $\ell_i$ on $P(T_i)$. Consequently
$$
 0\le\sum_i\delta_i\le\dim S-(2n-3)-|U|\le\epsilon+h. \tag{1}
$$

For clarity we describe a partially resolved tree $G_i$. Start with every internal split of $T_i$ compatible with $X_i$, then insert every member of $X_i$. These distinct splits are pairwise compatible and give a tree with total deficit $\delta_i$, where a vertex of degree $d\ge3$ has deficit $d-3$. This total follows by counting internal splits. Delete the edges coming from $T_i$ in $G_i$, leaving components of $X_i$ edges and possibly isolated vertices. Count only the components with at least one $X_i$ edge. Call one tight if all its vertices have degree three in $G_i$. Let $q_i$ be the number of counted components and $z_i$ the number of tight ones. We have
$$
 q_i\le z_i+\delta_i . \tag{2}
$$

A tight component $Q$ admits a replacement inside the original $T_i$. Contract the $X_i$ edges in $G_i$. The remaining tree is precisely the partially resolved tree obtained by keeping the compatible splits of $T_i$. Both $G_i$ and $T_i$ refine it. At the vertex corresponding to $Q$, use the resolution from $G_i$, which is binary by tightness. Elsewhere keep the resolution of $T_i$. This restores precisely the $|Q|$ genuine edges of $Q$, replacing the same number of old $T_i$ splits. Here $|Q|$ counts edges. All other splits of $T_i$ remain, and the new tree is available because every inserted split belongs to $T_0$. Different tight components in the same step can be replaced independently.

Let $a_Q$ count the edges of $Q$ not in any other change set of the **whole** maximizing list. The replacement decreases $|U|$ by $a_Q$. Therefore it decreases $\dim S$ by at least $a_Q+1$. Otherwise it would improve $\Theta$, or preserve $\Theta$ while strictly decreasing the secondary criterion.

Now make all the tight replacements at once, over all steps. Their combined rank loss is at least the sum of the individual rank losses. Indeed represent $S$ by the list of generating cliques, giving repeated generators distinct indices, together with the fixed tree space $P(T_0)$. The inserted cliques are already in that fixed space. The deletions remove disjoint index sets. Rank loss on deleting disjoint sets is superadditive by submodularity of linear rank. The combined support loss is exactly $\sum_Q a_Q$, since each edge belongs to only one of the disjoint fresh sets $X_i$. The new rank is at least $2n-3+|U|-\sum_Q a_Q$ by the elementary projection argument for every tree list. Thus
$$
 \sum_i z_i\le \dim S-(2n-3)-|U|\le\epsilon+h,\qquad
 \sum_i q_i\le 2(\epsilon+h). \tag{3}
$$
The use of the maximizing list here avoids any assumption that changes satisfy a strict Hall inequality.

## 3. Counting components in the original internal tree

The components in (2) use $G_i$. Let $x_i$ instead count the connected components of $X_i$ in the internal tree of $T_0$, with adjacency at a common vertex. We show
$$
 \sum_i x_i=O(\epsilon+1) \tag{4}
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
Since $U_-\cup A_i=U_-\cup R_i$, summing telescopes to $\sum_i d_i\le\sum_i q_i$. Equations (1) and (3) now prove (4).


## 4. Sampling a sublist

For each host edge $e\in U$ let $I_e=\{i:e\in R_i\}$. In a uniformly random order the owner of $e$ is the first tree indexed in $I_e$. Two incident covered edges have different owners with probability
$$
 \frac{|I_e\triangle I_f|}{|I_e\cup I_f|}.
$$
For any order the owner classes are the fresh edge sets $X_i$. The total number of incident edge pairs with different owners is $O(\sum x_i)$, since their connected components form edge-disjoint subtrees and the host has degree at most three. More explicitly, if one sums the vertex counts of the components of the $X_i$ and subtracts the vertex count of their union, one gets $\sum x_i-c(U)$. Every vertex meeting two or more components contributes at least one, and accounts for at most three incident pairs.

For a fixed large constant $k=10010$ take a maximal packing of vertex-disjoint length-$k$ paths in $U$. The number of paths is at least $c_1|U|-O(c(U))$ for an absolute $c_1>0$. Indeed after deleting their vertices the residual components have bounded size and number at most $c(U)+3(k+1)$ times the number of paths, with the obvious additive interpretation $c(U)+3(k+1)\#\{\text{paths}\}$. Also $c(U)\le\sum x_i=O(\epsilon+1)$.

For a packed path $P$, write $I^-_P=\bigcap_{e\in P}I_e$ and $I^+_P=\bigcup_{e\in P}I_e$. Its probability of a single owner in random order is precisely $|I^-_P|/|I^+_P|$. By (4), for every order only $O(\epsilon+1)$ paths have more than one owner. Averaging shows that all but $O(\epsilon+1)$ of the paths satisfy $|I^-_P|\ge |I^+_P|/2$.

Select a most populous dyadic class $2^j\le |I^+_P|<2^{j+1}$ of the latter paths, then sample each tree independently with probability $2^{-j-1}$. Each class member has probability at least $1/16$ of being met by exactly one selected tree that covers its whole path. Thus some sublist gives at least
$$
 \frac{c_2 n-O(\epsilon+1)}{1+\log_2(h+1)}
$$
such paths, for an absolute $c_2>0$.

SP Section 3 applies to this sublist with two minor changes. Use a connected component of a change set as the owner, and substitute $h'\le4\epsilon$ in (2) of SP. A tree may have several owner components. No split of that tree can cut two chosen blocks whose paths lie in different components, because a retained genuine edge separates those two blocks. Indeed the paths lie in distinct components after one deletes all retained genuine edges, and their chosen leaves use incident branches pointing away from all other paths. Thus the partition by owner components has the required no-crossing property even when one tree owns several components. Each owner component has size at most $108(\epsilon+1)$ as noted in Section 1. The proof of SP therefore still bounds the number of such paths by $O(\epsilon+1)$. Using $h\le4\epsilon$ proves the theorem.

