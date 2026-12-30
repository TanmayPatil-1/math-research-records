# A rank increment on changed subtrees

> **Working draft · 29 December 2026.** This argument is awaiting review. See the [scope and open questions](../README.md) before using it.

Let $\mathcal Q$ be any compatible irredundant quartet family on $n\ge4$ leaves. Write
$$
 p=n-3,\qquad \epsilon=\binom n2-3n+7-|\mathcal Q|.
$$
The following is an unconditional bound. The constants have ample slack.

**Theorem.** $\epsilon=\Omega(\sqrt n)$.

Use the unanchored binary pair space $V$ and tree subspaces $P(T)$ of [Tensor-cut.md](Tensor-cut.md), with common kernel $K$, genuine tree $T_0$ and $E=E(T_0)$. Thus $\dim K=3n-7+\epsilon$, $\dim P(T_0)=2n-3$ and $\epsilon\ge0$. For a split set $J$, $\Delta_J$ collects every quartet evaluation with one pair on each side of some split in $J$. Its rank on a tree space counts the splits of that tree incompatible with a member of $J$. We use only Section 1 of [Fragment-rank.md](Fragment-rank.md), specifically
$$
 \operatorname{rank}\Delta_J K\ge |J|-1\quad(J\subseteq E),
 \qquad w:=\operatorname{codim} W\le2\epsilon+2, \tag{1}
$$
where $W$ is the sum of all genuine and the selected private tree spaces as there.

## 1. A two-tree estimate without any path assumption

On a set of $s$ leaves let $J$ be a subspace containing two tree spaces $P_0,P_1$. Suppose a collection of further tree spaces maps onto a spanning set of the quotient by $J$, each space having rank at most one in that quotient. There is no condition on which splits witness that line. Put
$$
 L=\dim J/(P_0+P_1).
$$
Then
$$
 L\ge s/18-2. \tag{2}
$$

To prove this, we give the small modification needed in Section 4 of [Tensor-cut.md](Tensor-cut.md). The result is immediate if $s\le36$. Choose a balanced split in each tree, each side having at least $s/3$ leaves. Choose two opposite cells $A,B$ of the intersections with $a=|A|,b=|B|\ge s/9$ and $t=a+b\ge4s/9$. Indeed the pairing of larger total size works unless a cell has size below $s/9$, in which case the opposite pairing has each cell at least $2s/9$. Restrict everything to $A\cup B$ and write $J'$ for the restricted kernel. Both restricted trees have the split $A|B$. In particular $\dim J'\le 3t-7+L$, and $J'$ projects into
$$
 U\otimes V_B,\qquad
 U=\mathbb F_2^A/\langle\mathbf1\rangle,\quad V_B=\mathbb F_2^B/\langle\mathbf1\rangle
$$
with rank $d\le L$, by taking the cross rectangle modulo row and column additions. Denote its image by $M$. Every split projects to the tensor of its two side indicators, nonzero precisely at incompatible splits.

In $M$ form the span of (i) all its rank-one tensors and (ii) sums of the tensors of two adjacent incompatible edges of one of the further trees when the two tensors have the same nonzero residue modulo $M$. Choose a basis from these generators, of size $d_0\le d$, and collect all their factor spaces on the two sides into $U_0,V_0$, each of dimension at most $2d_0$. Thus every generator has both its row and column spaces contained in the indicated spaces.

Consider any split of a further tree whose tensor survives the double quotient $(U/U_0)\otimes(V_B/V_0)$. Both its factors lie outside the indicated spaces. It cannot have an adjacent incompatible edge with the same nonzero residue. Indeed the two independent tensors either share a factor, which is included by their rank-one sum, or have both pairs of factors independent, in which case both factors are included by their rank-two sum. It cannot have an adjacent incompatible edge with zero residue either. If a factor is shared, it was already included. Otherwise the third branch has both factors nonzero, the sums of the two corresponding factors, so also gives an incompatible edge. This third edge cannot have nonzero residue by the preceding argument and the rank-one hypothesis. Thus both adjacent edges are in $M$, forcing the original factors into the indicated spaces by addition. Since the incompatible edges form a connected subtree, the surviving split is the unique incompatible edge. Every compatible split of its tree lies in $J'$ up to its clique representation, because the nonzero line from that tree projects nontrivially modulo $M$.

The four incident branches at this incompatible edge give two pure clades on $A$ and two on $B$. Summing the cliques of the two pure $A$ clades with the clique of $A$ shows that the additive vector on $A$ given by the first factor, extended by zero elsewhere, belongs to $J'$. The same holds on $B$.

If $2L\ge\min(a-1,b-1)$, (2) already follows. Otherwise the surviving factors span $U/U_0$ on the first side and $V_B/V_0$ on the second. In fact, if the first span were proper, projection to a one-dimensional missing factor would require $M$ to cover a space of dimension at least $b-1-2d_0>d-d_0$. But the chosen $d_0$ basis elements die in the double quotient. The second side is identical. Thus $J'$ contains at least $a-1-2d$ dimensions of padded additive vectors on $A$, and $b-1-2d$ on $B$.

The hereditary estimate in Section 1 of [Tensor-cut.md](Tensor-cut.md) gives $\dim J'|_A\ge3a-7$. Thus the two restricted trees on $A$ contribute at least $2a-6-L$ dimensions modulo additive matrices. Every such direction can be realized supported in $A$ in $J'$, by taking cliques inside the corresponding side of the common split. The same holds in $B$. Together with the padded additive directions and the raw cross rank $t-1+d$ this yields
$$
 3t-7+L\ge\dim J'\ge4t-15-2L-3d,
 \qquad L\ge(t-8)/6.
$$
This proves (2).

## 2. Tree lists and a restriction inequality

Enlarge the available collection of trees by localizing each connected component of the changes of each selected tree. Namely, if $R$ is a connected component of $E\setminus E(T)$ for a selected tree $T$, take the tree retaining exactly $E\setminus R$ of the genuine splits and resolving the region $R$ as $T$ does. This exists by contracting all changes in $T_0$ and refining the resulting vertices independently as in Section 2 of [Fragment-rank.md](Fragment-rank.md). Its space is contained in $P(T_0)+P(T)$ and has rank at most one modulo $K$. Conversely all the localized trees for $T$, together with $T_0$, contain all the splits of $T$. In what follows use just $T_0$ and these localized trees. Their spaces still span $W$, and every nonempty change set is connected.

For a list of $h$ localized trees together with $T_0$, let $S$ be the sum of their spaces, $B\subseteq E$ their common internal splits, and $U=E\setminus B$. Define
$$
 \Phi=\dim S-(2n-3)-|U|-h .
$$
Initially $\Phi=0$, and for every list $\Phi\le\epsilon$. In fact $S\subseteq\ker\Delta_B$, so by (1)
$$
 \dim S\le h+\dim K-d(B)\le h+3n-7+\epsilon-|B|+1
       = h+2n-3+|U|+\epsilon.
$$

**Restriction inequality.** Suppose every member of $B$ is trivial or empty when restricted to a leaf set $Y$ of size at least four. Upon appending a localized tree $T$, let $S'=S+P(T)$. Then
$$
 \Phi'-\Phi\ge \dim(S'|_Y)/(S|_Y)-1. \tag{3}
$$
Without any condition on $Y$ we always have $\Phi'-\Phi\ge-1$.

Indeed let $j=|B\setminus E(T)|$ and let $\ell$ internal splits of $T$ be incompatible with $B$. Removing those $\ell$ splits and inserting the $j$ missing members of $B$ gives a compatible system, so $\ell\ge j$. It extends to a binary tree by adding $\ell-j$ further splits. On $Y$, the inserted $j$ members of $B$ give only additive and constant directions. Consequently $P(T)\cap\ker\Delta_B$, restricted to $Y$, has codimension at most $\ell-j$ in $P(T|_Y)$. Here we used that the completed tree also restricts to a binary tree, whose space on $Y$ has dimension $2|Y|-3$. Since $\Delta_B S=0$ and $\Delta_B P(T)$ has rank $\ell$, the increase in $\dim S$ is at least
$$
 \ell+\dim(S'|_Y)/(S|_Y)-(\ell-j)
   =j+\dim(S'|_Y)/(S|_Y).
$$
Subtract $j+1$ to obtain (3). Even without $Y$ the increase is at least $\ell\ge j$. The trivial restriction property persists when more trees are appended, since the common splits can only decrease.


## 3. A local consequence

Let $R$ be any connected set of $k\ge1$ still common edges of a current list. Retain one leaf in each of its $s=k+3$ incident branches in $T_0$, forming $Y$. Every current tree restricts on $Y$ to $T_0|_Y$, since it retains all $k$ distinct nontrivial splits there. Every split in $E\setminus R$ restricts trivially or disappears. Suppose some localized tree changes all of $R$. Append it to the list. On $Y$ the sum is now precisely the sum of two tree spaces. The hypothesis of (3) holds from this point on.

Append trees with restriction rank gain at least two while possible. Write $g$ for the total increase of $\Phi$ in these additional steps after the first appended tree. Each such step contributes at least one to $g$, and its restriction rank gain is at most twice its contribution. Hence the space on $Y$ has grown by at most $2g$ beyond the initial two-tree sum. All available tree spaces now have rank at most one modulo this space after restriction. Adjoin to the space an arbitrary complement of $W|_Y$ in the full pair space on $Y$, of dimension $w_Y\le w$. The hypotheses of (2) now hold, giving
$$
 2g+w_Y\ \ge\ (k+3)/18-2 . \tag{4}
$$

In particular every localized tree changes at most
$$
 k_{\max}\le18(2\epsilon+w+4)\le108(\epsilon+1) \tag{5}
$$
edges. Indeed use the initial list consisting just of $T_0$ and let $R$ be its whole change set. Appending the tree increases $\dim S$ by exactly $k$ by the projection lemma, so the potential after that step is $-1$, and $g\le\epsilon+1$.

## 4. Packing paths

In the internal tree of $T_0$ choose a maximal family of edge-disjoint paths of fixed length $k=90$. Let $M$ be their number. Since the internal tree has maximum degree three,
$$
 n\le C_0(M+1)
$$
for a numerical constant $C_0$. Indeed after removing $90M$ edges each of the at most $90M+1$ remaining components has diameter less than $90$, hence bounded size.

Choose a representative set $Y$ as above for each path. At most $w$ paths have $w_Y>0$. To see this, every functional on $Y$ annihilating $W|_Y$ annihilates $P(T_0|_Y)$. The annihilator of this tree space has dimension $\binom{s-2}2$, with a basis given by one quartet per unordered pair of internal vertices using the two outward branches at each end. Their independence is proved by triangular cuts in Section 4 of [Quartet-upper.md](Quartet-upper.md). These bases on the separate $Y$ remain jointly independent in the full leaf space, since their internal vertex pairs lie on the respective paths and no two edge-disjoint paths share two vertices. Hence the sum of the $w_Y$ is at most $w$.

Begin with the list consisting just of $T_0$. While a path with $w_Y=0$ is entirely still common, some localized tree changes the whole path. Otherwise its endpoint quartet vanishes on $W|_Y$, impossible. Append that tree and apply the additional steps of Section 3. By (4) we obtain $2g\ge93/18-2>3$, hence $g\ge2$. The total potential increase of this stage is at least $g-1\ge1$, with at most $1+g\le3(g-1)$ trees appended. Thus all stages together use at most $3\epsilon$ appended trees. Each changes at most $108(\epsilon+1)$ edges, so at termination
$$
 M\le w+324\epsilon(\epsilon+1).
$$
This proves the theorem.

