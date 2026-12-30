# A stronger upper bound from the simultaneous deletion displays

> **Working draft · 29 December 2026.** This argument is awaiting review. See the [scope and open questions](../README.md) before using it.

**Theorem.** For $n\ge4$, an irredundant compatible set of quartets on $n$ leaves has size at most
$$
 \boxed{\binom{n-3}{2}+1}.
$$
Here irredundant means that for each quartet there exists a binary display of all the others failing this quartet. Thus the same bound holds for minimal definitive families. A minimally incompatible family on $n$ leaves has size at most
$$
 \boxed{\binom{n-3}{2}+2}.
$$
The last assertion follows by removing any one member. The remainder is compatible, and for each member of the remainder a display after deleting just it from the original family witnesses its irredundancy.

For the definitive and incompatible constructions of [the grid note](Quartet-grids.md), these upper bounds give exact maxima for minimal definitive families through $n=8$, and for minimally incompatible families through $n=6$.

## 1. The pair space and tree subspaces

All trees below are binary unrooted trees on a fixed set $X$ of $n$ leaves. Write $E(T)$ for the $n-3$ internal edge splits of a tree $T$. Two splits are compatible if one of the four intersections of their sides is empty. A pairwise compatible split set is displayed by a common tree. Indeed orient all splits away from a reference leaf $r$. The resulting sides are laminar and give the tree by inclusion after adding the singletons and the whole nonreference set. Thus at most $n-3$ compatible nontrivial splits are possible, with equality giving a binary tree with exactly those internal splits. A binary tree fails a quartet precisely when some edge crosses both prescribed pairs. This follows by restricting to the four leaves, since a binary tree resolves all quartets.

Fix the reference leaf $r$, write $Y=X\setminus\{r\}$, and let $V$ have one coordinate per unordered pair in $Y$, over $\mathbb F_2$. For $S\subseteq Y$ write $v(S)$ for the vector with entries $v(S)_{ij}=1$ when $i,j\in S$ and zero otherwise. Identify each split with its side missing $r$. The linear functional for $ab\mid cd$ is
$$
 f_{ab\mid cd}(v)=v_{ac}+v_{ad}+v_{bc}+v_{bd},
$$
with entries involving $r$ interpreted as zero. On $v(S)$ this is exactly the indicator that both pairs cross the cut of $S$.

Root the nonreference part of $T$ at the neighbor of $r$. Write $S_u$ for the descendant leaves of each internal vertex $u$. Let $V(T)$ be the span of all $v(S_u)$, including the root vector $v(Y)$. These $n-2$ vectors are independent. For
$$
 v=\sum_u c_u v(S_u),\qquad p_u=\sum_{w\text{ ancestor of }u} c_w
$$
where a vertex is its own ancestor, the coordinate $v_{ij}$ equals $p_u$ when the least common ancestor of $i,j$ is $u$. Taking one pair from the two child subtrees at each vertex gives every $p_u$, hence every $c_u$.

For any set of splits $J$ define the linear map $\Delta_J$ by collecting, for each $A\in J$, all coordinates of the form
$$
 v_{ij}+v_{kj}\qquad(i,k\in A,\ i\ne k,\ j\in Y\setminus A).
$$
Here and below a split is identified with its nonreference side.

**Projection lemma.** The rank of $\Delta_J$ on $V(T)$ is exactly the number of splits of $E(T)$ incompatible with at least one member of $J$.

Indeed a clade vector for a split compatible with every member of $J$ maps to zero, as does $v(Y)$. Conversely suppose $\Delta_J(v)=0$ for $v\in V(T)$. Let $S_u$ be incompatible with $A\in J$. Choose $i\in S_u\cap A$ and $j\in S_u\setminus A$ in different child subtrees of $u$, possible since both kinds occur below $u$. Also $A\setminus S_u$ is nonempty. Let $u'$ be the parent of $u$.

If the sibling subtree of $u$ meets $A$, choose $k$ there in $A$. Then
$$
 p_u=v_{ij}=v_{kj}=p_{u'}.
$$
Otherwise take any $k\in A\setminus S_u$ and a leaf $j'$ in the sibling subtree. Now $k$ is outside $S_{u'}$, so $v_{kj}=v_{kj'}$ by the common least ancestor. Thus
$$
 p_u=v_{ij}=v_{kj}=v_{kj'}=v_{ij'}=p_{u'}.
$$
In both cases $c_u=0$. The kernel on the tree subspace is therefore exactly the span of the compatible clade vectors. This proves the lemma.

## 2. Counting directions contributed by new displays

Let $\mathcal Q$ be irredundant and compatible, of size $m$. Write $F:V\to\mathbb F_2^m$ for the map of all its quartet functionals and $K=\ker F$. Use all the genuine binary displays of $\mathcal Q$. Let
$$
 B=\bigcap_{T\text{ genuine}} E(T).
$$
For each $q\in\mathcal Q$ select a private tree $T_q$ displaying all other quartets and failing $q$, maximizing $|E(T_q)\cap B|$. In a genuine tree $V(T)$ lies in $K$. In $V(T_q)$ the map $F$ has rank one, with image the coordinate line of $q$. This follows from an edge crossing both pairs of $q$, since no other listed quartet can fail there.

Let $W$ be spanned by all these tree subspaces, genuine and selected private. Then $F(W)$ has dimension $m$. We will lower-bound $\dim(W\cap K)$ by adding trees to the spanning list one at a time.

Suppose the trees already used have common internal splits $J$. For the next tree $T$ let
$$
 d=|J\setminus E(T)|,\qquad
 \ell=|\{e\in E(T): e\text{ incompatible with some member of }J\}|.
$$
Then $\ell\ge d$. Delete all $\ell$ incompatible splits from $E(T)$ and add the $d$ missing members of $J$. The result is pairwise compatible, so has at most $n-3$ members.

The projection $\Delta_J$ vanishes on all previous tree subspaces. By the projection lemma the new subspace has rank $\ell$ under this projection. Hence for a genuine tree we gain at least $\ell$ new dimensions inside $W\cap K$. For a private tree we gain at least $\ell-1$, since intersecting its subspace with $K$ costs just one dimension.

Start with all the genuine displays. The first contributes $n-2$ dimensions. The telescoping sum of $d$ over the additional genuine displays is $n-3-|B|$, so we obtain at least
$$
 n-2+n-3-|B|
$$
dimensions of $W\cap K$.

## 3. A full gain for overlapping changes

For each selected private tree put $D_q=B\setminus E(T_q)$. These sets cover $B$. To see this, take $e\in B$ and a genuine tree. Interchange two branches across $e$, changing just this split. This new binary tree cannot display all of $\mathcal Q$ because $e$ is mandatory. A failed quartet was separated by $e$ in the genuine tree and by no other edge, since all the others survive. Its private tree must therefore omit $e$ too.

Partition $B$ into components by linking any two edges belonging to the same $D_q$. Let $c$ be the number of components, zero if $B$ is empty. Each nonempty $D_q$ belongs to a single component. Within each component order its nonempty change sets starting with any one and then taking sets meeting the previous union. This is possible by connectivity. Add the corresponding private trees in that order. Ignore empty change sets and changes with $d=0$ for the lower bound.

The first tree in each component contributes at least $d-1$. **Every later tree in the same component contributes at least $d$.** For $d>0$ it suffices to show $\ell>d$. Otherwise the compatible replacement in Section 2 would have exactly $n-3$ splits and thus give a binary tree $T'$ containing those splits and no others. All retained splits come from $T_q$, and every added split is mandatory in genuine displays. Consequently no split of $T'$ can cross both pairs of any member of $\mathcal Q\setminus\{q\}$. By binary resolution $T'$ displays all those quartets.

No member of $B$ was removed, since the common set $J$ at this stage is a subset of $B$ and $B$ is compatible. At least one member of $B$ was added. However $D_q$ also meets the earlier change sets. Such a previously missing edge of $B$ is absent from $J$ and from $E(T_q)$, so remains absent from $T'$. Thus $T'$ cannot be genuine. It is a private tree for $q$ with more members of $B$ than $T_q$, contradicting the choice of $T_q$. This proves the full gain.

The sum of $d$ over the private trees is $|B|$. Hence
$$
 \dim(W\cap K)\ge 2n-5-c.                                      \tag{1}
$$

## 4. Recovering the component losses

Fix one genuine tree $T_0$. For every unordered pair $e,f$ of mandatory edges in different components construct an additional quartet functional as follows. At the endpoint $u$ of $e$ farther from $f$, choose two leaves $a,b$ in the two branches away from $e$. At the endpoint $v$ of $f$ farther from $e$, choose $c',d'$ in the two branches away from $f$. Take the quartet $ab\mid c'd'$. Either $e$ or $f$ suffices to display it. Each selected tree, genuine or private, retains at least one of those edges since each $D_q$ lies in one component. Thus all these functionals vanish on $W$.

They are independent on $V$. More generally choose one quartet per selected pair of distinct internal vertices $u,v$ of a fixed binary tree, using the two outward branches at each end of their connecting path. The two prescribed leaf paths are disjoint with connecting path exactly $[u,v]$. For the evaluation associated to $u,v$, take a cut with one side the union of one outward branch at $u$ and one at $v$, using its complement if the union contains $r$. This evaluates to one on its own quartet.

If another selected quartet also evaluates to one, both of its disjoint leaf paths must cross the cut. Each uses one of the two outward branch edges leading into the union. They cannot use the same edge, so one path contains $u$ and the other $v$. Therefore their connecting path is contained in $[u,v]$. At equal length this implies the same pair of internal vertices. Ordering by path length gives a triangular evaluation matrix with diagonal ones. The mandatory edge pairs used here do give distinct vertex pairs, since the original edges are recovered as the first and last edges of the connecting path.

Writing the component sizes as $b_1,\ldots,b_c$, we have proved
$$
 \dim W\le\binom{n-1}{2}-\sum_{i<j}b_i b_j.
$$
Together with (1) and $\dim F(W)=m$ this gives the more detailed bound
$$
 m\le \binom{n-3}{2}+c-\sum_{i<j}b_i b_j
 \le \binom{n-3}{2}+1 ,
$$
since $c-\binom c2\le1$. This proves the theorem.

## 5. Transfer to characters with more states

The same upper bounds hold for sets of characters interpreted by pairwise disjoint state subtrees, including partial splits with arbitrarily many unspecified leaves. On a binary tree failure of a character is witnessed by a failed quartet with one pair in each of two different states. Indeed two overlapping minimal state subtrees give a common vertex lying on a path between two leaves of each state. A singleton state cannot meet another state's span. Conversely display of a character implies display of every such quartet.

For a compatible irredundant family choose a private binary tree for each character and retain one failed quartet of that character there. Each private tree displays all other selected quartets, and a common tree displays them all. Consequently the selected quartets are distinct and form an irredundant compatible set. The bound $\binom{n-3}{2}+1$ applies. In particular it applies to inclusion-minimal definitive sets of characters. For a minimally incompatible family first remove any one character and apply this argument to the remaining compatible irredundant family, giving $\binom{n-3}{2}+2$. This use of private displays does not require the full set of selected quartets to determine the original characters.

## 6. Independent checks

[The dimension checker](audit_upper.py) constructs all unrooted binary trees through $n=8$ by recursive unordered divisions away from a chosen reference leaf. It recognizes displayed quartets by edge separation, selects private trees by maximizing retention of mandatory splits, and checks the lower bound (1), the stated codimension bound, and their combination by explicit binary rank computations. It tests every subset of the quartets of one tree of each shape through $n=6$, then randomized families on seven and eight leaves. Through six leaves the number of cherries distinguishes the unlabelled shapes, since the graph induced by the internal vertices has at most four vertices. The recursive definitive construction is checked separately at each size. The [results](upper-audit.csv) count irredundant instances tested, including repetitions.

[The additional audit](audit_quartets.py) tests the projection lemma directly on 10,000 random choices of two trees and a subset of the first tree's internal splits with $4\le n\le18$. These checks are supplementary to the proof.
