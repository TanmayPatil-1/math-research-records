# Recursive quartet grids for incompatibility and definitiveness

> **Working draft · 29 December 2026.** This argument is awaiting review. See the [scope and open questions](../README.md) before using it.

For $n\ge4$ let $I(n)$ be the greatest size of a minimally incompatible family of quartets on $n$ leaves. Let $M(n)$ be the greatest size of an inclusion-minimal definitive family. A quartet $ab\mid cd$ asks for an edge separating the first pair of distinct leaves from the second disjoint pair. A display realizes all quartets of a family on one unrooted tree. We may refine to a binary tree. A definitive family has a unique binary display on its specified leaf set, and is minimal if deleting any quartet destroys this uniqueness. A minimally incompatible family has no display, but each single deletion has one.

**Theorem.** As $n\to\infty$,
$$
 \tfrac12 n^2-2n\log_2 n-O(n)\ \le\ I(n)\ \le\ \binom{n-3}{2}+2,
 \qquad
 \tfrac12 n^2-n\log_2 n-O(n)\ \le\ M(n)\ \le\ \binom{n-3}{2}+1.
$$
For every $n\ge11$ the construction gives
$$
 I(n)\ge 1+\left\lfloor\frac{(n-2)^2}{4}\right\rfloor
           +\left\lfloor\frac{(N-4)^2}{4}\right\rfloor,
 \qquad N=\lceil n/2\rceil .
$$
The upper bounds are proved in [the simultaneous display argument](Quartet-upper.md). The constructions below attain both upper bounds for $4\le n\le6$ and the definitive upper bound through $n=8$.

The construction attains every size from $n-3$ through $\binom n2-nh+2^h-1$ for a minimal definitive family on each fixed caterpillar, where $h=\lceil\log_2 n\rceil$.

## 1. A common grid

For a list $A$ of distinct leaves let $A^-,A^+$ denote its first and last elements. A consecutive pair is the pair of entries immediately before and after any division into two nonempty consecutive pieces. For disjoint lists $A,B$ with $p=|A|\ge2$ and $q=|B|\ge2$, let $\mathcal G(A,B)$ be all $(p-1)(q-1)$ quartets consisting of one consecutive pair from each list.

A caterpillar in list order displays each quartet on four entries with the two earlier ones against the two later ones. Every cut into a prefix and a suffix at a nontrivial division is available on this tree. The caterpillar on a list of length two is an edge and on length three is the unique three-leaf tree.

Three facts about the grid are useful.

1. The caterpillar in the concatenated order $AB$ displays the entire grid.
2. In a display of the grid no edge can split both lists into two nonempty parts each. Otherwise at least one consecutive pair from each list crosses that edge. The corresponding quartet fails since a displayed quartet cannot have both its pairs crossing another edge. In fact the subtrees spanned by the two lists are disjoint. Each is the union of the paths joining consecutive leaves of its list, and every such path from one list is vertex-disjoint from every such path of the other list by the grid.
3. Omit any cell and divide the lists at its two consecutive pairs, writing $A=A_0 A_1$ and $B=B_0 B_1$. The four nonempty chunks can be made full branches in the crossed arrangement
$$
 A_0 B_0\mid A_1 B_1 .
$$
Choose the two rooted branches of each list by cutting its caterpillar at the indicated division. The display on either list then restricts to that caterpillar. Every other grid cell has at least one pair within a single branch, whose edge separates the two pairs. The missing cell fails. Additional branches may attach along or at the ends of the central path, preserving the indicated split and all four full branches.

We use this last arrangement inside arbitrarily deep recursions.

## 2. A minimally incompatible family

Choose $N\ge2$ ordered leaves $S=s_1\ldots s_N$ and $K+1$ other leaves $w_0,\ldots,w_K$, with $K\ge1$. Write $s=s_1$, $t=s_N$, $n=N+K+1$. Divide $S$ into a binary hierarchy of consecutive intervals. An active node $v$ divides its interval into $A_v B_v$ with both child sizes at least two. Descendants must lie wholly inside one child. Put the active nodes on $K$ levels so that the nodes at each level have disjoint intervals. The ordinary recursion by depth suffices. Some levels may be empty.

Add every grid $\mathcal G(A_v,B_v)$ for an active node. For each level $h=1,\ldots,K$, start with the list $S$. For every active node at that level replace its entire sublist $AB$ by the following four entries and one break.
$$
 A^-,\quad B^-,\quad \text{break},\quad A^+,\quad B^+ .
$$
Keep all entries outside those intervals in their original order. For each pair $x,y$ of successive entries of the resulting list **with no break between them**, add
$$
 w_{h-1}w_h\mid xy .                                             \tag{1}
$$
Finally add the terminal quartet
$$
 w_0s\mid w_K t .                                                \tag{2}
$$

**Incompatibility.** A serving edge of (2) gives two colors with $w_0,s$ on one side and $w_K,t$ on the other. Choose a step $h$ where $w_{h-1},w_h$ have different colors. By (1) every neighboring pair not divided by a break in this step's list has a common color. The first and last entries $s,t$ have opposite colors. At some break the color changes, so the two first entries $A^-,B^-$ of that node have one color and its two last entries $A^+,B^+$ the other. Both lists change color. This is impossible by the grid.

**The common deletion arrangement.** For every deletion except (2) we specify one step $h$ and a division $S^0,S^1$ of the ordered leaves into two nonempty sets with $s\in S^0$ and $t\in S^1$. We put the four sets
$$
 S^0,\qquad \{w_0,\ldots,w_{h-1}\},\qquad S^1,\qquad \{w_h,\ldots,w_K\}
$$
on four full branches, joining the first two against the last two. The two $w$ branches can have arbitrary internal trees. This serves (2) and all quartets (1) at other steps since their $w$ pairs stay in one branch. To serve (1) at the specified step, it suffices that every required neighboring pair lies in one of the two $S$ branches. The missing label, if of type (1), will have its two pairs crossing the central cut.

**Deleting an ordinary step quartet (1).** Make $S^0$ a prefix and $S^1$ its complementary suffix. Take the two rooted branches by cutting the caterpillar on $S$ at this division. Thus every grid still holds. Choose the division as follows.

* For the missing pair $A^-,B^-$ within a replacement, divide inside $A$, for example immediately after $A^-$. Then $A^-$ is on the left and $B^-,A^+,B^+$ on the right.
* For the missing pair $A^+,B^+$, divide inside $B$, for example immediately after $B^-$. Then $A^-,B^-,A^+$ are on the left and $B^+$ on the right.
* Every other neighboring pair is at a boundary of two successive pieces of $S$, treating unreplaced entries as singletons. Divide there.

In each case all other required pairs at this step lie on a common side individually.

**Deleting a grid cell.** Let its node be $AB$ at level $h$ and divide $A=A_0 A_1$, $B=B_0 B_1$ at the indicated pairs. Write $S=L A B R$ with $L$ or $R$ possibly empty. Use
$$
 S^0=L A_0 B_0,\qquad S^1=A_1 B_1 R.
$$
The level-$h$ list has all entries through $A^-,B^-$ on side zero and all from $A^+,B^+$ on side one. The transition is a break, so every required pair of the step is preserved.

Within the branch $S^0$ install the rooted branches for $A_0,B_0$ from Section 1 and a third branch in the natural order of $L$ if nonempty. Root this last branch at its right end, so all prefixes of $L$ are clades. Within $S^1$ use the branches for $A_1,B_1$ and, if nonempty, the branch for $R$ rooted at its left end with all suffixes clades. Additional binary refinements are arbitrary.

The remaining cells of the target grid are displayed by the four full chunks. The restrictions on $A,B$ are their original caterpillars, so all descendant grids are displayed. A grid disjoint from $AB$ lies wholly in $L$ or wholly in $R$ and is likewise displayed. For an ancestor, its child not containing $AB$ is wholly to the left or wholly to the right. In the first case a prefix of $L$ through the later member of the pair in that child separates it from the other pair. In the second a suffix of $R$ from the earlier member does so. These are all grids. The omitted cell itself fails by the central split.

**Deleting the terminal quartet.** Put all $w$ leaves in one branch and the caterpillar on $S$ in the other. This serves all grid and step quartets. It fails (2). Thus every single deletion has a display and the full list is minimally incompatible.

## 3. Exact counts

The grids are disjoint because each grid quartet uses two leaves from each child and lies wholly inside one child of every strict ancestor. Step quartets are distinct since the $w$ pairs specify the level and the level list has distinct entries. The terminal quartet is distinct as well.

An empty level contributes $N-1$ quartets of type (1). Replacing an interval of length $p+q$ costs $p+q-3$ such quartets, since its $p+q-1$ internal neighboring pairs become two and its external links are unchanged. The corresponding grid adds $(p-1)(q-1)$. Thus the total is
$$
 \boxed{\quad 1+K(N-1)+\sum_v (|A_v|-2)(|B_v|-2)\quad}.             \tag{3}
$$
With no active node this is the usual adjacent-pair construction on two lists. For $n\ge11$, choose $K=\lfloor(n-2)/2\rfloor$, $N=n-K-1=\lceil n/2\rceil$ and only one active node, splitting $S$ into nearly equal halves. Now $N\ge6$ and the extra term is $\lfloor(N-4)^2/4\rfloor>0$.

For the asymptotic claim split every interval of size at least four into nearly equal halves. The number of active levels is $b=\max(0,\lceil\log_2(N/3)\rceil)$. Put $a=\lceil\log_2 N\rceil$. Whenever $K\ge b$ we get the precise extra term
$$
 F(N)=\sum_v (|A_v|-2)(|B_v|-2)
     =\binom N2 - N(a+b)+2^a+3\cdot 2^b-4.                        \tag{4}
$$
Indeed continue the balanced divisions down to singletons for purposes of counting. The sum of $pq$ at all binary divisions counts pairs of leaves by their first separating division. At a division of size $d=p+q\ge4$ the loss from this product to the term in (3) is $(d-1)+(d-3)$. For divisions of size two or three the entire product is $d-1$. At each depth $j$ the balanced sizes differ by at most one, allowing zeros beyond the last complete level. Consequently the sum of $(d-u)_+$ there is $(N-u2^j)_+$, for $u=1,3$. Summing these two geometric losses gives (4).

Take $K=\lceil\log_2 n\rceil$ and $N=n-K-1$ for large $n$. Then $K\ge b$, and (3)–(4) give $I(n)\ge n^2/2-2n\log_2 n-O(n)$. For finite $n$ one may maximize (3) over the integer choices of $K$, truncating the hierarchy at $K$ levels if needed.

## 4. A minimal definitive family using the same grids

For a list $L$ of distinct leaves let $T(L)$ denote the unrooted caterpillar in that order. The quartet displayed on any four leaves is the earlier two against the later two. Use the unique tree, including an edge for a two-leaf list, when the list has two or three leaves.

Suppose two disjoint lists $P,Q$, of lengths $p,q\ge2$, have minimal definitive sets for their respective caterpillars. Write
$$
 P=x_1\cdots x_a z=Xz,\qquad Q=w y_1\cdots y_b=wY,
 \qquad a=p-1,\quad b=q-1 .
$$
Our parent list is
$$
 L=X w z Y.
$$
Thus to work recursively from a given order $L$, take its two middle entries at positions $p,p+1$ as $w,z$ respectively. Retain both child sets. Add the following $(p-1)(q-1)$ quartets.

* Take the grid of every consecutive pair of $P$ against every consecutive pair of $Q$.
* Replace the single quartet $x_a z\mid w y_1$ by $x_1 w\mid z y_b$.

Call the replacement the special quartet and the other new ones ordinary grid quartets. Each new quartet has two leaves in each child, so there are no duplications. The caterpillar $T(L)$ displays both child sets by restriction. It displays every ordinary grid quartet and the special quartet in its stated order.

### Why the tree is unique

In any display write $[S]$ for the minimal subtree spanning the leaves of $S$, taking the single leaf for a singleton. For an ordered set of at least two leaves this is the union of the paths between consecutive leaves, since that union is connected and spans the set.

All consecutive pairs within $X$ occur against all consecutive pairs of $Q$. Likewise all pairs within $Y$ that are consecutive occur against all consecutive pairs of $P$. Thus
$$
 [X]\cap[wY]=\varnothing,\qquad [Y]\cap[Xz]=\varnothing .
$$
When $X$ or $Y$ is a singleton its disjointness follows because the singleton is a leaf.

Direct the path from $x_1$ to $y_b$. It meets $[X]$ in an initial segment ending at $u$ and $[Y]$ in a terminal segment starting at $v$. The projection of a leaf onto this path is its attachment vertex. The projection of $w$ comes strictly after $u$, since the path from $w$ to $y_b$ avoids $[X]$. The projection of $z$ comes strictly before $v$, since the path from $x_1$ to $z$ avoids $[Y]$. The special quartet $x_1 w\mid z y_b$ puts the projection of $w$ strictly before that of $z$. Hence the order along the path is
$$
 u,\quad \operatorname{proj}(w),\quad \operatorname{proj}(z),\quad v ,
$$
with all four positions distinct.

No other leaves can branch off the open segment from $u$ to $v$. Every leaf of $X$ projects at or before $u$, and every leaf of $Y$ at or after $v$. In a binary tree this gives exactly two internal vertices strictly between $u,v$, carrying $w,z$ respectively. The two end branches have leaf sets exactly $X,Y$. The restriction to $Xz$ fixes the rooted branch on $X$ since $z$ records its attachment edge. The restriction to $wY$ similarly fixes the rooted branch on $Y$. The children are definitive, so the whole tree is exactly $T(L)$.

### Why every quartet is indispensable

**Special quartet.** Revert to the unswapped order $P Q=X z w Y$. This displays the child sets and the entire original grid. Its quartet on $x_1,w,z,y_b$ differs from the special one.

**An ordinary grid quartet.** Use the crossed arrangement in Section 1 on $P=P_0P_1$ and $Q=Q_0Q_1$ at the indicated pairs. All other ordinary grid cells and both child sets hold. The special quartet holds since $x_1,w$ are in the initial chunks and $z,y_b$ in the final chunks. The missing cell fails.

**A child quartet.** For a deletion from the $P$ child take its alternate binary tree displaying all its remaining quartets. At the edge leading to leaf $z$ attach the middle path with leaves $w,z$ in that order and the rooted $Y$ branch of the parent. More explicitly, replace the $z$ leaf by two successive internal vertices bearing $w,z$ respectively and attach the original $Y$ branch at the second. Restriction to $P$ gives back the alternate tree. The two full end branches $X,Y$ and the ordered middle leaves guarantee every new quartet, and restriction to $Q$ recovers its prescribed child. The same construction from the other end handles a deletion from $Q$.

This proves minimal definitiveness for the parent. It also gives an explicit tree witnessing every single deletion.

### Size

For any choice $p+q=n$, $p,q\ge2$, the construction has size
$$
 D(n)=D(p)+D(q)+(p-1)(q-1)
$$
when the children have sizes $D(p),D(q)$. Start from the empty defining sets on two and three leaves. Taking $p=\lfloor n/2\rfloor$ and $q=\lceil n/2\rceil$ gives the claimed formula. Indeed $E(n)=\binom n2-D(n)$ satisfies
$$
 E(n)=E(p)+E(q)+n-1.
$$
The recurrence extends to singletons for the size computation by $E(1)=0$, with $E(2)=1,E(3)=3$. In the balanced binary division tree on $n$ singletons the sum of all internal subtree sizes equals the sum of leaf depths. There are $2^h-n$ leaves at depth $h-1$ and the rest at depth $h$, with $h=\lceil\log_2 n\rceil$. There are $n-1$ internal nodes. Hence $E(n)=nh-2^h+1$.

Balanced divisions minimize this loss among all such binary recursions. If a deepest sibling pair has depth at least two more than a shallowest leaf, exchange that leaf and the parent of the pair, decreasing the sum of depths. At a minimum all depths differ by at most one, giving the same formula.

## 5. An interval of cardinalities on a fixed caterpillar

**Corollary.** For every fixed caterpillar on $n\ge4$ leaves and every integer
$$
 n-3\le s\le D(n),
$$
there is an inclusion-minimal definitive set of exactly $s$ quartets for that tree.

The lower endpoint is necessary for any binary tree. At each internal edge consider the four incident branches other than the edge itself. A defining set must have a quartet with one leaf in each of those four branches. Otherwise swapping two branches across that edge changes the tree and preserves every listed quartet. One quartet can serve only one edge this way, since the two paths joining its prescribed pairs must be at distance exactly one and that edge is unique. A binary unrooted tree has $n-3$ internal edges.

Write $c(t)=\max(0,t-3)$ and put $D(2)=D(3)=0$. We prove the interval claim by induction for all prescribed orders. The two- and three-leaf starting cases are immediate. To insert a new first leaf $x$ next to the previous first leaf $y$, take the child's defining set and add $xy\mid ab$, where $a$ is the child's second leaf and $b$ its last. The path between $a,b$ contains the neighbor of $y$ in the child, forcing $x$ to attach on the pendant edge of $y$. Every alternate child tree for a deletion extends by making $x,y$ siblings. Conversely the new quartet is indispensable since without it $x$ can attach elsewhere. This gives every size from $n-3$ through $D(n-1)+1$.

The grid construction works with either child set at any available size. For each $2\le p\le\lfloor n/2\rfloor$, $q=n-p$, it gives every integer from
$$
 L_p=(p-1)(q-1)+c(p)+c(q)
 \quad\text{through}\quad
 U_p=(p-1)(q-1)+D(p)+D(q).
$$
For $t\ge3$ one has $D(t)\ge2t-8$. This follows directly for $t=3,4,5,6$ and then from $D(t)-D(t-1)=t-1-\lceil\log_2 t\rceil\ge2$. For $n\ge5$ we have $L_2=2n-8\le D(n-1)+2$. For consecutive indices with $p=2$, the difference $L_{p+1}-L_p$ is $q-4$. For $p\ge3$ it is $q-p-1\le q-4$. In either case
$$
 U_p-L_p\ge D(q)-c(q)\ge q-5 ,
$$
so $L_{p+1}\le U_p+1$. The balanced final index attains $D(n)$. The case $n=4$ is already covered by leaf insertion. This proves the interval claim.

## 6. A matching leading constant

First, a cut-indicator argument gives
$$
 M(n)\le \binom{n-2}{2}.
$$
It works more generally for any compatible family in which deletion of each quartet permits a binary display failing that quartet.

Choose a reference leaf $r$ and set $z_r=0$. A cut is encoded by the indicator vector $z$ of its side missing $r$. To the quartet $ab\mid cd$ associate the polynomial over $\mathbb F_2$
$$
 f_{ab\mid cd}(z)=(z_a+z_b)(z_c+z_d).
$$
It is a linear combination of the $\binom{n-1}{2}$ squarefree quadratic monomials on the other leaves. It evaluates to one exactly when both pairs cross the cut. For each deleted quartet take an edge of its alternate tree witnessing a different resolution on its four leaves. Its indicator gives one on that quartet's polynomial and zero on every other polynomial, as no edge of a display can cross both pairs of a displayed quartet. These evaluations prove linear independence.

All the polynomials vanish at every cut of a fixed common binary display. Root its nonreference part at the neighbor of $r$. Each of its $n-2$ internal vertices $u$, including the root, gives the indicator of the clade below it. For the root this is the cut at $r$. Evaluations there are independent linear functionals on the quadratic space. Indeed choose leaves $i_u,j_u$ from the two child branches of $u$. The monomial $z_{i_u}z_{j_u}$ evaluates to one on the clade at $v$ exactly when $v$ is an ancestor of $u$, allowing equality. The resulting matrix is triangular with diagonal ones in ancestor order. Thus the space available to the quartet polynomials has dimension at most $\binom{n-1}{2}-(n-2)=\binom{n-2}{2}$.

Combining the bounds,
$$
 0\le \binom{n-2}{2}-M(n)\le nh-2^h-2n+4.
$$
In particular $M(n)/\binom{n-2}{2}\to1$.

The same argument gives $I(n)\le\binom{n-2}{2}+1$. Remove a single quartet $q_*$ from a minimally incompatible family. The remaining family has a binary display. For any other member $q$, a display omitting only $q$ must fail $q$, and witnesses irredundancy of $q$ in that compatible family. The same rank bound applies.

To sharpen both upper bounds by $n-4$, the [simultaneous display argument](Quartet-upper.md) also uses cuts of the private trees. It counts the extra independent constraints arising from changes to the shared splits of the displays.

## 7. Optimizing the incompatible construction and filling the interval

For any $n\ge4$ write
$$
 L(n)=\max_{1\le K\le n-3}\bigl(1+K(N-1)+F(N)\bigr),
 \qquad N=n-K-1 ,
$$
where $F$ is given by (4). The following two conclusions hold.

1. This maximum is attained by the construction in Section 2. In fact no hierarchy in that construction has a larger size on $n$ leaves.
2. Every size from $n-2$ through $L(n)$ is attainable by a minimally incompatible family using all $n$ leaves. If unused leaves are allowed, every size from two through $L(n)$ is attainable.

### The optimizing level count

Put $a(N)=\lceil\log_2 N\rceil$ and $b(N)=\max(0,\lceil\log_2(N/3)\rceil)$. Taking $F(1)=0$, direct subtraction in (4) gives
$$
 F(N)-F(N-1)=N-1-a(N)-b(N).
$$
This also follows by subtracting consecutive layer sums of $(N-u2^j)_+$ for $u=1,3$ in Section 3. Thus increasing $K$ by one at fixed $n$ changes the expression being maximized by
$$
 a(N)+b(N)-K-1.
$$
This difference decreases. The first $K\ge1$ with $K+1\ge a(N)+b(N)$ attains the maximum. In particular $K\ge b(N)$ since $a(N)\ge1$, so the balanced construction realizes it.

For the upper bound within this construction, $F$ is superadditive. Indeed its differences are nonnegative and nondecreasing since $a,b$ never jump at the same integer. For any split into $p,q\ge2$ we have
$$
 (p-2)(q-2)+F(p)+F(q)\le F(p+q).
$$
To see this take the given split followed by balanced divisions in each child, continuing down to singletons. As in (4) the total loss from $\binom{p+q}2$ is the sum of $(d-1)_++(d-3)_+$ over the node sizes $d$. At each depth $j$ this loss is at least $(p+q-2^j)_++(p+q-3\cdot2^j)_+$, since there are at most $2^j$ pieces and we may carry any singleton forward without cost. Balanced divisions minimize all these lower bounds simultaneously. This proves the inequality. Apply it recursively below each maximal active node and use superadditivity for disjoint maximal intervals. The extras in (3) total at most $F(N)$.

### All intermediate gains

For fixed $N$ and $K\ge b(N)$, we can realize every extra term from zero to $F(N)$ in (3). Only one top active interval is needed, possibly shorter than the entire list. Apply the same option recursively inside its two children. Carrying over an arrangement on $N-1$ leaves and leaving the last leaf outside its active intervals preserves the gain. A balanced top split on all $N$ leaves into $p,q$ realizes the interval
$$
 [(p-2)(q-2),F(N)]
$$
by induction on both children. The budget of levels suffices since $b(p),b(q)\le b(N)-1$ for $N\ge4$.

For $N\le5$ the gain is zero. The table gives the extra top splits needed through $N=14$, covering all gains after $F(N-1)$ together with the inherited interval. For a child of size at most eight its full gain interval can be realized in a single level, as shown by the first three rows.

| $N$ | Additional top splits on all $N$ leaves | $F(N)$ |
|---:|:---|---:|
| 6 | $3+3$ | 1 |
| 7 | $3+4$ | 2 |
| 8 | $3+5,\ 4+4$ | 4 |
| 9 | $3+6,\ 4+5$ | 6 |
| 10 | $3+7,\ 4+6$ | 9 |
| 11 | $4+7,\ 5+6$ | 13 |
| 12 | $4+8,\ 6+6$ | 18 |
| 13 | $5+8,\ 6+7$ | 23 |
| 14 | $6+8$ | 29 |

For $N\ge15$ the balanced split is enough, since
$$
 F(N-1)+1\ \ge\ \left\lfloor (N-4)^2/4\right\rfloor .
$$
Equality holds at $N=15$. The increase of the right side from $N$ to $N+1$ equals $\lfloor(N-3)/2\rfloor$. The left side increases by $N-1-a(N)-b(N)$, at least this much since $a(N)+b(N)\le\lfloor N/2\rfloor+1$. For the latter bound use $a(N)\le\lfloor N/4\rfloor+1$ and $b(N)\le\lfloor N/4\rfloor$, immediate for $15\le N\le18$ and then by increasing $N$ by four at a time. This proves the gain assertion.

### Passing from $n-1$ to $n$ leaves

Any minimally incompatible family can be extended by one leaf and one quartet. Replace $ab\mid cd$ by $ax\mid cd$ and $xb\mid cd$ with $x$ fresh. The two new requirements imply the old one, since the path from $a$ to $b$ lies in the union of the paths from $a,b$ to $x$. To display a deletion elsewhere, place $x$ next to $a$ in the old deletion tree. To display a deletion of one of the two new labels, take the old tree omitting $ab\mid cd$ and attach $x$ as sibling of its partner in the surviving new label. All old leaves remain used.

Starting with the two conflicting quartets on four leaves, induction thus supplies every size from $n-2$ through $L(n-1)+1$. For the small cases the following intervals from (3) fill the rest. Each row takes all indicated $K$ and uses the gain assertion.

| $n$ | $K$ values | Union of resulting intervals |
|---:|:---|:---|
| 5 | 1 | 3 |
| 6 | 2 | 5 |
| 7 | 2 | 7 |
| 8 | 2–3 | 9–10 |
| 9 | 2–3 | 11–13 |
| 10 | 2–3 | 13–17 |
| 11 | 2–4 | 15–22 |
| 12 | 2–4 | 17–27 |
| 13 | 2–4 | 19–33 |
| 14 | 2–5 | 21–40 |
| 15 | 2–5 | 23–47 |

For $n\ge16$, choose the first optimizing $K$ given above. Then $N\ge10$. Otherwise $K\le5$ by the strict inequality $K<a(N+1)+b(N+1)$ when $K>1$, giving $n\le15$. In general $K-1\le a(N)+b(N)$ by that same inequality. For $N\ge10$,
$$
 F(N-1)\ge N-4\ge a(N)+b(N).
$$
These hold at $N=10$ and follow thereafter from the difference formula. We can thus use
$$
 L(n-1)\ge 1+K(N-2)+F(N-1)\ \ge\ K(N-1).
$$
Consequently the new interval $[1+K(N-1),L(n)]$ meets the inherited interval. All leaves are used in (3). To permit smaller sizes on the specified leaf set, attach unused leaves arbitrarily, which does not affect compatibility of any sublist. This proves the claims.

## 8. Finite checks

The standard-library scripts [definitive.py](definitive.py) and [incompatible.py](incompatible.py) construct a separate deletion tree for each quartet and check edge separations directly. Independently, a dynamic program counts all unrooted binary trees displaying the full family or failing only one specified quartet. Root at one leaf and divide each remaining clade into two unordered nonempty children in all possible ways. Take the union of the two child failure sets and the quartets with both pairs crossing the current edge. Once two quartets fail, no extension of that state can contribute. All trees occur exactly once before this pruning.

For every $4\le n\le20$ the definitive full-display count was one and the incompatible full-display count zero. Every prescribed deletion had a witness. The [definitive counts](definitive-results.csv) and [incompatible counts](incompatible-results.csv) record the results. Both direct and counting checks also passed for every size in the claimed intervals through $n=14$ for definitive families and through $n=15$ for incompatible ones.

The [additional checks](audit_quartets.py) compare the formulae with direct split-product recurrences for every $n\le10^6$ in their ranges, independently calculate the maximizing level count, and test every explicit deletion tree by simultaneous cut indicators at eleven selected larger sizes through $n=128$. For each incompatible family at the latter sizes the script also derives the two-color contradiction from the actual rows by recognizing complete consecutive-pair rectangles. The [transcript](quartet-audit.txt) includes 10,000 randomized checks of the projection lemma used in [the stronger upper bound](Quartet-upper.md). None of the general proofs depends on these computations.

## 9. Exact maxima for restricted supports

If every quartet uses two consecutive pairs in a common ordering of the leaves, the [exact two-step path argument](Consecutive-exact.md) shows that the maximum size of an irredundant family is exactly $D(n)$. The unswapped balanced recursive grids attain this maximum. The [tree-support argument](Forest-exact.md) gives the same upper bound whenever the graph of prescribed pairs is a forest. The definitive construction in Section 4 changes the child orders and replaces one cell at each division, so it need not satisfy the hypothesis.

In the cyclically consecutive class, [minimal blockers of triangulations](Polygon-saturation.md) describe minimally incompatible families. The [weighted recursions](Cyclic-templates.md) with the [polygon conversion](../post-pair/Cyclic-frames.md) improve the coefficient of the logarithmic deficit for incompatible families.
