# External comparisons without a mandatory cross grid

> **Working draft · 29 December 2026.** This argument is awaiting review. See the [scope and open questions](../README.md) before using it.

Use the notation of [Disjoint-arms.md](Disjoint-arms.md), but now no comparisons are mandatory. Within-arm comparisons are still between two steps. An external comparison has the form $e\mid xy$ for a step $e$ in an arm and two taxa $x,y$ outside that arm. Different external rows can be chosen arbitrarily. Let $g=t+b$ be the number of groups, one for each arm and each of the $b$ remaining singleton taxa.

The following cases still admit the exact upper bound (1) of Disjoint-arms.md.

* All cross comparisons of steps are **linearly implied** by the external comparisons, in the sense below. They need not occur literally.
* There are at most two arms, with **no other condition**. In particular $b$ is unrestricted.

For the first case the lower bound is the same complete-grid construction as before. The spectrum starts at $\sum_{i<j}m_i m_j$ since that many independent coordinates are implied. For the second case there are no mandatory tests and the spectrum starts at zero. The proof gives an explicit obstruction for more arms as well.

## 1. Coordinates

Use binary variables $X_e$ for the cut status of each step, and $Y_j$ for the side of a fixed representative taxon of each group $j$. These are independent coordinates on assignments of a bit to every taxon. The bit of a taxon is its group bit plus the $X$ variables on its path to the representative in the group's tree. On a cut the test $e\mid xy$ evaluates to $X_e$ times the bit difference of $x,y$. This is a sum of the following squarefree quadratic monomials.

* $X_e X_f$ for steps of different arms.
* $X_e Y_j$ for $j$ outside the arm of $e$.

Regard the tests as linear functionals in these monomial coordinates. They are linearly independent. For each test choose a binary private tree. On any edge cut along the nonempty intersection of the two paths of this test, its functional is one and every other test is zero. This intersection is a path of positive length because the tree is binary. On every other edge cut of this tree all the functionals vanish. Here only the external subfamily is used.

Let $K$ be the common kernel of the external functionals. Project $K$ onto the coordinates of the first type and denote its image by $D$, of dimension $\delta$. All cross comparisons are linearly implied precisely when $D=0$, since this says that every first-type coordinate vanishes on $K$, or equivalently belongs to the span of the tests.

For each step $e$ of arm $i$ take the graph $G_e$ on all outside taxa as before. Form $\bar G_e$ by contracting each outside group to one vertex and ignoring loops. Let $d_e$ be its number of components, including isolated vertices. The kernel of the projection $K\to D$ has dimension $\sum_e d_e$. Indeed when the first-type coordinates are zero, the remaining conditions simply say that in each row $e$ the coordinates at $j,k$ coincide for each edge $jk$ of $\bar G_e$. Thus the exact external count is
$$
 Q_{\rm ext}=\sum_{i<j}m_i m_j + M(g-1)-\sum_e d_e-\delta.             \tag{1}
$$

For two steps $e,f$ in distinct arms call them separated if some subset of groups contains the arm of $e$, misses that of $f$, and is constant, via its indicator, on each component of both $\bar G_e,\bar G_f$. If every such pair is separated, the odd subset argument of Disjoint-arms.md on the $g$ groups gives
$$
 \sum_e d_e\ge H(m_1,\ldots,m_t,0^b).                                \tag{2}
$$

## 2. A rank bound for unseparated pairs

Divide the arms arbitrarily into two classes $A,B$. Project $D$ further to the rectangle of coordinates $X_e X_f$ with $e$ in $A$, $f$ in $B$. Write $L$ for the projected space and $d=\dim L\le\delta$. For any split in a private tree write $u,v$ for its vectors of cut steps in the two classes. Its rectangle is $u\otimes v$.

**Lemma.** If $E$ is a set of steps in $A$ and $F$ a set of steps in $B$, with every pair in $E\times F$ unseparated, then
$$
 \min(|E|,|F|)\le d.                                               \tag{3}
$$

This uses the adjacent-edge argument of [Linear-gain.md](../post-dual/Linear-gain.md) with an adjustment giving one exceptional direction per lost dimension on each side.

Choose a basis of the span $L_0$ of all rank-one elements of $L$ from those elements. Include their first and second factors in spaces $U_0,V_0$ respectively, taking the spans. Their dimensions are each at most $r=\dim L_0$. Every rank-one element of $L$ has both factors in these spaces by taking its column and row spaces.

For each private tree let $P$ be the path that is the intersection for its omitted test. For two adjacent edges of $P$ take the sum
$$
 N=u\otimes v+u'\otimes v'\in L.
$$
It belongs to $L$ because both cuts evaluate to the same test vector. The third edge at their common vertex is off $P$. Its profiles are $u+u',v+v'$ by addition across the three branches of a trivalent vertex. Its rectangle is therefore in $L_0$, possibly zero.

Let $L_1$ be spanned by $L_0$ and all these sums $N$ over the chosen trees. Enlarge $U_0,V_0$ to $U_1,V_1$ by taking all the column and row spaces of the $N$. Then
$$
 \dim U_1,\dim V_1\le s:=\dim L_1\le d.
$$
Indeed for rank two the nonzero differences $u+u',v+v'$ already belong to $U_0,V_0$, so at most one new dimension is needed on each side. Rank at most one needs none. It suffices to do this on the sums extending the basis of $L_0$ to a basis of $L_1$.

If $u\notin U_1$ and $v\notin V_1$ at an edge of $P$, its rectangle is unchanged along the entire path $P$. Otherwise in the first nonzero difference of rank two both factors of the original edge would be in the respective enlarged spaces. In a nonzero difference of rank one at least one original factor would be there, since the two nonzero tensors then share one factor or the second tensor is zero. Thus the specific nonzero profiles $u,v$ themselves are constant along $P$.

At either end of $P$ the two remaining branches have rectangles in $L_0$. A branch with both profiles nonzero would have them in $U_0,V_0$, so the other branch would have both profiles outside $U_1,V_1$, impossible. Since the two branches sum to $u,v$, their profiles must be $(u,0)$ and $(0,v)$. Call these the $A$ and $B$ branches respectively.

The union $S$ of the leaf sets of the two $A$ branches, one at each end, is a union of groups. It contains each arm with an active step in $u$ and misses each with an active step in $v$. To see this, the two $A$ branch indicators restrict to the same step differences in each arm of $A$. If nonzero, they describe complementary subsets since the arm tree is connected and the branches are disjoint. If zero they are constant individually. On arms of $B$ the $A$ branches are always constant, and any arm active in $v$ lies within the two $B$ branches by the same argument.

Now $S$ separates every pair $e,f$ active in $u,v$ respectively. Both step paths traverse $P$ in full. Every partner of either step other than the omitted comparison has its endpoints in one component after removing $P$. For the omitted comparison itself, if its step is $e$ the partner endpoints must lie in the two $B$ branches, since the two paths have intersection exactly $P$ and $e$ runs from one $A$ branch to the other. The analogous statement holds for $f$. Thus $S$ respects every edge of both collapsed graphs.

Suppose for a contradiction $|E|,|F|>d$. Take the spaces of linear forms supported on $E,F$ and vanishing on $U_1,V_1$ respectively. Each has dimension at least $d+1-s$. Their tensor product annihilates $L_1$ and has dimension at least $(d+1-s)^2>d-s$. It therefore contains a nonzero form annihilating $L$. As a form on the full monomial space it annihilates $K$, hence is a nonzero linear combination of external tests. Choose a private tree for any test with coefficient one. This form evaluates to one on each edge of its path $P$. Thus $u,v$ are outside the enlarged spaces and meet $E,F$ respectively in their supports. The separation just proved contradicts the hypothesis. This proves (3).

## 3. Consequences

If $\delta=0$, apply (3) to singleton step sets from any two arms. Every cross pair is separated. Thus (2) and (1) give the desired bound.

For a single arm $d_e=1$ or larger if $b>0$, and $d_e=0$ if $b=0$, which suffices. For two arms and $b=0$, each $d_e=1$ and (1) already suffices. Suppose there are two arms and $b>0$, and let $E,F$ consist of the steps in the respective arms for which $d_e=1$. All these pairs are unseparated. Indeed a separating set must miss every group outside the first arm, but must contain every group outside the second, conflicting on any extra taxon. Consequently
$$
 \sum_e d_e+\delta\ge 2M-|E|-|F|+\min(|E|,|F|)
                  \ge M+\min(m_1,m_2)=H(m_1,m_2,0^b).
$$
The last equality follows by putting the heavier arm at depth one, the lighter at depth two and the extra leaves in the other subtree at depth two. Both arms cannot simultaneously have depth one.

Adding the within-arm bound from Disjoint-arms.md proves the assertions. For any number of arms (3) also bounds every complete bipartite subgraph of unseparated pairs across a split into classes. It does not yet prove the same full formula for more than two arms without a span condition.
