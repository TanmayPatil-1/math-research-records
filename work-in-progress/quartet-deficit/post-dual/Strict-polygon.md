# Strict improvement of the two entropy bounds

> **Working draft · 29 December 2026.** This argument is awaiting review. See the [scope and open questions](../README.md) before using it.

The two covering arguments of [the polygon note](Polygon-saturation.md) give a coefficient $1+c$, where $c$ is determined by
$$
 E(1,c)=1,\qquad
 E(a,b)=(a+b)\log_2(a+b)-a\log_2a-b\log_2b .
$$
As usual $0\log 0=0$. This note proves that the two estimates cannot both be asymptotically tight. The argument gives a strict inequality without claiming a numerically substantial gap. It uses a continuous area count to force local structure whenever the forward bound is nearly tight.

**Theorem.** There is an absolute $\varepsilon>0$ such that the total incidence count in every cyclic two-hop input on $n\ge2$ active vertices is at least
$$
 (1+c+\varepsilon)n\log_2 n .
$$
Consequently the leading coefficient for saturation by polygon triangulations is strictly greater than $1+c=1.2938153733\ldots$.

Here a cyclic two-hop input has active vertices and hubs in cyclic order, with oriented active-hub incidences. Each incidence has at most one direction. Every ordered pair of distinct active vertices $x,y$ must have a witness, a hub $h$ in the open clockwise arc from $x$ to $y$ with $x\to h\to y$.

## 1. Two covers in a linear order

Cut the circle and order the active vertices $1,\ldots,n$. At each hub $h$, write $s_h$ for the number of vertices preceding it. Partition its neighbors into the following four sets.

| Set | Position relative to $h$ | Direction |
|---|---|---|
| $X_h$ | left | sends to $h$ |
| $Y_h$ | right | receives from $h$ |
| $A_h$ | left | receives from $h$ |
| $B_h$ | right | sends to $h$ |

The forward rectangles $X_h\times Y_h$ cover every pair $i<j$. The reverse rectangles with sides $(X_h,A_h)$ and $(Y_h,B_h)$ also cover all unordered pairs, since the witness for $j\to i$ lies either after $j$ or before $i$. Put
$$
 S=\sum_h(|X_h|+|Y_h|),\quad
 L=\sum_h(|A_h|+|B_h|),\quad N=n\log_2 n .
$$

A collection of rectangles with disjoint sides covering the complete graph on $m$ vertices has $\sum E(a_i,b_i)\ge m\log_2m$, where $a_i,b_i$ are the side sizes. Indeed independently retain only the first side with probability $a_i/(a_i+b_i)$ and otherwise only the second, leaving vertices outside the rectangle alone. At most one vertex survives all steps. The arithmetic-geometric mean inequality applied to the survival probabilities proves the bound, after discarding empty rectangles. Concavity and homogeneity of $E$ give
$$
 S\ge N,\qquad E(S,L)\ge N .
$$
For fixed total $S+L$, the latter expression increases as the smaller of $S,L$ increases up to half the total. Thus $S+L\ge(1+c)N$, with simultaneous equality requiring $S=N$ and $L=cN$.

Suppose a sequence of inputs with $n\to\infty$ has $(S+L)/N\to 1+c$. By continuity and strict monotonicity under the stated conditions,
$$
 S=(1+o(1))N,\qquad L=(c+o(1))N.                         \tag{1}
$$
We derive a contradiction. This suffices for the theorem on all $n$, since any one input can be iterated by replacement. Replacing each active vertex by a consecutive copy of a second input and inheriting all its external incidences produces another input. A fixed input of size $n$ and total charge $D$ gives, on the $k$th power, $n^k$ active vertices and total charge $k n^{k-1}D$. Thus small inputs can also be made arbitrarily large with unchanged normalized charge.

## 2. The forward rectangles almost tile the upper triangle by squares

Represent active vertex $i$ by the interval $(i-1,i)$ on the real line, and a set of active vertices by the union of their intervals. All areas in the upper half-plane $u<v$ are measured using
$$
 d\mu(u,v)=\frac{du\,dv}{(v-u)\ln 2}.
$$
Two adjacent intervals of lengths $a,b$ in increasing order have product area $E(a,b)$ by integration. In particular the total area of $D$, the ordered pairs of points in different unit intervals of the active list, is exactly $N$. This follows by adding one unit at a time and summing $E(j,1)$ for $1\le j<n$.

For each hub let $R_h=X_h\times Y_h$ as a product of unions of intervals. Its area is at most $E(|X_h|,|Y_h|)$ by moving both sets as close to $s_h$ as possible, and hence is at most $2r_h$ where $r_h=(|X_h|+|Y_h|)/2$. Omit hubs with $r_h=0$ from the geometric argument. Put
$$
 Q_h=(s_h-r_h,s_h)\times(s_h,s_h+r_h).
$$
These ideal squares can protrude outside $[0,n]^2$. We claim
$$
 \sum_h\mu(R_h\mathbin{\triangle}Q_h)=o(N),
 \qquad
 \sum_h\left(\left|X_h\mathbin{\triangle}(s_h-r_h,s_h)\right|
       +\left|Y_h\mathbin{\triangle}(s_h,s_h+r_h)\right|\right)=o(N).    \tag{2}
$$
Vertical bars on subsets of the line denote length.

To verify this, note that $\sum_h(2r_h-\mu(R_h))\le S-N=o(N)$ because the actual rectangles cover $D$. For a rectangle with $\mu(R_h)/(2r_h)$ tending to one, rescale its radius to one and move its center to zero. Both side lengths must tend to one by strict equality in the binary entropy bound. If on the left a length $\eta>0$ was missing from the interval of the correct length next to zero, filling that hole from the displaced mass would increase its area by a positive amount bounded below in terms of $\eta$. For precision one can first replace the right side by the whole adjacent interval of its own length. The left-side density at distance $z>0$ is then $\log_2(1+b/z)$ with $b$ the right length. If the left length is $a$, the least gain from filling the missing length $\eta$ is the integral of that density on $(a-\eta,a)$ minus the integral on $(a,a+\eta)$. This is positive uniformly for $a,b$ near one and fixed $0<\eta<1$. Interchanging the sides proves the analogous assertion on the right. Thus the line differences divided by $r_h$ tend to zero. The corresponding area differences divided by $r_h$ tend to zero as well, since a displaced length $z$ facing a set of length $b$ has area at most $E(z,b)$. Summing, using $\sum 2r_h=S$ and discarding the negligible total radius of rectangles whose relative deficits exceed any fixed threshold, proves (2).

Let $m(u,v)$ be the number of ideal squares containing the point. It now follows that
$$
 \int |m-\mathbf 1_D|\,d\mu=o(N),\qquad
 \sum_h\mu\{(u,v)\in Q_h:m(u,v)\ge 2\}=o(N).                    \tag{3}
$$
For the first formula the original multiplicities have excess integral at most $S-N$. For the second use $m\le 2(m-1)$ where $m\ge2$.

## 3. Local rigidity of the squares

We give the details because no global hierarchy of the hubs is assumed. Statements below concerning all but negligible hubs mean all but total radius $o(N)$. Fix a small constant $\delta\in(0,10^{-4})$. Constants implicit in $o(N)$ may depend on it.

Call a square regular at this stage if its overlap area in (3) is at most $\delta^3 r_h$. All but negligible hubs are regular. Two regular squares of comparable radii have separated centers. In particular, among radii in $[R,2R)$ the centers are separated by at least $R/2$. Otherwise the common rectangle has both side lengths at least $R/2$ and the density there is at least $1/(4R\ln 2)$, a contradiction. Consequently we may discard regular squares of bounded radius and those with centers within $4r_h$ of either end of $[0,n]$. The former have total radius $O_\delta(n)$ for any fixed upper cutoff by the separation in each of finitely many dyadic classes, recalling $r_h\ge1/2$. The latter have only $O(1)$ centers at each scale, also giving $O(n)$ total radius.

Consider a remaining regular square, writing $s,r$ for its center and radius. Around its corner $(s-r,s+r)$ take the test box in which both coordinates are within $10\delta r$ of their respective corner coordinates. Require that the integral of $|m-\mathbf 1_D|$ on this box be at most $\delta^3 r$. All but negligible hubs satisfy this. Indeed the difference $v-u$ throughout the box is between $(2-20\delta)r$ and $(2+20\delta)r$, so only a bounded number of dyadic scales can contribute at a point. Within one scale center separation gives bounded overlap of the boxes. Apply (3). With the lower cutoff on $r$ chosen large enough the box is contained in $D$ up to null sets.

For such a square there are hubs to the left and right with centers respectively within $\delta r$ of $s-r$ and $s+r$ and radii at least $(2-3\delta)r$. To see the left one, take a covered point in
$$
 (s-r-\delta r,s-r)\times(s+r-2\delta r,s+r-\delta r).
$$
There is a covered point since this rectangle has area at least $\delta^2 r/(3\ln 2)$. A square covering it has center between the two coordinates. If its center were to the right of $s-r+\delta r$, its intersection with the original square would have both side lengths at least $\delta r$, contradicting regularity. Its radius is at least $(2-3\delta)r$ as claimed. The other side follows by reflection.

At least one of the two new radii is at most $(2+5\delta)r$. Otherwise the two squares overlap throughout
$$
 (s-r-3\delta r,s-r-2\delta r)\times
 (s+r+2\delta r,s+r+3\delta r),
$$
contradicting the test-box bound. Choose either qualifying square as a parent. Thus the whole interval $(s-r,s+r)$ agrees up to $O(\delta r)$ in symmetric difference with one half of its parent's interval. By discarding a further negligible set, we can assume that each retained hub has a parent and grandparent satisfying the same regularity and test-box conditions. Indeed any one parent can be chosen by only a bounded number of regular children, all at comparable radii about half its radius and within a bounded multiple of that radius, by the center separation. Apply this argument twice.

We will use one further separation property. Place the radii in bins $[2^{k+\theta},2^{k+1+\theta})$ for an offset $0\le\theta<1$. Retain only radii whose logarithms have distance at least $20\delta$ from the bin boundaries. Then the intervals of any two eligible regular hubs satisfying the test-box bound in one bin are disjoint after reducing their radii by the factor $1-10\delta$.

Indeed let their radii be $r\le R$ and the distance of their centers be $d$. The bin margins imply $R\le(2-10\delta)r$. Regularity of the smaller square implies $d\ge(1-\delta)r$, since otherwise their common rectangle has both side lengths at least $\delta r$. Take the neighbor of the smaller square toward the larger, with center at distance within $\delta r$ of $r$ and radius at least $(2-3\delta)r$. It is distinct from the larger square. If $d<(1-10\delta)(r+R)$ the neighbor and the larger square have centers at distance at most $R-2\delta r$. Since the neighbor has radius at least $R$, both overlap lengths are at least $2\delta r$. This contradicts regularity of the larger square. Finally, a parent and its child that both pass the bin margins belong to distinct bins because their radius ratio is within $5\delta$ of two.

## 4. Coloring by three local scales

For every hub satisfying the regularity and test-box conditions and the fixed radius and boundary cutoffs, include its trimmed interval in its bin provided it passes the bin margins. There is a choice of $\theta$ for which all but $O(\delta N)+o(N)$ total radius of hubs have themselves, their parent and their grandparent included. To see this, choose the offset uniformly. For each of the three radii the margin failure probability is $40\delta$. The union bound and the preceding negligible exclusions suffice. Fix such an offset. There are at most $\log_2 n+O(1)$ occupied bins.

For each bin assign one bit to every active vertex. For a hub included in that bin, assign an independent fair bit to all vertices whose unit intervals lie wholly in the left trimmed half. Assign the opposite bit to vertices wholly in the right trimmed half. By the separation property this is consistent. Assign independent fair bits to all unassigned vertices in that bin. All choices in different bins are independent. Select each bin independently with probability $p$, to be fixed below. A vertex's color is the vector of its assigned bits in the selected bins.

Consider one reverse rectangle $(X_h,A_h)$ or $(Y_h,B_h)$. Write $X,A$ for its first and second sides here. We first trim the sides for the analysis. None of these trimmings affects the color assignment.

* If the three hubs are unavailable, set both trimmed sides empty and charge the entire first side to the exceptional first-side count.
* Otherwise trim the first side to vertices lying wholly in the corresponding trimmed half of $h$ and the two prescribed trimmed halves of its parent and grandparent. The latter are the halves containing the preceding intervals up to $O(\delta r_h)$ in symmetric difference. Thus all retained vertices of the first side have the same bit in each of these three bins.
* Trim the second side to vertices wholly outside the untrimmed interval of $h$. The lost part is bounded by the first-side line discrepancy in (2) plus two, since the second side is on the same side of $h$ as $X$ and disjoint from it. For the parent require each remaining second-side vertex to be wholly in the opposite trimmed half from the first side, or wholly outside the parent's untrimmed interval. The portion lost is $O(\delta r_h+1)$ by the interval agreement in Section 3. For vertices in the latter case require additionally that they lie wholly outside the grandparent's first-side trimmed half. This also loses only $O(\delta r_h+1)$ by the same agreement.

In total the exceptional first sides have size $O(\delta N)+o(N)$ and the exceptional second sides at the hubs where all three are available have size $O(\delta N)+o(N)$. Here we take the lower radius cutoff at least $1/\delta$ to absorb the rounding terms. These estimates use (2) and the absolute constants in the parent-child comparisons. When the first side has been discarded entirely we need no estimate for the second side.

For the two retained sides write $x,a$ for their sizes. For each of the three distinguished bins define $m_i$ to be the expected number of vertices of the second side whose bit differs from the common first-side bit. If either side is empty the entropy contribution is zero and requires no analysis. Every retained second-side vertex differs with probability $1/2$ at $h$, since it is outside that hub's interval. At the parent it either differs with certainty or lies outside the parent and differs with probability $1/2$. In the latter case it also differs with probability at least $1/2$ at the grandparent. This proves
$$
 m_1+m_2+m_3\ge 3a/2 .                                     \tag{4}
$$
No independence between different second-side vertices is needed.

## 5. Loss of reverse covering entropy

Let $H(X,A)$ denote the sum over color classes of $E$ applied to the two side sizes in that class. By concavity and homogeneity this is at most $E(|X|,|A|)$. Refining a coloring can only decrease this sum.

For the retained sides, condition on exactly one of the three distinguished bins being selected, say bin $i$. Dropping all other selected bins can only increase $H$. With only bin $i$ all first-side vertices share one color, so the expected value of $H$ is at most $E(x,a-m_i)$ by concavity. By (4) and concavity again the average of these three bounds is at most $E(x,a/2)$. The event just analyzed has total probability $\lambda=3p(1-p)^2$. Thus
$$
 \mathbb E H\ \le\ (1-\lambda)E(x,a)+\lambda E(x,a/2).         \tag{5}
$$

The discarded parts contribute at most $o_\delta(1)N+o(N)$ in total, where $o_\delta(1)$ tends to zero as $\delta\to0$. Indeed $E$ is subadditive in either variable separately, by concavity and vanishing at zero. Split off the exceptional first sides against the entire second sides. Next split off the exceptional second sides against the remaining first sides. By summing over colors and rectangles, these costs are at most
$$
 E(O(\delta N)+o(N),L)+E(S,O(\delta N)+o(N)).
$$
This tends to zero relative to $N$ in the indicated order of limits. This reasoning also handles a wholly discarded first side.

For any coloring, the reverse rectangles restricted to each class cover all pairs of that class. With $b$ selected bins there are at most $2^b$ classes, so the sum of their lower bounds $m\log_2m$ is at least $N-nb$. In expectation this is at least $(1-p)N-O(n)$. Summing (5) using superadditivity of $E$ in the pair of variables gives
$$
 (1-p)N-O(n)
 \ \le\ (1-\lambda)E(S,L)+\lambda E(S,L/2)+o_\delta(1)N+o(N).
$$
First let $n\to\infty$ and use (1). Then let $\delta$ decrease to zero. Since $E(1,c)=1$, the result is
$$
 3(1-p)^2 \big(1-E(1,c/2)\big)\le 1 .                       \tag{6}
$$
This is impossible. For example $c<0.3$ since $E(1,0.3)>1$, and $E(1,0.15)<0.65$. Taking $p=0.01$ already gives $3(1-p)^2(1-0.65)>1$. Both elementary logarithm comparisons follow by multiplying by $20$ and exponentiating in base two. This contradiction proves the theorem. $\square$

## 6. Application to polygon saturation

For clarity we recall the extraction argument for the polygon constant in [the cyclic polygon proof](../post-pair/Cyclic-frames.md). If $\sigma(n)>2n\log_2n$ the desired lower bound follows at once, decreasing $\varepsilon$ if necessary. Otherwise let $D=\lceil(\log_2 n)^2\rceil$ and set aside all vertices of degree greater than $D$. Only $O(n/\log n)$ vertices are set aside. On the other vertices join pairs that are adjacent or share a neighbor of degree at most $D$. The auxiliary maximum degree is at most $D^2$, so these vertices can be colored with at most $D^2+1$ colors. In each class use the set-aside vertices as hubs and orient usable edges as in [Lemma 1 of the polygon note](Polygon-saturation.md). Both witnesses of every pair are among those hubs. The theorem applies to every class of size at least two. Each usable edge is counted at most once. Convexity therefore gives
$$
 \sigma(n)\ge (1+c+\varepsilon)n\log_2 n-O(n\log\log n).
$$
The upper bound currently supplied by [the three-template construction](Cyclic-templates.md) has coefficient $1.6405414151$.


The [refined templates](Rational-template.md) improve the upper coefficient to $1.63811039925$.

For a stronger conclusion when the forward incidence count is asymptotically minimal, see [the weighted stability proof](Forward-stability.md). It gives $L\ge (3/2-o(1))n\log_2 n$ under this additional hypothesis.

By the linear remainder estimate in [Section 9 of the conversion proof](../post-pair/Cyclic-frames.md), the lower bound for the polygon can also be written as $\sigma(n)\ge (1+c+\varepsilon)n\log_2 n-O(n)$.
