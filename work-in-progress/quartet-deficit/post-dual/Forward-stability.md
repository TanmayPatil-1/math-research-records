# The reverse cost when the forward count is asymptotically minimal

> **Working draft · 29 December 2026.** This argument is awaiting review. See the [scope and open questions](../README.md) before using it.

This strengthens the structural part of [the strict lower-bound proof](Strict-polygon.md). Use its notation for a cyclic two-hop input cut open to an ordered list of $n$ active vertices, $S$ increasing incidences and $L$ decreasing incidences. Write $N=n\log_2 n$.

**Theorem.** On any sequence with $n\to\infty$,
$$
 S=(1+o(1))N \quad\Longrightarrow\quad L\ge (3/2-o(1))N .
$$
Thus for any fixed $\gamma>0$, the bound $S+L\le(5/2-\gamma)N$ forces $S\ge(1+\eta)N$ for some $\eta=\eta(\gamma)>0$ and all sufficiently large $n$, for every choice of cut. In particular the entropy lower coefficient $1+c$ from [the polygon note](Polygon-saturation.md) cannot be approached.

The proof first removes reverse witnesses arising from a small exceptional set of incidences. This costs little entropy and leaves a weighted set of vertices. On most relevant intervals these weights are approximately uniform at the resolution needed to count crossing pairs. Each remaining decreasing incidence can serve at most one of the relevant splits, and reaches vertices in only one of a sequence of shrinking intervals on the opposite side. A weighted count gives the sharp coefficient $3/2$ for the reverse cost. Section 6 gives a matching construction.

## 1. A geometric consequence of forward near-equality

Use Sections 2–3 of [Strict-polygon.md](Strict-polygon.md). They need only $S=(1+o(1))N$, not the assumption about $L$. The active vertices are the successive open unit intervals. Write
$$
 I_h=(s_h-r_h,s_h+r_h)
$$
for the interval of the ideal forward square of hub $h$, where $r_h=(|X_h|+|Y_h|)/2$ and the hub follows vertex $s_h$.

Fix $0<\tau<1/100$ and put $C=10/\tau^2$. The following facts hold after discarding hubs of total radius $o(N)$, for this fixed $\tau$.

1. The retained radii are greater than $1/\tau$, the intervals lie inside $[0,n]$, and centers in the same dyadic radius range $[R,2R)$ are separated by at least $R/2$.
2. Suppose distinct retained hubs $h,g$ have radii $r\le R\le Cr$, and a point of $I_h\cap I_g$ is at distance at least $\tau r$ from the ends of both intervals. Then $R\ge 1.99r$ and the smaller interval lies in one half of the larger up to an error of length at most $\tau r/10$. In particular any point of the smaller interval at distance at least $\tau r$ from its ends lies strictly inside that half.

Here are details for the second statement. In the local rigidity argument take $\delta$ sufficiently small in terms of $\tau$. The proof at the end of Section 3 of that note shows that any two distinct regular hubs satisfying the test-box condition with radii in ratio at most $1.6$ have disjoint intervals after reducing both radii by a factor $1-10\delta$. This geometric assertion uses no bin choice. For each hub take a chain of $\lceil\log_2 C\rceil+3$ successive parents there, with the same conditions at every step. The chain length is fixed. The bounded number of possible children of one parent shows that only negligible total radius is discarded to ensure the chain exists. Parent radii have ratio $2+O(\delta)$ to their children, and the child interval agrees with one half of the parent up to error $O(\delta)$ times the parent radius.

On the chain starting at the smaller hub, including that hub, choose the interval whose radius is closest to $R$ on the logarithmic scale. Its radius is within a factor $1.6$ of $R$ for sufficiently small $\delta$. Each endpoint of the original interval lies at most $O_C(\delta r)$ outside the chosen interval, by summing the errors on the chain. The given point therefore lies in both the chosen interval and the larger original one, even after trimming both by the factor $1-10\delta$. They must be the same hub. Since the two original hubs are distinct, the larger one is a strict ancestor in this chain. This proves the lower bound on its radius. The ancestor comparisons also place the smaller interval in a single half of the larger up to $O_C(\delta r)$, which can be made smaller than $\tau r/10$ as asserted. No global choice of a binary tree is needed.

## 2. Keeping only regular reverse witnesses

We may assume $L\le 2N$, since a subsequence violating the conclusion would have this property. As in the previous proof, the reverse rectangles have sides $(X_h,A_h)$ and $(Y_h,B_h)$. Each first side consists of increasing incidences and each second side of decreasing ones. Each incidence belongs to exactly one such rectangle.

Discard all reverse rectangles of excluded hubs. For a retained hub $g$ restrict each first side to vertices whose unit intervals lie in its corresponding half of $I_g$, at distance at least $\tau r_g$ from both endpoints of that half. Restrict the second side to vertices wholly outside $I_g$. These restrictions discard at most $O(\tau N)+o(N)$ first-side incidences, by (2) of [Strict-polygon.md](Strict-polygon.md), the trimming and the radius cutoff. At retained hubs the discarded second-side incidences are also at most $O(\tau N)+o(N)$ in total. Indeed the second side is on the same side of $g$ as the first and is disjoint from the actual first side before trimming, so only the original discrepancy and rounding need be counted.

Cover the lost pairs by exceptional rectangles, first taking each discarded first side against the entire corresponding second side, then each discarded second side at retained hubs against the retained first side. Their summed binary entropy cost is
$$
 B \ \le\ E(O(\tau N)+o(N),L)+E(S,O(\tau N)+o(N))
       \ \le\ \eta(\tau)N+o(N),
$$
where $\eta(\tau)\to0$ as $\tau\to0$. All constants in the trimming counts are absolute. The negligible terms may depend on the fixed $\tau$.

For each nonempty exceptional rectangle with side sizes $a,b$, independently retain its first side with probability $a/(a+b)$ and its second side otherwise, leaving vertices outside that rectangle unchanged. Let $p_i>0$ be the probability that vertex $i$ survives all these deletions. Give it random weight $w_i=1/p_i$ if it survives and zero otherwise. Then
$$
 \mathbb E w_i=1,\qquad
 \mathbb E\sum_i w_i\log_2 w_i=\sum_i\log_2(1/p_i)=B .        \tag{1}
$$
Every pair of vertices of positive weight has a reverse witness in the retained rectangles. Indeed none of the exceptional rectangles can meet both surviving endpoints on opposite sides.

## 3. The weights are locally balanced on average

Extend the weights to a density $w$ constant on each of the unit intervals, zero outside $[0,n]$. Write $W(J)=\int_J w$. For each retained hub put
$$
 M_h=W(I_h),\qquad
 b_h=\sup_{J\subseteq I_h}
  \left|W(J)-\frac{|J|}{|I_h|}M_h\right|,
$$
where the supremum is over subintervals. Then
$$
 \mathbb E\sum_h b_h=o_\tau(1)N+o(N),                         \tag{2}
$$
where $o_\tau(1)$ goes to zero as $\tau\to0$.

We include a proof to account for potentially large inverse survival weights. Place the density on a circle of circumference $P$ a power of two between $16n$ and $32n$, with zero density on the rest. Use a dyadic partition tree with uniformly random shift. For each $I_h$ take the scale of dyadic cells of length $D$ satisfying $4|I_h|\le D<8|I_h|$. With probability at least $3/4$ a single such cell $Q$ contains $I_h$. At a given scale each $Q$ can be used by at most an absolute constant number of these intervals by center separation.

Fix a positive integer $k$. Partition $Q$ into $2^k$ equal descendant cells $U$ and put
$$
 \Delta_k(Q)=\sum_U W(U)\log_2\frac{2^k W(U)}{W(Q)}
$$
with value zero when $W(Q)=0$. The mass of any union of these cells differs from its proportional share of $W(Q)$ by at most $\sqrt{W(Q)\Delta_k(Q)}$. Indeed grouping the union and its complement cannot increase the relative entropy, by convexity of $x\log x$. The relative entropy of binary probabilities $p,q$ is at least $(p-q)^2$ in base two by its second derivative with respect to $p$. Comparing an arbitrary interval with its inner and outer dyadic approximations adds at most $2^{1-k}W(Q)$ to the bound. Apply this both to $J$ and to $I_h$. When $I_h\subseteq Q$,
$$
 b_h\le 2\sqrt{W(Q)\Delta_k(Q)}+2^{2-k}W(Q).                 \tag{3}
$$

The sum of $W(Q)$ over the scales in use is at most $(\log_2 n+O(1))W([0,n])$. The sum of $\Delta_k(Q)$ over those scales is at most
$$
 k\left(\int w\log_2 w-W([0,n])\log_2\frac{W([0,n])}{P}\right).
$$
To see this, expand each $\Delta_k$ into its $k$ consecutive levels of one-step entropy increments. Each level occurs at most $k$ times, and their total telescopes to at most the displayed relative entropy without the factor $k$, by convexity. By (1) and Jensen's inequality the expectation of the displayed quantity is at most $k(B+O(n))$.

Average (3) over shifts, counting only cells containing the interval on the right. The left side then counts each $b_h$ with probability at least $3/4$. Applying Cauchy–Schwarz to the sum and expectations gives
$$
 \mathbb E\sum_h b_h
 \le O\left(\sqrt{kN(B+n)}+2^{-k}N\right).
$$
For fixed $k$ take the upper limit as $n\to\infty$ after division by $N$, then let $\tau\to0$, and finally $k\to\infty$. This proves (2).

## 4. A decreasing incidence pays at only one split

For each retained hub $h$, consider all pairs between its two half-intervals, using only vertices whose entire unit intervals lie at distance at least $\tau r_h$ from the ends of their corresponding halves. We call these two trimmed sets its two sides for this section. They need not be actual neighbors of $h$. Every such pair of positive weights has some retained reverse witness by Section 2. That witness uses a decreasing incidence at one endpoint $x$ and an increasing incidence at the other endpoint $y$, both at the same hub $g$. We may identify a vertex with the center of its unit interval when discussing distances. By construction $x$ is outside $I_g$, and $y$ lies in a trimmed half of $I_g$.

First, the distance between $x,y$ is at least $\tau r_g$ and at most $2r_h$, so $r_g\le 2r_h/\tau$. If $r_g<\tau r_h/4$, all eligible $y$ lie in an interval of length at most $\tau r_h/4$. Otherwise the two radii are comparable within the factor $C$ of Section 1. The point $y$ lies in both intervals with the required margins. We cannot have $g=h$, since $x$ is outside $I_g$. Nor can $I_h$ be the smaller interval, since both $x,y$ would then be inside the same half of $I_g$. Thus $g$ is a strict descendant of $h$ in the local comparison, and the opposite endpoint lies in a prescribed half of $I_g$ of length
$$
 r_g\le r_h/(2-O(\delta)).
$$
The ancestor chain also places this half at a definite position among the dyadic subintervals of $I_h$, up to the geometric errors of Section 1. These bounds apply to whole unit intervals as well as their centers.

Second, the same decreasing incidence $(g,x)$ cannot be used at two distinct retained hubs $h,h'$. Suppose it could, using opposite endpoints $y,y'$ respectively, with $r_h\le r_{h'}$. Both $y,y'$ are in the same prescribed half of $I_g$. Therefore
$$
 2\tau r_{h'}\le |x-y'|\le |x-y|+|y-y'|
                      \le 2r_h+r_g\le (2+2/\tau)r_h.
$$
The intervals $I_h,I_{h'}$ have comparable radii within the factor $C$ and share the point $x$ with the required margins. By Section 1 the points $x,y$ both lie in the same half of $I_{h'}$. The point $y'$ is in the opposite half, at distance at least $\tau r_{h'}$ from the midpoint. Thus $r_g\ge |y-y'|\ge\tau r_{h'}$. Apply the preceding comparison between $g$ and $h'$ using $y'$. It puts the trimmed half of $I_g$ containing both $y,y'$ entirely inside a single half of $I_{h'}$, a contradiction.

## 5. A weighted count at each split

Fix a positive integer $K$. Use $\tau$ sufficiently small in terms of $K$. In each half of $I_h$ measure distance from its *outer* endpoint in units of $r_h$. For $1\le j\le K$, the rank-$j$ interval consists of distances from $2^{-j}$ to $2^{1-j}$. Thus rank one is the half nearest the midpoint of $I_h$, rank two the next quarter, and so on toward the outer endpoint. Trim each rank interval by distance $\tau r_h$ at both ends and take only the vertices whose whole unit intervals remain inside it. We now count just pairs between the two halves whose endpoints belong to these trimmed rank intervals.

**Rank property.** For a fixed used decreasing incidence $(g,x)$ at $h$, the opposite endpoints it can serve all belong to one rank on their side.

To prove this, if $r_g<\tau r_h/4$, the interval of eligible opposite endpoints is too short to meet two trimmed rank intervals. Otherwise Section 4 gives a chain in which $g$ descends from $h$. Replace the approximate halves of this chain by exact successive halves of $I_h$, respecting the left or right choice at each step. Both endpoints of the resulting dyadic interval for $g$ differ from the endpoints of $I_g$ by $O_C(\delta r_h)$, which we take smaller than $\tau r_h/10$. This follows by repeated halving and the endpoint errors in Section 1. The same estimate holds for either half of $I_g$.

If $x$ is in the left half of $I_h$, the opposite endpoint $y$ lies in its right half. The reverse path is $y\to g\to x$ with $g$ to the right of $y$, so the eligible $y$ lie in the **left** half of the dyadic descendant interval for $g$, up to this endpoint error. This left half is entirely in one rank interval, or entirely in the residual part of distances less than $2^{-K}$. Indeed traverse the sequence of binary choices from the right half of $I_h$ down to this left half. The first left choice determines the rank, since all earlier choices went toward the outer endpoint. There is a left choice at the latest in the final step. If $x$ is in the right half, the reverse path is $x\to g\to y$ with $g$ to the left of $y$. The first right choice in the left half of $I_h$ gives the same conclusion. The trimmed margins absorb the endpoint errors. This proves the rank property.

For each positive pair of ranks $i,j$ across the split give it weight
$$
 2^{\min(i,j)}w_x w_y
$$
and assign it to any retained reverse witness. The mass of rank $j$ on either side differs from $2^{-j}M_h/2$ by at most $O(\tau)M_h+b_h$, using the definition of $b_h$ and the radius cutoff to include rounding. Its upper bound can be taken as $2^{-j}M_h/2+b_h$. Hence the total pair weight at $h$ is at least
$$
 \frac{M_h^2}{4}D_K-O_K(\tau M_h^2+M_h b_h),\qquad
 D_K=\sum_{i,j=1}^K 2^{-i-j+\min(i,j)}
     =\sum_{j=1}^K(2j-1)2^{-j}.
$$
On the other hand, by the rank property, a decreasing incidence at $x$ in rank $i$ contributes at most
$$
 w_x\,2^{\min(i,j)}(2^{-j} M_h/2+b_h)
 \le w_x(M_h/2+2^K b_h)
$$
for a single opposite rank $j$. Dividing, the sum of the endpoint weights of the decreasing incidences used at $h$ is at least
$$
 (D_K/2-O_K(\tau)) M_h-O_K(b_h).
$$
For $M_h=0$ the claim is immediate, and otherwise one can use $1/(1+z)\ge1-z$ for $z\ge0$ on the positive main term.

These incidences are disjoint across the hubs $h$ by Section 4. Taking expectations and using (1) and (2),
$$
 L\ge (D_K/2-O_K(\tau))\sum_h 2r_h-o_{\tau,K}(1)N-o(N).
$$
Here $o_{\tau,K}(1)$ tends to zero as $\tau\to0$ for fixed $K$. Each decreasing incidence has expected weight one since its active endpoint does. The sum of $2r_h$ over retained hubs is $S-o(N)$. Let $n$ tend to infinity, then let $\tau\to0$, and finally $K\to\infty$. Since $\sum_{j\ge1}(2j-1)2^{-j}=3$, the theorem follows. $\square$

## 6. Sharpness

Take $n=2^d$ active vertices. Recursively divide into equal contiguous halves. For each division with children of size $m=2^k$ put a hub at its midpoint with a forward incidence from every vertex of the left child and to every vertex of the right. This costs exactly $N$ increasing incidences and supplies every increasing path by the first division separating a pair.

At each such division let each child have ranks $1,\ldots,k$ as in Section 5, now with no trimming. The rank-$i$ group has size $m2^{-i}$. In either child one extreme vertex remains, of rank $\infty$. Each finite rank on the left is the right child at a deeper division, so its entire group receives from that division's midpoint hub. Each finite rank on the right is a left child and sends to a single such hub.

For a left rank $i$ and right rank $j$, both finite, the required reverse paths can be supplied by one decreasing incidence per vertex of the smaller rank group. If the left group is smaller, add incidences from the right group's midpoint hub to all vertices of the left group. If the right group is smaller, use incidences from it to the midpoint hub of the left group. Ties are arbitrary. Both choices give the desired paths in clockwise order. Each extreme vertex likewise takes one decreasing incidence for each finite opposite rank. For the pair of extremes put one new hub after the entire active list, with the path from the right extreme through it to the left extreme. This last step adds one increasing and one decreasing incidence per division.

No incidence is reversed or duplicated. The extra contacts at existing hubs always join to vertices outside their own division. The first division separating such a vertex from that hub's interval determines which step added it, and the chosen rank is unique at that step. The decreasing cost at a division is therefore exactly
$$
 mD_k+2k+1=3m-2 .
$$
This includes $k=0$ with the empty sum $D_0=0$. Summing over all divisions gives
$$
 S=N+n-1,\qquad L=\tfrac32N-2(n-1).
$$
This attains the asserted asymptotic coefficient under the forward-minimality hypothesis. It is a structural result about that regime and gives no unconditional coefficient $5/2$.

For any intermediate size $n$, take $d=\lceil\log_2 n\rceil$ and retain the $n$ active vertices of smallest decreasing degree in the input on $2^d$ vertices. Keep all hubs. The two-step condition is inherited. Every active has exactly $d$ increasing incidences from the binary divisions, and in the whole original input there are only $2^d-1$ additional increasing contacts. Thus $S\le nd+2n$ after restriction. The mean decreasing degree among those retained is at most the original mean, so $L\le 3nd/2$. This proves matching asymptotics at every size.

The [direct checker](audit_stability.py) verifies all ordered pairs, incidence directions and both counts for $n=2,4,\ldots,1024$, with [recorded totals](stability-audit.csv).

## 7. A derivative of the weighted optimum

There is a short rephrasing of the result. Define the weighted optimum over all finite cyclic inputs and all cuts by
$$
 f(a)=\inf_{n\ge2}\ \inf_{\text{inputs and cuts}}
       \frac{S+aL}{n\log_2 n},\qquad a\ge0 .
$$
Then
$$
 f(0)=1,\qquad f'(0+)=\frac32 .
$$
Indeed the construction gives $f(a)\le1+3a/2$ by sending $d\to\infty$, and the forward entropy bound gives $f(a)\ge1$. For any positive sequence $a\to0$ take inputs within $a^2$ of the weighted infimum. We can assume their sizes tend to infinity by taking product powers, inserting each new copy in its own cut order in place of the parent active vertex. This preserves both normalized incidence counts separately. Thus $S/N\to1$ and the theorem gives $L/N\ge3/2-o(1)$. It follows that $(f(a)-1)/a\ge 3/2-o(1)$, as claimed.

## 8. A quantitative version

Tracking the tolerances gives a weak power bound. Uniformly for finite inputs with $0<\epsilon=S/N-1$,
$$
 \frac{L}{N}\ge \frac32-O(\epsilon^{1/640}).
$$
The implied constant is absolute. The exponent is chosen for convenience and is unlikely to be optimal. Here are the details to justify the dependence on the parameters.

We can assume $\epsilon$ small and $L\le2N$. For each fixed input take arbitrarily large product powers preserving $S/N,L/N$ as in Section 7. Thus, with all parameters fixed as functions of $\epsilon$, terms of order $O_\epsilon(n)$ may be dropped after dividing by $N$ and taking the limit along these powers.

**Area estimates.** The relative area deficit of a hub of radius $r$ is $e=(2r-\mu(R_h))/(2r)\in[0,1]$. In the rescaling of [Section 2 of the area argument](Strict-polygon.md), its side lengths differ from one by $O(\sqrt e)$ by the second derivative of binary entropy. If the two lengths lie in $[1/2,3/2]$, displacing length $z$ from an adjacent end costs at least a constant times $z^2$ by the derivative of $\log_2(1+b/u)$ for $0<u\le3$ and $1/2\le b\le3/2$. This applies to the comparison with the opposite side already filled, as in that section. The normalized line discrepancy is therefore $O(\sqrt e)$, also trivially when $e$ is bounded below. The normalized area discrepancy is $O(e^{1/4})$, using $E(z,b)=O(\sqrt z)$ for $z,b\in[0,2]$. Since $\sum 2r e\le\epsilon N$, concavity bounds the summed line discrepancy by $O(\epsilon^{1/2}N)$ and the summed area discrepancy and overlap integrals by $O(\epsilon^{1/4}N)$.

**Geometric comparisons.** Set $\tau=\epsilon^{1/128}$, $\delta=\tau^{10}$ and $C=10/\tau^2$. The first regularity and test-box exclusions have total radius $O(\delta^{-3}\epsilon^{1/4}N)+O_\epsilon(n)$. The constant here is absolute for small $\tau$, since comparable centers are separated and the test boxes have bounded overlap. At depth $j\le\lceil\log_2 C\rceil+3$ below one excluded parent of radius $R$, candidate regular descendants have radii between $2^{-j-1}R$ and $2^{1-j}R$. This follows from parent ratios $2+O(\delta)$ and $j\delta=o(1)$ as $\tau\to0$. Their centers lie within $3R$ of that parent by summing the distances up the chain. Center separation bounds their number by $O(2^j)$ and their total radius by $O(R)$. Thus requiring all the ancestors costs at most another factor $O(\log(1/\tau))$. Also the endpoint errors accumulated on a chain starting at radius $r$ are at most $O(\delta C r\log(1/\tau))$, smaller than $\tau r/10$ for small $\tau$. This justifies the choices used in Sections 1 and 5. Since $\delta^{-3}\epsilon^{1/4}=\tau^2$, the total cost of all the exclusions and the trimming is $O(\tau N)+O_\epsilon(n)$.

**Entropy and rank estimates.** After passage to large powers, the exceptional entropy divided by $N$ is $O(\tau\log(1/\tau))$. Taking $k=\lceil\log_2(1/\tau)\rceil$ in Section 3 bounds the normalized expected discrepancy there by $O(\sqrt\tau\log(1/\tau))$. In Section 5 take $K=\lfloor\frac14\log_2(1/\tau)\rfloor$. The error constant in the weighted pair estimate and its division by the incidence bound is $O(K^2 2^K)$, directly by bounding each of the $K^2$ terms by its maximum coefficient $2^K$ and using $D_K\le3$. Also $3-D_K=(2K+3)2^{-K}$. In total the lower estimate for $L/N$ falls short of $3/2$ by at most
$$
 O\big(\tau^{1/4}\log^3(1/\tau)\big)
   =O(\tau^{1/5})=O(\epsilon^{1/640}).
$$
All large-power limits preserve the two ratios being bounded, which gives the stated uniform estimate.

Minimizing $1+\epsilon+a(3/2-O(\epsilon^{1/640}))$ over $\epsilon\ge0$ now gives the expansion
$$
 f(a)=1+\tfrac32a+O(a^{640/639})\qquad(a\downarrow0).
$$

