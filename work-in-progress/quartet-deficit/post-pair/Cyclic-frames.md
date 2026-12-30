# Cyclic quartet obstructions from two-hop covers

> **Working draft · 29 December 2026.** This argument is awaiting review. See the [scope and open questions](../README.md) before using it.

Write $I(n)$ for the largest size of a minimally incompatible quartet family on $n$ leaves. All logarithms are binary. For each fixed $h\ge1$ the construction below gives

$$
 I(n)\ \ge\ \binom n2-\frac{4h+9}{h\log 5}\,n\log n-O_h(n).
$$

In particular the leading constant in the loss from $\binom n2$ is at most $4/\log 5=1.722706\ldots$ in the limsup sense. The construction only uses quartets between disjoint consecutive pairs in one cyclic order.

The key is a conversion that applies to arbitrary cyclic two-hop covers. It uses a fixed finite polygon in a recursion. Its size has no effect on the $n\log n$ coefficient. The number of extra contacts at each distinguished vertex does affect the coefficient, so the proof controls those contacts explicitly.

## 1. Cyclic pairs and polygons

Take an $n$-gon with vertices $1,\ldots,n$. Vertex $i$ represents the taxon pair $s_i s_{i+1}$ with subscripts taken cyclically. Choose an allowed set of polygon edges including all boundary edges. For each missing diagonal, prescribe the quartet between its two represented pairs. These quartets have four distinct taxa.

The family has a display if and only if the polygon can be triangulated using allowed edges. In one direction, put a leaf for each boundary side at the corresponding side of the planar dual tree of a triangulation, with $s_i$ at side $(i-1,i)$. A diagonal gives a tree cut that separates the two sublists of leaves between its endpoints. A missing diagonal intersects some triangulation diagonal in their interiors, so the two represented pairs of the missing diagonal lie on opposite sides of this cut. In the other direction, a display gives a path between the two taxa of each pair. Their intersection graph contains all boundary edges and only allowed diagonals. Intersection graphs of subtrees of a tree are chordal. Indeed root the tree and take a subtree whose nearest vertex to the root is deepest. Every remaining subtree meeting it contains that nearest vertex, so its neighbors form a clique. Repeat after removing the subtree. Thus every cycle of length at least four has a chord. Split the boundary cycle at such a chord, then repeat on the two smaller polygons.

Call a missing diagonal *critical* if adding just that diagonal permits a triangulation. In a nontriangulable polygon all critical diagonals remain missing in every extension maximal subject to nontriangulability. Such an extension gives a minimally incompatible family. It therefore suffices to count critical diagonals.

We will give an orientation of the allowed edges. Write $u\to v$ in the direction of the clockwise arc from $u$ to $v$, which can be long. All polygon boundary edges point clockwise. No edge is given both directions. We use two checks.

* If no triangle has all three edges in clockwise cyclic order, there is no triangulation. Each of the $n-2$ triangles of a triangulation would need at least one backward side. Its $n-3$ diagonals supply one backward side each and the boundary supplies none.
* Suppose each nonboundary arrow $u\to v$ has some $w$ strictly between $u,v$ clockwise with $u\to w\to v$. Induction on clockwise distance shows that the polygon on the arc $u,\ldots,v$ can be triangulated. Thus a missing diagonal $xy$ is critical whenever both clockwise arcs have two-step paths with intermediate vertices in their open arcs. The two triangles incident with $xy$ can have these two intermediate vertices as third vertices.

## 2. A substitution rule

A polygon frame has $r\ge2$ active vertices $x_1,\ldots,x_r$. Its other $t$ vertices are passive. The three-vertex intervals $p_i,x_i,q_i$ consisting of the active vertices and their two neighbors are disjoint. Require the following properties.

1. The polygon is nontriangulable. No two active vertices are joined.
2. Each $p_iq_i$ is critical.
3. Each missing diagonal incident with an active vertex is critical. A witnessing triangulation can be chosen so that both third vertices of the triangles incident with the added diagonal avoid $p_i,q_i$ at each active endpoint $x_i$ of that diagonal.

The charge $d_i$ is the number of allowed neighbors of $x_i$ other than $p_i,q_i$.

At each $x_i$, substitute any nontriangulable child polygon of size $n_i=b_i+2\ge4$. Its first and last vertices are $p_i,q_i$. Replace $x_i$ by the ordered list of its $b_i$ interior vertices. Keep the child edges, including $p_iq_i$. Keep all original passive-passive edges. Join every vertex of the interior list to each of the $d_i$ charged neighbors. Add no other edges.

This polygon is nontriangulable. A triangulation containing a side $p_iq_i$ of a child would triangulate that child. In a triangulation using none of those sides, contract each interior list to a single vertex. Contracting a boundary edge in a triangulation gives a triangulation on one fewer vertex, by removing the incident triangle and identifying its other two sides. Here all surviving edges are allowed in the frame, impossible.

Every critical child diagonal is critical globally. Start with a triangulation of the frame after adding $p_iq_i$. Replace the resulting ear by the repaired child. Every other active vertex has an incident diagonal since its own ear is absent. Its opposite endpoint is passive. Expand this active vertex to its list by a fan from that opposite endpoint. More explicitly, the first list vertex takes the triangles on one side of the chosen diagonal and the last takes the triangles on the other. Fill the intervening region with the fan. All its edges are available by the charged-neighbor rule.

A missing frame diagonal with one or two active endpoints lifts to a critical diagonal for every choice of list vertex at each active endpoint. Use the triangulation in property 3. At an active endpoint, draw the new diagonal to the chosen list vertex. Retain the two incident triangles with the same third vertices. Expand the rest of the list on either side of the chosen vertex by fans from those two third vertices, using the first and last list vertices to take the remaining old triangles on their respective sides. Both fan centers are charged passive neighbors by properties 1 and 3. For a second active endpoint apply the same operation. Unrelated active vertices have an incident diagonal and expand as above.

Let $D(P)$ count all unordered vertex pairs of a polygon $P$ except its critical diagonals. We have counted all critical child diagonals, all cross-list pairs and all pairs from list $i$ to the $t-2-d_i$ passive nonneighbors outside its child. These counts are disjoint, and hence

$$
 D(P)\le \sum_i D(P_i)+\sum_i d_i b_i+\binom t2-r,
 \qquad n=t+\sum_i b_i .
$$

Suppose $t\ge 3r$ and $d_i\le d$. For $n\ge t+2r$, distribute $n-t$ as evenly as possible among the $b_i$. Each child size is at most $n/r$. Below the cutoff take just the boundary of a polygon of size at least four. Total sizes at any depth are at most $n$, and the number of recursion nodes is $O(n)$ because the terminal polygons have size at least four and each internal node has $r$ children. Thus

$$
 D(P)\le (d/\log r)n\log n+O_{\rm frame}(n).
$$

## 3. Two-hop inputs and their charges

An input is a cyclic order on active vertices and hubs. There are no hub-hub or active-active edges. Each active-hub incidence, if present, has exactly one direction. For every ordered pair of distinct active vertices $x,y$ there must be a hub $H$ strictly between them clockwise with $x\to H\to y$. Write $c_x$ for the number of incidences of $x$.

**Conversion.** Every such input gives a polygon frame with the same active vertices, $t\ge3r$, and $d_x=c_x+9$.

Sections 4–6 give the proof. First consider the consequence. For $r=5^h$, recursively divide the active vertices into five equal consecutive groups. At each division alternate the five groups $X_i$ with five new hubs $H_i$, putting $H_i$ immediately after $X_i$. Indices are modulo five. The incidences of all vertices in group $i$ are

$$
 X_i\to H_i,H_{i+1},\qquad H_{i-1},H_{i+2}\to X_i .
$$

For targets at distances $1,2,3,4$ clockwise from source group $i$, use $H_i,H_{i+1},H_i,H_{i+1}$ respectively. Apply this at the first division separating a pair. There are exactly $4h$ incidences per active vertex. The conversion and Section 2 give the claimed bound. The five-group input was supplied by the collaborator working on cyclic upper bounds.

More generally, any $r$-vertex active input with maximum incidence count $c$ can be iterated $h$ times in this manner, with limiting coefficient $c/\log r$.

## 4. Building the frame

Here are all the arrows. The construction also appears in the adjacent Python file. Lowercase letters used for vertices are local names, so letters in different units denote different vertices. The input slots are replaced in place by units. There are at least four units, since even two active vertices need hubs in both open arcs. Between every two successive units insert a gap.

An active unit has the following clockwise order, with $x$ its active vertex and $g,h$ its two immediate neighbors.

$$
 a\ b\ c\ d\ e\ f\ g\ x\ h\ i\ j\ k\ l\ m .
$$

A hub unit has order $a\ L\ H\ R\ m$, with $H$ its hub. The vertices $a,m$ of each unit are called endpoints. In each gap put one plus vertex and one minus vertex for each hub, each assigned to that hub. Separate every two of these signed vertices by an unsigned vertex and put an unsigned vertex at each end of the gap. Their order otherwise does not matter. The *free* vertices are all endpoints, all gap vertices and all hub-unit $L,R$ vertices.

Include all clockwise boundary arrows. In an arrow list $uv$ means $u\to v$. Include the following extra local arrows in every active unit.

$$
\begin{array}{llllllll}
 bd&ad&ae&af&ag&am&ex&fx\\
 xi&xj&xk&xl&dx&cx&bx&fi\\
 fm&jm&im&hm&jl&ch&cj&dk\\
 gk
\end{array}
$$

In each hub unit include $LR,aR,am$. In each gap including the preceding $m$ and following $a$, add every forward arrow except between two signed vertices.

The following rules apply at every active unit.

* Each free vertex sends to $d,g$ and receives from $h,j$.
* Each endpoint except this unit's $m$ sends to $e$. Each endpoint except this unit's $a$ receives from $i$.
* For each other active unit, send from $i$ to each of its vertices $b,c,d,g,h,j,k,l$, and from each of those vertices to $e$.

Add the following arrows for each hub $H$.

* Send from $H$ to every plus vertex assigned to it and from each of its minus vertices to $H$. From $R$ in its unit send to its plus vertex in the following gap. From its minus vertex in the preceding gap send to its $L$.
* At every other unit, take the plus vertices for $H$ in the gaps immediately before and after the unit. From the earlier plus send to the unit's $m$ and to the later plus. Do the same for the two minus vertices.
* At an active unit, if the input has $H\to x$, send from $H$ to each of $e,f,x,i$. If the input has $x\to H$, send from each of those four vertices to $H$. If there is no incidence, use just $H\to e$ and $i\to H$.
* Whenever $H\to e$ is used, send from its plus vertex in the gap immediately before the active unit to $e$. Whenever $i\to H$ is used, send from $i$ to its minus vertex in the gap immediately after the active unit.

This completes the construction. Repeated arrows have no effect.

## 5. No triangulation

No arrow is reversed by another rule. In particular all free-free arrows are short forward arrows spanning at most one unit. The two roles of $f$ at the free vertices use distinct endpoints. We check the exclusion of clockwise triangles by separating the free vertices, hub centers $H$, and interiors of active units.

* Among free vertices, put one mark inside each unit between $a$ and $m$. Each free-free arrow crosses at most one mark. A clockwise triangle would cover all marks, and there are at least four.
* There are no edges between hub centers. With one center $H$ and two free vertices a directed triangle would require an arrow from its $R$ or an assigned plus to its $L$ or an assigned minus. None is present.
* With two free vertices and one active-unit interior vertex, only $f$ can both receive from and send to free vertices. This would require $m\to a$ in its unit, which is absent.
* With a hub center, a free vertex and an interior vertex, a directed triangle would need a path $H\to {+}\to e$ or $i\to {-}\to H$. In both cases the corresponding direct edge goes the same way as the path.
* A hub touching two interiors touches only $e,f,x,i$. There are no edges between such vertices of different units. Within one unit all four contacts have the same direction, or there are just $H\to e$ and $i\to H$ with no $ei$ edge.
* A directed triangle with one free vertex and two interiors would use an interior arrow from some $b,d,g,e,f$ to some $h,j,l,i,f$. None of the inter-unit arrows have this form. The only local possibilities are $ef$ and $fi$. They would need $m\to e$ or $i\to a$ in their own unit respectively, both excluded.
* The interiors alone are acyclic within a unit. A directed triangle using several units would have two successive inter-unit arrows, necessarily from an $i$ via some $b,c,d,g,h,j,k,l$ to an $e$. There is no edge back from an $e$ to an $i$.

Section 1 now rules out a triangulation.

## 6. Directed decompositions and criticality

We check that each nonboundary arrow factors through a vertex strictly within its clockwise arc. We may use any shorter arrows listed in Section 4. For the active-unit local list, here is one such vertex in the same order as the list.

$$
\begin{array}{llllllll}
 c&b&d&e&f&f&f&g\\
 h&i&j&k&e&d&c&x\\
 i&l&j&i&k&x&x&x\\
 x
\end{array}
$$

In a hub unit use $H,L,R$ for $LR,aR,am$ respectively. In a gap there is an unsigned vertex strictly inside every nonboundary arrow between gap vertices or endpoints, unless both endpoints of that arrow are nonsigned and the only intermediate vertex is signed. In this last case use the signed vertex.

For a fixed active unit, the free vertices in order from its $m$ clockwise to its $a$ are joined in succession, by using $am$ to cross another active unit and $LR$ inside a hub unit. Thus the arrows $h,j\to$ free vertices extend from the local arrows to $m$ by successive triangles. The arrows from the free vertices to $d,g$ work in reverse from $a$. Similarly the endpoints in this order are joined in succession. This handles the arrows from $i$ and to $e$ using just the endpoints, stopping short of $a$ and $m$ respectively.

For the inter-unit arrows from $i$ to a different unit, start from its $a$. All target letters are reached by the local arrows along $a,b,c,h$ and $a,b,c,j,k,l$ and by $ad,ag$. The arrows back to $e$ use local paths ending at the other unit's $m$, given by $b,c,d,k,l,m$ and $g,k,l,m$, and by $hm,jm$. Every intermediate letter has the required inter-unit arrow as well.

At a hub unit the arrow from $R$ to its next plus factors through $m$, and the arrow to $L$ from its preceding minus through $a$. At another unit an arrow from the earlier signed vertex to $m$ uses $a$, and the arrow to the later signed vertex uses $m$. The arrows out of $H$ to successive plus vertices can therefore be built clockwise starting at $R$, and those from successive minus vertices into $H$ in reverse order ending at $L$.

The last plus-to-$e$ and $i$-to-minus arrows use the target unit's $a,m$ respectively. These arrows in turn give the decompositions of $H\to e$ and $i\to H$. The other contacts of $H$ when present follow from the local chain $e,f,x,i$.

This proves the directed decompositions. Every missing pair incident with $x$ has the two required clockwise two-step paths, as follows.

* For any free vertex $z$ use $x\to j\to z\to d\to x$.
* For an unassigned hub $H$ use $x\to i\to H\to e\to x$.
* For any $z$ among $b,c,d,g,h,j,k,l$ in a different active unit use $x\to i\to z\to e\to x$.
* For any $z$ among $e,f,x,i$ in a different active unit use the two input hubs for that ordered pair of units. Their positions and both incidences are preserved.

In each case the two intermediate vertices are strictly within the corresponding clockwise arcs and avoid the neighbors $g,h$ of every active endpoint. All remaining interior vertices of the same unit are already joined to $x$. Finally $gh$ is absent, and the routes $g\to x\to h$ and $h\to m\to g$ show it is critical. There are exactly nine charged local neighbors $b,c,d,e,f,i,j,k,l$, with the input incidences as the only other neighbors beyond $g,h$. This proves the conversion.

## 7. Unequal charges

One can use the charges directly with no rounding issue in the recursion. Fix a frame and a real $u>0$ satisfying

$$
 \sum_i 2^{-d_i/u}\ge 1 .
$$

Choose positive $p_i\le 2^{-d_i/u}$ summing to one. For all sufficiently large $n$ we can choose child sizes $4\le n_i\le p_i n$ with sum $n-(t-2r)$. Indeed start with $\lfloor p_i n\rfloor$ for all $i$. These sum to at least $n-r$ and the excess over the target is bounded by $t-2r$. Subtract that excess from the first size. This works above a fixed threshold depending only on the frame and the chosen proportions. Below the threshold use the boundary-only polygon. At each substitution,

$$
 \sum_i \big(u n_i\log n_i+d_i b_i\big)
 \le \sum_i n_i\big(u\log(p_i n)+d_i\big)
 \le u n\log n .
$$

Telescoping in Section 2, with $O(n)$ nodes as before, gives $D(P)\le u n\log n+O(n)$.

Consequently any input with $\sum_x 2^{-c_x/u}>1$ suffices. Iterate the input $h$ times and apply the conversion once. The sum for the resulting frame is $2^{-9/u}(\sum_x 2^{-c_x/u})^h$, at least one for some fixed $h$.

Here is the stronger unequal input and extension rule found by the collaborator working on cyclic upper bounds. Seven active vertices alternate with seven hubs, with $H_i$ immediately after vertex $i$. An entry records a set of hub indices. The last column gives witnesses for the six targets in clockwise order, starting with the next active vertex.

| Vertex | Outgoing | Incoming | Clockwise witnesses |
|---|---|---|---|
| 0 | 01 | 36 | 011110 |
| 1 | 13 | 026 | 111133 |
| 2 | 23 | 16 | 233332 |
| 3 | 36 | 12 | 333366 |
| 4 | 246 | 135 | 446662 |
| 5 | 256 | 134 | 566625 |
| 6 | 16 | 0345 | 666111 |

Suppose consecutive equal-charge vertices $X,Y$ have a hub $J$ between them whose only sender is $X$. In particular $J\to Y$. Insert one new active vertex $M$ copying all incidences of $Y$, and a hub $K$, in the order $X,J,M,K,Y$. Keep $J\to M$. Replace $J\to Y$ by $Y\to J$, and add $X\to K$, $M\to K$, $K\to Y$. An old path using $J\to Y$ can only have started at $X$ and now uses $K$. All other old directed pairs keep a witness. Pairs from or to $M$ and an old vertex other than $Y$ use the copied incidences, with unchanged clockwise placement of the relevant hub. The pair $M,Y$ uses $K$ in one direction and $J$ in the other. The new hub $K$ has only one recipient $Y$, so after reflecting the order and reversing all arrows this same operation applies to the new equal-charge pair $Y,M$.

Start with $X=5$, $Y=6$. If their common charge is $d$, the three resulting vertices have charge $d+1$, with all other charges unchanged. Thus for each $d\ge6$ there is an input with three charges $4$, one of each charge $5,\ldots,d-1$, and three charges $d$. Let $z$ be the unique root in $(0,1)$ of

$$
 3z^4+\frac{z^5}{1-z}=1 .
$$

For any $u>-1/\log z$ the sum $\sum_x2^{-c_x/u}$ exceeds one for sufficiently large fixed $d$. This proves the improved bound

$$
 \limsup_{n\to\infty} \frac{\binom n2-I(n)}{n\log n}
 \le -\frac{1}{\log z}=1.7196324967\ldots .
$$

## 8. The exact meaning of the optimal cyclic coefficient

Let $\sigma(n)$ count the fewest **allowed** edges, including the boundary, of an inclusion-maximal nontriangulable $n$-gon. Equivalently $\binom n2-\sigma(n)$ is the maximum size of a minimally incompatible family in the cyclic consecutive-pair class. Put

$$
 \theta=\inf_{\text{finite inputs of Section 3}}
       \frac{\max_x c_x}{\log r}.
$$

Then
$$
 \lim_{n\to\infty}\frac{\sigma(n)}{n\log n}=\theta .
$$

Here is the extraction argument suggested by the lead collaborator. The upper bound on the limsup follows by iterating any fixed input and applying the conversion. In particular $\sigma(n)=O(n\log n)$. Also $\theta\ge1$. For example encode a vertex by a binary word on the hubs, prescribing $1$ at its outgoing hubs, $0$ at its incoming hubs, and leaving all other coordinates arbitrary. The resulting subcubes are disjoint for different vertices by their two-hop paths. Their volumes add to at most one.

A useful weighted consequence of the definition is that every finite input satisfies
$$
 \sum_x 2^{-c_x/\theta}\le 1 .                                      \tag{8}
$$
Indeed form the $h$-fold iterated input. Ignore its final frame conversion here. Restrict its active vertices to any one total charge $j$, retaining all hubs. This remains a valid input when there are at least two active vertices, so at most $2^{j/\theta}$ vertices have that charge. This bound also holds for zero or one vertex. The number of charge classes is at most $1+h\max c_x$. Hence $(\sum_x 2^{-c_x/\theta})^h\le 1+h\max c_x$, proving (8). In particular $\theta$ is also the infimum of the unequal-charge thresholds, the positive solutions $u$ of $\sum_x 2^{-c_x/u}=1$.

Take an optimal polygon with $\sigma(n)$ allowed edges. Orient each allowed edge towards the end of the clockwise arc that it can bound in a triangulation of that subpolygon. A one-step arc is automatically possible, and the two choices for an edge cannot both be possible since gluing would triangulate the polygon. Drop unused edges with neither orientation, keeping the original graph for degree counts. For each missing pair $x,y$, maximality gives a triangulation after adding just $xy$. The two triangles incident to that diagonal then give paths $x\to H\to y$ and $y\to H'\to x$ on their respective clockwise arcs, because the four sides of the two paths bound triangulated subpolygons.

Call a vertex high if its original degree exceeds $D=\lceil(\log n)^2\rceil$, and let $L$ be the remaining vertices. Then $|L|=n-O(n/\log n)$. Join vertices of $L$ in an auxiliary graph if they are adjacent in the polygon graph or have a common neighbor in $L$. The auxiliary graph has maximum degree at most $D^2$, so color it greedily with at most $D^2+1$ colors. In each color class every pair is missing and both of its witnesses above are high. Use the high vertices as hubs and retain their oriented incidences with this class. We have an input. Write $c_x$ for the number of such incidences of $x$. Singleton classes satisfy (8) automatically.

Summing (8) over colors and using convexity gives
$$
 D^2+1\ge\sum_{x\in L}2^{-c_x/\theta}
 \ge |L|\,2^{-\sigma(n)/(\theta |L|)},
$$
since each charged edge has just one endpoint in $L$. Consequently
$$
 \sigma(n)\ge\theta |L|\log\frac{|L|}{D^2+1}
 \ge \theta n\big(\log n-4\log\log n-O(1)\big) .
$$

This gives the matching liminf. The identification concerns the cyclic class only. The unrestricted $I(n)$ may have a smaller deficit.

## 9. A linear error term in the extraction

One can remove the entire $O(n\log\log n)$ loss in Section 8. In fact
$$
 \boxed{\sigma(n)\ge\theta n\log n-O(n).}
$$
This follows from a sequence of successively smaller degree thresholds and the weighted bound (8).

Work with any saturated polygon graph, with the useful orientations of Section 8. At one stage let $S$ be the vertices removed in earlier stages and $R$ the remaining vertices. Take any group $B\subseteq R$ of $b\ge1$ vertices. Write $D$ for the maximum degree in the induced graph on $R$. On $B$ join two vertices in an auxiliary graph if they are adjacent or have a common neighbor in $R$. This graph has maximum degree at most $D^2$. Within each class of a coloring with $D^2+1$ colors, every pair is missing and each of its two witnesses belongs to $S$. As in Section 8, apply (8) with the vertices of $S$ as hubs. Convexity gives
$$
 e(B,S)\ \ge\ \theta b\log\frac{b}{D^2+1}.                        \tag{9}
$$
Removing $B$ and repeating counts each edge at most once, at its *later* group. In particular no edge internal to the final remaining group is counted by (9).

Let $L=\log\max(2,D)$, and choose an absolute threshold $L_0$ large enough that $12L^3\le2^{L/2}$ for $L\ge L_0$. We use $\theta\le2$. At any stage finish with the group $B=R$ if one of the following holds.

* $L\le L_0$.
* $|R|\le n/L^2$.
* The induced graph on $R$ has at least $3\theta n L$ edges.

In each case (9), together with the as yet uncounted edges inside $R$, gives at least $\theta |R|\log n-O(n)$ edges. Indeed the loss in replacing $\log |R|$ by $\log n$ is $O(n)$ since $x\log(1/x)$ is bounded on $(0,1]$. The other loss is at most $3\theta |R|L$. This is $O(n)$ in the first two cases and is paid by the internal edges in the third.

Otherwise remove the $b=\lceil n/L^2\rceil$ vertices of greatest induced degree in $R$ as the next group. If this exhausts $R$, the algorithm ends. By the degree sum, every vertex left over had degree at most $6\theta nL/b\le12 L^3$. Thus the next value of $L$ is at most half the old one. For the removed group the loss in (9) relative to $\theta b\log n$ is at most
$$
 \theta b(2\log L+3L)=O(n/L).
$$
Here $b\le2n/L^2$ at these stages, since $L\le\log n$ and $n$ is sufficiently large. The values of $L$ decrease at least geometrically before the last stage, so the sum of their reciprocals is bounded by an absolute constant. Adding all stage bounds proves the claim.

The extraction uses only the existence of a pair of oriented witnesses on opposite arcs for each missing edge. No further property of polygon triangulations is required.
