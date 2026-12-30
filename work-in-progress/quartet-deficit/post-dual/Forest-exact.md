# Exact bound when the prescribed pairs form a forest

> **Working draft · 29 December 2026.** This argument is awaiting review. See the [scope and open questions](../README.md) before using it.

A quartet $xy\mid zw$ prescribes two unordered pairs $xy,zw$. On a fixed set of $n$ taxa, call a compatible family irredundant if each member has a private binary tree displaying all the others and failing this member.

**Theorem.** If the graph of distinct prescribed pairs of an irredundant family is a forest, then
$$
 |\mathcal Q|\le D(n)=\binom n2-nh+2^h-1,
 \qquad h=\lceil\log_2 n\rceil,\quad n\ge2.
$$
The bound is attained by the balanced unswapped recursive grids on an ordered path. More precisely, for any fixed tree $R$ on the taxa, the bound is attained among families using only pairs in $E(R)$ if and only if $R$ admits a recursive division into single vertices by deleting one edge at each division, such that the depths of the singletons in the division tree differ by at most one.

The host tree $R$ has the taxa as **vertices**. It is distinct from the phylogenetic display trees, which have the taxa as leaves. An arbitrary forest can be extended to a host tree on the same vertices. For families using the edges of a host tree, compatibility is automatic. Attach a pendant labelled leaf at each old vertex of $R$. Paths corresponding to two host edges with no common endpoint are disjoint. Suppress degree-two vertices and refine to a binary tree. These operations preserve all those separations.

## 1. Characterization by decompositions on chains of host edges

For two distinct edges $e,f$ of $R$, their chain is the shortest edge sequence
$$
 e=e_0,e_1,\ldots,e_d=f
$$
on a simple path of $R$. Edges $e_1,\ldots,e_{d-1}$ are strictly between them. The distance of the pair is $d$, so that distance one means incident host edges.

Define a graph $H$ whose vertices are the $r=n-1$ host edges. The pair $ef$ belongs to $H$ when $e,f$ are incident in $R$ or the quartet $e\mid f$ is absent. Then
$$
 |\mathcal Q|=\binom r2-|E(H)|.
$$

A pair $ef$ of distance one is good. A pair of distance at least two is decomposable if there is an edge $k$ strictly between $e,f$ with $ek,kf$ good. It is good if in addition $ef\in H$. This defines the two properties inductively by distance.

**Proposition.** The quartet family is irredundant if and only if every nonedge of $H$ is decomposable.

For necessity, take a private display failing $e\mid f$. Let $C_i$ be the path in that display between the two taxa of $e_i$. Then $C_0,C_d$ intersect. If $C_i,C_j$ meet with $j\ge i+2$, the connected union of the intervening paths meets both $C_i,C_j$ at the respective chain endpoints. These three subtrees have a common point by the median property of trees. Hence some $C_k$, $i<k<j$, meets both. Each shorter pair $e_i e_k$ and $e_k e_j$ is in $H$, since no other required quartet fails. Recursing on the shorter contacts proves they are good and gives the decomposition of $ef$.

For sufficiency, fix a nonedge $ef$. Write $x_0,x_1,\ldots,x_{d+1}$ for the path vertices, with $e_i=x_ix_{i+1}$. Build a binary tree on the chain vertices by putting $x_0,x_{d+1}$ together as one cherry. On the other side put a rooted subtree for $[0,d]$, where the subtree for $[i,j]$ has leaves $x_{i+1},\ldots,x_j$. It is a singleton for $j=i+1$. Otherwise split it into the two child subtrees for $[i,k]$ and $[k,j]$ using a chosen decomposition. Every child interval corresponds to a good pair, so the recursion continues to the singletons.

The cut for $[0,d]$ crosses both pairs of the omitted quartet. Each subtree cut $[i,j]$ crosses exactly the two chain transitions $e_i,e_j$. All proper intervals used have $e_i e_j\in H$, and pendant cuts cannot cross two disjoint prescribed pairs. A binary tree fails a quartet exactly when some edge crosses both its pairs. Thus all other listed quartets on the chain are displayed.

It remains to attach branches of the host tree. Deleting the chain edges from $R$ gives one rooted component per $x_i$. Replace the leaf $x_i$ of the chain display by the corresponding component attached at its root $x_i$, again placing the taxon of each old vertex on a new pendant leaf. Two disjoint off-chain host edges have disjoint paths. A chain path entering a component uses only its root and the root's pendant taxon, so it is disjoint from the path of any off-chain edge not incident with that root. Suppress degree-two vertices and refine. This preserves every required quartet and the split that fails $e\mid f$, proving sufficiency.

## 2. Normalization

For a fixed host $R$ call $H$ saturated if it contains every distance-one pair and every pair at distance at least two has a two-edge path in $H$ through a strictly intermediate host edge. This condition applies also to pairs already present in $H$. It is inherited by restriction to the edges of any connected host subtree.

If $\mathcal Q$ is irredundant, there is a saturated graph of size at most $|E(H)|$ on the same host. Start with the graph of good pairs. Every original nonedge and every good nonincident pair already has its required two-edge path. Process the remaining pairs in increasing order of distance. These are exactly the discarded edges of $H$.

When a pair $ef$ lacks a two-edge path, its distance is at least three. Let $f'$ immediately precede $f$ in the chain from $e$. The pair $ef'$ has its required path through some $k$ by induction. Add just the edge $kf$. This repairs $ef$, and $kf$ itself factors through $f'$. Thus each discarded edge costs at most one addition. Conversely in any saturated graph every edge is good by induction, so its complementary quartet family is irredundant by Section 1.

## 3. The numerical target

Put $b(0)=b(1)=0$ and, for $r\ge2$, put
$$
 b(r)=r-1+\min_{u+v=r-1,\ u,v\ge0}(b(u)+b(v)).
$$
As in [the path argument](Consecutive-exact.md), $b(r)+2r$ is the minimum sum of leaf depths on a full binary tree with $r+1$ leaves. Indeed the recursion for that depth sum has toll $r+1$. At a minimum the leaf depths differ by at most one. Otherwise exchanging a shallowest leaf with the parent of two deepest leaves decreases the sum. Balanced binary divisions attain these depths. Thus
$$
 b(r)=\sum_{j=1}^r\lfloor\log_2 j\rfloor,\qquad
 b(n-1)=n(h-1)-2^h+2,\qquad \binom{n-1}{2}-b(n-1)=D(n).
$$
In particular $b(t)>b(t-1)$ for $t\ge2$.

We prove that every saturated graph on the edges of a host tree of size $r$ has at least $b(r)$ edges. Throughout this proof sizes of host subtrees count their **edges**.

## 4. A common point and crossing graphs

Place the vertices of $H$ at the midpoints of the host edges in the geometric tree $R$. For each host edge $e$ take the minimal subtree $K_e$ containing its midpoint and those of all its $H$-neighbors. These subtrees pairwise meet. Adjacent vertices of $H$ each contain the other's midpoint in their subtrees, and nonadjacent vertices have a common neighbor. Thus all $K_e$ have a common point. For example, root the host at any vertex and choose the deepest of the nearest-to-root points of the $K_e$. By pairwise intersection this point belongs to all $K_e$. We may choose it at an original vertex or a midpoint, as these are the vertices of the subdivided tree. Write $p$ for this point.

**Midpoint case.** If $p$ is the midpoint of an edge $t$, call an $H$-edge crossing if it is incident with $t$ or joins host edges on opposite sides of $t$. Every vertex of $H$ other than $t$ is incident with such an edge, by the common point property. The crossing graph is connected. For a crossing pair strictly spanning $t$, its factorization gives a shorter crossing pair sharing one endpoint. Repeating connects it to $t$. Thus at least $r-1$ edges are crossing. If equality holds, all those edges are incident with $t$. Otherwise a shortest crossing pair strictly spanning $t$ must factor through $t$ itself, which would give a triangle in a connected graph with just $r-1$ edges.

**Vertex case.** If $p$ is an original vertex, call its branches the components on each side together with their incident edge at $p$. The branches partition the host edges. Every host edge has an $H$-neighbor in another branch since its $K_e$ reaches $p$. There are at least two branches.

For any grouping of the branches into two nonempty classes $A,B$, the crossing graph of $H$-edges between the classes is connected on its incident vertices. Indeed crossing pairs incident at $p$ in the host make a complete bipartite graph on the first host edges of the two classes. Every other crossing pair factors through an intervening edge of one class, giving a shorter crossing pair sharing an endpoint. This gives a connection to that complete bipartite graph.

Write $A\to B$ when every edge of class $A$ has some $H$-neighbor in class $B$. For any two individual branches, at least one direction holds. Otherwise two edges witnessing the opposite failures could not themselves be neighbors or have a common neighbor along their chain, which lies entirely within those two branches.

We need the following grouping consequence.

**Grouping lemma.** The branches can be divided either into two classes with both directions, or into three classes $A,B,C$ with
$$
 A\to B,\qquad B\to C,\qquad C\to A
$$
and none of the reverse directions. In the latter case any specified branch can be placed in $A$ by renaming the classes cyclically.

To prove it, form the directed graph of the individual branches using those arrows. Its strongly connected components are linearly ordered, since between each two vertices at least one direction holds. If its last component is a singleton, group it against all other branches. The latter all point to it, and each of its own host edges has a neighbor outside by the common point property.

Otherwise take a shortest directed cycle in the last component. It has length two or three, since any longer cycle has a chord in at least one direction giving a shorter cycle. Start a distinct class at each cycle vertex, indexed cyclically. Every other branch can reach this cycle. In order of increasing distance to it, place each remaining branch in the class just preceding one it points to. Each class now points to the next one. If there are three classes and any reverse direction also holds, a two-class grouping works. For example $B\to A$ allows $A$ against $B\cup C$. This proves the lemma.

## 5. The rooted induction

The induction keeps track of a part of the host whose internal edges of $H$ must be left available. This permits using two smaller hosts that overlap in a whole branch class.

**Lemma.** Let $R$ have $r\ge1$ edges and $H$ be saturated. Suppose the host edges are partitioned into $X,Y$, with $Y$ nonempty and connected, and $X$ either empty or connected. Suppose some $y\in Y$ has no $H$-neighbor in $X$. There is a connected set of host edges $P$ containing $X$, possibly empty, with $t=r-|P|\ge1$, such that at least
$$
 r-1+b(t-1)                                                     \tag{1}
$$
edges of $H$ have at least one endpoint outside $P$.

For $X=\varnothing$ all hypotheses on $Y$ hold automatically. Once the lemma is proved at size $r$, the universal bound follows at that size by applying the bound for smaller sizes to the restriction to $P$. Indeed
$$
 |E(H)|\ge r-1+b(t-1)+b(r-t)\ge b(r).
$$
This gives a simultaneous induction, with the universal bound at size zero immediate. For $r=1$ the lemma takes $P=\varnothing$.

Assume the results at smaller sizes. Use the common point $p$ from Section 4. Since $K_y$ lies in the subtree spanned by the midpoints of $Y$, a midpoint $p$ must belong to $Y$. At an original vertex $p$ we can arrange that all of $X$ stays in one class of the grouping lemma.

To see the last assertion, first note that every $x\in X$ has an $H$-neighbor in $Y$. Otherwise $x,y$ could neither be neighbors nor have a common neighbor in $X\cup Y$. If $X$ occupies several branches at $p$, all those branches lie entirely in $X$. Indeed the connected edge sets $X,Y$ can share at most one host vertex, here $p$, since they have no edge in common. Combine the branches of $X$ into one initial class before applying the grouping lemma. Every edge of that class still has a neighbor outside it, as just proved. Between any two initial classes at least one direction holds by the same chain argument as before. Thus the grouping lemma applies, keeping $X$ together. If $X$ lies in one branch or is empty, no preliminary grouping is needed.

**A midpoint.** Take for $P$ the edges on the side of the midpoint containing $X$, or either side if $X$ is empty. The midpoint edge itself lies outside $P$. Its crossing graph contributes at least $r-1$. The remaining side has size $t-1$ and contributes another $b(t-1)$ by induction, proving (1).

**A vertex with a two-class grouping.** Retain the class containing $X$, choosing either one if $X$ is empty. Both directions hold across the grouping, so the crossing graph is connected on all $r$ vertices. This gives $r-1$ edges. The other class is connected of size $t$, contributing at least $b(t)\ge b(t-1)$ more.

**A vertex with a cyclic three-class grouping.** Write $A,B,C$ in cyclic order, with $X$ in $A$, and put $a=|A|$, $d=|B|$, $c=|C|$. Apply the lemma inside $A\cup B$ with $A$ kept. It applies since some edge of $B$ has no neighbor in $A$. Write $B_0$ for the retained part of $B$ and $s=|B\setminus B_0|\ge1$. This counts at least
$$
 a+d-1+b(s-1)
$$
edges inside $A\cup B$ meeting $B\setminus B_0$. Apply the lemma inside $B\cup C$ keeping $B$. Some edge of $C$ has no neighbor in $B$. Write $C_0$ for the retained part of $C$ and $u=|C\setminus C_0|\ge1$. This counts at least
$$
 d+c-1+b(u-1)
$$
edges inside $B\cup C$ meeting $C\setminus C_0$. The two counted sets are disjoint because the second counts no edge internal to $B$.

Each of the $u$ omitted edges of $C$ has an $H$-neighbor in $A$, since $C\to A$. This provides $u$ further edges, disjoint from both previous sets. Now retain
$$
 P=A\cup B_0\cup C_0.
$$
It contains $X$ and is connected. Indeed the two retained sets in the smaller lemmas are connected, so $B_0$ and $C_0$, when nonempty, attach at $p$. The number of removed host edges is $t=s+u$.

All counted edges have at least one endpoint outside $P$. Their total is at least
$$
 r-1+(d+u-1)+b(s-1)+b(u-1)
 \ \ge\ r+b(t-1).
$$
For the inequality use $d\ge s$ and the recurrence
$$
 b(t-1)\le t-2+b(s-1)+b(u-1).
$$
This gives (1) with one to spare and completes the induction.

## 6. Equality

Suppose a saturated graph attains $b(r)$. In Section 5 with $X=\varnothing$, the three-class case is strictly above the bound. The two-class case at an original vertex is also strictly above it for $r\ge3$, since one may put the larger class outside $P$, giving $t\ge2$ and $b(t)>b(t-1)$. For $r=2$ either midpoint is a common point. Consequently a minimizing graph admits a midpoint division. By Section 4 its crossing edges are precisely the full star at that midpoint, and the two sides must themselves attain the universal bound at their respective sizes. The recursion therefore divides the host to single vertices by edge deletions. Its depth sum is minimal by the recurrence in Section 3.

Conversely, given such an optimal-depth host division, install the full star at every deleted edge in its current subproblem. Every incident host pair is included. For a pair from opposite sides the deleted edge provides a two-edge path. For a pair consisting of that edge and a nonincident edge on a side, use the latter's immediate neighbor toward the deleted edge. Within sides use the induction hypothesis. Thus the resulting graph is saturated and has $b(r)$ edges. By Section 1 the complementary quartets are irredundant.

Finally if an original family has size $D(n)$, normalization cannot reduce the number of edges of $H$ below $b(n-1)$. Hence even when the original $H$ is not saturated the same condition on its host is necessary. The path host permits balanced divisions for every $n$, proving sharpness within the forest class.

## 7. Further consequences and checks

**Minimal definitiveness.** If the graph of prescribed pairs is a forest and the family is definitive, an extending host tree cannot have a vertex of degree at least three. At that vertex the host display with pendant taxa would have a vertex of degree at least four, admitting distinct binary refinements still displaying the family. The host must therefore be a path. In that case a minimal definitive family has size exactly $n-3$ for $n\ge4$, by [the consecutive-pair argument](Consecutive-upper.md).

**Few extra pairs.** Let $G$ be the graph of prescribed pairs of any irredundant compatible family on $n\ge4$ taxa. Put $w_e$ equal to the number of listed quartets containing $e$. For every spanning forest $F$ of $G$,
$$
 |\mathcal Q|\le D(n)+\sum_{e\in E(G)\setminus E(F)}w_e
 \le D(n)+(n-3)\bigl(|E(G)|-n+\#\text{components of }G\bigr).
$$
Indeed delete all quartets using the omitted edges and apply the theorem to the rest. For each fixed pair $e$, its partners form a forest on the other $n-2$ taxa. A cycle of partners would make any one of those requirements redundant, as the path joining the endpoints of its partner is contained in the union of the other paths around the cycle. So $w_e\le n-3$. The first bound can be minimized using a maximum-weight spanning forest.

**Finite checks.** [The checker](audit_forest.py) generates every unlabelled host tree through nine taxa. For each it enumerates all inclusion-minimal saturated graphs, verifies the bound and equality criterion, and checks the rooted induction conclusion for every eligible choice of the part $X$. Checking minimal graphs suffices for the inequality in that lemma. If a supergraph has a witness $y$ with no neighbor in $X$, the same holds in the subgraph, and its certificate remains valid on adding edges. Through eight taxa it also examines every subfamily of disjoint host-edge pairs. It checks the recursive irredundancy criterion against private displays computed using all binary phylogenetic trees. The [counts](forest-audit.csv) are supplementary to the proofs.
