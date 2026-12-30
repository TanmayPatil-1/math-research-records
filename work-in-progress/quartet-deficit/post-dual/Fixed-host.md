# Geodesic load in a saturated host

> **Working draft · 29 December 2026.** This argument is awaiting review. See the [scope and open questions](../README.md) before using it.

Let $R$ be a tree of $r\ge1$ edges and $H$ a simple graph on $E(R)$. **Saturation** means the following.

* Every two incident host edges are adjacent in $H$.
* Every two nonincident host edges, whether adjacent in $H$ or not, have a common $H$-neighbor strictly between them on the host path.

Call a pair of $H$ crossing at a host edge $e$ if the host path between its endpoints includes $e$, allowing $e$ itself as an endpoint. Write $D(e)$ for the number of such pairs.

**Load theorem.** Every saturated graph has $D(e)\ge r-1$ at some host edge $e$. Consequently its minimum possible size on a fixed host is the recursive division cost. We also classify all saturated graphs attaining that cost.

## Common points and crossings

Restriction to any connected host subtree preserves saturation. In each such restriction the crossing graph at $e$ connects all its supported vertices to $e$, where a supported vertex is an endpoint of some crossing pair. Indeed every crossing pair strictly spanning $e$ factors into two shorter pairs, at least one of them crossing and sharing an endpoint with the original pair. Continuing reaches $e$. Thus the crossing count is at least the number of supported vertices other than $e$, also when there are none. If equality holds, all crossing pairs are incident to $e$. Otherwise the shortest strictly spanning pair would factor through $e$ itself, giving a triangle.

As in [Forest-exact.md](Forest-exact.md), put the vertices of $H$ at the midpoints of the host edges. For each such vertex take the hull in $R$ of itself and its neighbors. These subtrees are pairwise intersecting by saturation and hence have a common point. For instance, root the tree arbitrarily and take the deepest among the nearest-to-root points of the hulls. This point is a midpoint or an original host vertex. If there is any common midpoint, each other vertex is supported at it and the load theorem follows.

Assume there is no common midpoint. Root the host at a common original vertex $p$. Write $B_i$ for the branches at $p$ including their initial edges and $T(e)$ for the descendant cone of $e$, including $e$ itself. Every vertex of $H$ has an external neighbor, meaning one in a different branch, since its hull reaches $p$. For each branch $B_i$ some vertex outside it must miss it, meaning that vertex has no neighbor in $B_i$. Otherwise the midpoint of its initial edge would belong to all hulls.

## Sweeping a prefix

Here is a sufficient criterion for a single branch $B_i$. Let $W$ be a nonempty union of $m$ disjoint descendant cones outside $B_i$. Write $w=|W|$, and suppose every $x\in B_i$ has at least one neighbor in each of these cones. Write $A$ for the vertices in $B_i$ with exactly $m$ neighbors in the other branches, all in $W$. The nearest-to-$p$ proper ancestor that is an $H$-neighbor of $a\in A$ will be denoted $h(a)$. Assume $A$ nonempty and every $h(a)$ exists. Suppose the $h(a)$ all lie on one root path and every $a\in A$ lies strictly below the deepest one, denoted $t$. Put $b=|T(t)|$.

**Claim.** Some $e\in B_i$ satisfies
$$
 D(e)\ \ge\ r-1 + m b-w.
$$

Write $e_1,\dots,e_d=t$ for the root path, $T_v=T(e_v)$ and $b_v=|T_v|$. Pick $a_*\in A$ with $h(a_*)=t$. Every vertex $x$ outside $B_i\cup W$ has a neighbor in $T_d$. Indeed all possible strict intermediates between $a_*$ and $x$ outside $T_d$ are either on the path above $t$ or external vertices outside $W$ (the path to $x$ avoids the removed cones), and $a_*$ has no neighbor there. This also applies to $x=e_1,\ldots,e_{d-1}$.

For each lateral branch $L$ leaving the path just after $e_u$, $1\le u<d$, let $q_L$ be the largest $v\in\{u,\ldots,d\}$ for which every $x\in L$ has a neighbor in $T_v$. This holds at $u$, by adjacency to the parent edge. Put
$$
 F_v=\{a\in A\colon h(a)\text{ is strictly below }e_v\}.
$$
If $q_L<d$, every $a\in F_{q_L}$ has a neighbor in $L$. Choose $x\in L$ with no neighbor in $T_{q_L+1}$. In the chain from $x$ to $a$ the intermediate cannot be on the root path through $e_{q_L}$ because $a$ has no such neighbor, and cannot be any deeper on the way to $a$ since $x$ misses $T_{q_L+1}$.

Call $L$ expensive if $q_L<d$ and $|L|>|F_{q_L}|$. Take $v$ minimal among the $q_L$ of expensive branches, or $v=d$ if there are none. Remove $W$ and every $L$ with $q_L<v$. This leaves a connected restriction $X$ containing $T_v$. All its vertices outside $T_v$ have a neighbor in $T_v$ by construction. When $q_L<v$, the at least $|F_{q_L}|\ge|L|$ contacts from $F_{q_L}$ to $L$ all cross $e_v$ and are outside the restricted count.

Write $s$ for the number of vertices of $T_v\setminus\{e_v\}$ unsupported at $e_v$ in $X$. Each $a\in A\setminus F_v$ is supported by its contact with $h(a)$. Every unsupported nonmember of $A$ has at least $m+1$ contacts to $W$, since all external vertices outside $W$ remain in $X$. Thus the contacts between $T_v$ and $W$ contribute at least $m b_v + s - |F_v|$. The crossing graph in $X$ connects the supported vertices to $e_v$. Adding the contacts to the removed lateral branches gives
$$
 D(e_v)\ \ge\ (|X|-1-s)+(m b_v+s-|F_v|)+\sum_{q_L<v}|L|
 =r-1+m b_v-w-|F_v|.
$$
If $v=d$ there is no loss. Otherwise let $L$ be the expensive branch realizing $v$. If $u=v$ then $b_v-b\ge|L|>|F_v|$, enough for the claim. If $u<v$, the branch $L$ is outside $T_v$ but remains in $X$, so its contacts from every vertex of $F_v$ remove that loss. This proves the claim.

An empty-$A$ version needs only that every vertex outside $B_i\cup W$ has a neighbor in $B_i$. In that case take $e=e_1$, $b=|B_i|$. The same crossing count with no lateral losses gives $D(e)\ge r-1+mb-w$.

## Applying the sweep

Write $n_i=|B_i|$ and
$$
 i\longrightarrow k \quad\Longleftrightarrow\quad
 \text{some vertex of }B_k\text{ has no }H\text{-neighbor in }B_i.
$$
Each branch has positive outdegree $m_i$. An arrow $i\to k$ forces every vertex of $B_i$ to have a neighbor in $B_k$. Indeed, against any vertex of $B_k$ missing $B_i$, the two vertices are nonadjacent and their strict intermediate must lie in $B_k$. Thus the reverse arrow is impossible. Call the arrow **thin** if at least one vertex in $B_i$ has exactly one neighbor in $B_k$, otherwise **thick**. Call a branch **tight** if its set $A_i$ of vertices with exactly $m_i$ external neighbors is nonempty. Every such vertex has one contact in each successor and none elsewhere. In particular every arrow from a tight branch is thin.

We assign a cone $T_i$ to each nontight branch and to each tight branch with a thin incoming arrow. For a nontight branch use its initial edge as $t_i$ and the entire branch as $T_i$. For a tight branch with thin incoming arrow $j\to i$, fix a vertex of $B_j$ with sole neighbor $z$ in $B_i$. Every $y\in B_i$ missing $B_j$ has $z$ as a proper ancestor and neighbor. Indeed the pair of that vertex with $y$ must factor through $z$. This applies to all $y\in A_i$ since $i\not\to j$. Thus the highest proper ancestor-neighbors $h(y)$ of $y\in A_i$ exist and lie on the one path down to $z$. Take the deepest of these to be $t_i$ and set $T_i=T(t_i)$. All $y\in A_i$ lie strictly below $t_i$. This choice works simultaneously for all thin incoming arrows because $t_i$ was determined just by $A_i$.

For every thin arrow $j\to i$ we have
$$
 \begin{aligned}
 &\text{each vertex of }B_j\text{ has a neighbor in }T_i,\\
 &\text{each vertex of }B_i\setminus T_i\text{ has a neighbor in }B_j.
 \end{aligned}                                                     \tag{1}
$$
For nontight $i$ this is immediate. Otherwise the first claim follows by factoring against a vertex of $A_i$ realizing $h(y)=t_i$, since it misses $B_j$. For the second, the argument with $z$ shows that every vertex missing $B_j$ is below $z$, which in turn is in $T_i$.

There is at least one assigned cone. If every branch is tight, every arrow is thin and there is at least one arrow. Write
$$
 B=\max\{|T_i|:\ T_i\text{ assigned}\}.
$$
Suppose first an assigned tight branch $i$ realizes $B$. Take $W$ to be the union of $T_k$ over the arrows $i\to k$. They are all thin so (1) applies. In the sweep the exceptional set is exactly $A_i$ by (1), and its ancestor condition holds by the definition of $t_i$. Thus some load is at least
$$
 r-1+m_i B-\sum_{i\to k}|T_k|\ \ge\ r-1.
$$

It remains that a nontight branch $j$ has $n_j=B$. If every thick arrow $j\to i$ ends at a branch with $n_i\le B$, use as $W$ the union of the cones $T_i$ for thin outgoing arrows and the entire $B_i$ for thick outgoing arrows. All hypotheses of the empty-exceptional-set sweep hold by (1), by the definition of the arrows and by nontightness. Its bound is at least $r-1+m_j B-|W|\ge r-1$.

Finally let $j\to i$ be thick with $n_i>B$. The branch $i$ must be tight, since otherwise it has an assigned cone of size $n_i$. Every arrow $i\to k$ is thin, and its target has an assigned cone of size at most $B$. Put $W=\bigcup_{i\to k} T_k$. Every vertex outside $B_i\cup W$ hits $B_i$ by (1) and the definition of arrows, and every vertex in $B_j$ hits it **at least twice** by thickness. The branch $B_j$ is outside $B_i\cup W$ since the opposite arrow is impossible. Also every vertex in $B_i$ hits all $m_i$ cones in $W$. Counting these disjoint contributions to the load of the initial edge of $B_i$ gives
$$
 \begin{aligned}
 D(e_1)
 &\ge (r-n_i-|W|)+B+m_i n_i\\
 &\ge r+(m_i-1)(n_i-B)\ge r.
 \end{aligned}
$$
This proves the theorem without requiring any cone for tight branches whose incoming arrows are all thick.

**Fixed-host corollary.** Let $C(\varnothing)=0$ for a host with no edges and put
$$
 C(R)=r-1+\min_{e\in E(R)}(C(R_1)+C(R_2))
$$
for the two components of $R-e$. The minimum of $|E(H)|$ over saturated graphs on $R$ is $C(R)$. For the lower bound, delete a host edge of load at least $r-1$. The only uncounted pairs are precisely the pairs internal to the two components, on which saturation persists. For equality take the minimizing division and include the full star at every dividing edge recursively, as in Section 6 of [Forest-exact.md](Forest-exact.md). By normalization the largest irredundant quartet family using prescribed pairs of the fixed host $R$ therefore has size $\binom r2-C(R)$.


## Equality in the universal bound

The argument above also gives a short proof of the equality criterion in [Forest-exact.md](Forest-exact.md). Suppose $|E(H)|=b(r)$, where $b(r)$ is the minimum division cost over all $r$-edge trees. For every host edge $e$, $D(e)\le r-1$, since the two components have saturated restrictions of size at least $b(u)$ and $b(v)$ with $u+v=r-1$. Whenever $D(e)=r-1$, equality holds in the numerical cost recursion at this division, so the two component **vertex** counts lie between $2^{h-2}$ and $2^{h-1}$, where $h=\lceil\log_2(r+1)\rceil$. This follows by completing the division on each side to a binary tree attaining the optimal depth sum. In particular the larger count is at most twice the smaller, so each count is at least $(r+1)/3$.

Assume no common midpoint. For every largest assigned cone, its sweep must attain equality and each outgoing target must itself have an assigned cone of size $B$. Indeed the thick-target estimate at the end of the load proof excludes a thick arrow from a nontight maximizing branch to any branch larger than $B$. A thick target of size $B$ would force a surplus at the initial edge of the nontight maximizing branch, since this initial edge has two contacts in the thick target and is never charged for lack of support. Thus all arrows from maximizing branches are thin. The sweep also cannot stop before $t_i$, since both expensive-branch alternatives then give strictness. Hence each maximizing cone has load $r-1$ at its head. The maximizing branches have positive outdegree and no reciprocal pair, so there are at least three. The component beyond the head of each cone has exactly $B$ **vertices**, forcing $3B\ge r+1$. This contradicts the disjointness of these cones of $B$ edges each in the host of $r$ edges. The common midpoint case gives a star as before.

## All minimizing saturated graphs

There can be equality in the load theorem without any universal vertex. Nevertheless the freedom beyond recursive stars has a simple description.

**Classification.** Choose an optimal recursive edge division for $C(R)$. One may group consecutive divisions on the same retained side when the parts peeled off are disjoint pendant cones of equal size in the host before the group starts, counting each dividing edge within its peeled cone. Instead of the stars between these cones, choose an arbitrary tournament on the cones. For $i\to k$ join every vertex of $T_i$ to the head $t_k$ of $T_k$, and include no other pairs between the cones. All these choices preserve saturation and optimality. Conversely every minimizing saturated graph arises in this way, recursively in the retained core and the interiors of the peeled cones. A group of just one division is permitted.

For clarity, the core is what remains of the host after the group of cones is removed. It is connected, possibly a single vertex with no edges. The cone interior is the connected component beyond the head edge, containing the other $B-1$ edges of the cone of size $B$. Within the group the edges of $H$ consist of all contacts of each head with its own interior and with the core, and the tournament contacts above. This structure is saturated if each remaining subproblem is saturated. A strict interior edge of one cone pairs with a core edge via its head. Between cones $i\to k$ one can use $t_k$ if the endpoint in $T_k$ is not the head, and $t_i$ if only the endpoint in $T_i$ is a nonhead. Pairs of nonincident heads have a core edge between them. For a head paired with a nonincident edge in its own cone or in the core, use that edge's immediate neighbor toward the head. All incident host pairs are included. Each orientation contributes exactly $B$ pairs for each pair of cones, so the cost is unchanged.

For necessity, an optimum has $D(e)\le r-1$ for every edge. Otherwise counting the two restrictions at that edge and the excess load would give strictly more than $C(R)$. If a common midpoint exists, the crossing graph there is connected and has $r-1$ edges. Every crossing pair is incident with the midpoint edge, since a shortest strictly spanning pair would factor through that edge itself and give a triangle. Thus we have a single star and may recurse.

Suppose no common midpoint exists and use the proof above. Write $I$ for the indices attaining the largest assigned size $B$. For **every** $i\in I$ the corresponding sweep gives equality. Indeed a thick arrow from a nontight maximal branch to a branch of size greater than $B$ was shown to give load at least $r$. Each cone used for $W_i$ in the sweep must have size exactly $B$, since any smaller one makes the bound strict. The following details of equality hold at every $i\in I$.

1. The swept edge is $t_i$. In the nonempty sweep, a choice $v<d$ would give strictness. For $u=v$ one has $b_v-b>|F_v|$, and for $u<v$ the loss is zero with $b_v>b$. The crossing graph of the restriction $X_i$ at $t_i$ is a tree on its support, possibly just the isolated head. Otherwise the count would again be strict. As in the common midpoint case, every crossing pair in $X_i$ is therefore incident with $t_i$. In particular every vertex outside $B_i\cup W_i$ hits $t_i$ and no other vertex of $T_i$.
2. The head $t_i$ has precisely $m_i$ contacts in $W_i$. Any additional one is surplus, since the head itself is never charged as unsupported. In particular there was no thick arrow from a maximal nontight branch, as that arrow used its entire target in $W_i$. All arrows from $I$ are therefore thin and stay inside $I$. It follows that $B\ge2$. Otherwise all branches in $I$ are nontight singletons, whereas no arrow can end at a singleton branch by adjacency of the initial host edges.
3. For each arrow $i\to k$ from $I$, the entire $B_i$ lies outside $B_k\cup W_k$, so by item 1 each of its vertices has exactly one contact in $T_k$, namely $t_k$. No vertex of $T_i$ has additional contacts in $W_i$ available to pay for a lack of support. Thus every nonhead of $T_i$ must be supported in $X_i$, hence adjacent to $t_i$. It has no other external contacts outside $W_i$, as those would strictly span $t_i$ in $X_i$. Since $B\ge2$, this forces $i$ to be tight. Its nonheads all belong to $A_i$ and have $h(a)=t_i$, since a contact higher on the root path would strictly span $t_i$ in $X_i$.
4. No lateral branch was removed in forming $X_i$. For any removed $L$, equality would force exactly $|L|=|F_{q_L}|$ contacts from $T_i$ to $L$, one from each member of $F_{q_L}$ and none from the head. Take any child edge $y$ just beyond $t_i$. By item 3 it belongs to $F_{q_L}$ and has a unique contact $z$ in $L$. This nonincident pair can only factor through $t_i$, since $y$ has no higher ancestor contact and no other contact in $L$. This would give the extra contact $t_i z$, a contradiction.

The branches in $I$ form a tournament. Indeed a nonhead of $T_i$ misses every nonsuccessor branch $B_j$ with $j\ne i$, so $j\to i$. Items 1–4 now give precisely the claimed structure. In particular every core edge hits each head and no nonhead. Peel the cones in any order. Each head has load equal to the current number of host edges minus one, since each other surviving cone contributes $B$ contacts independently of orientation. Equality in the cost recursion forces each division to be optimal and all remaining subproblems to be minimizing. This completes the classification by induction.

For example, take three host paths of two edges attached at a common endpoint. Use the whole paths as cones and orient them in a directed triangle. The resulting graph has $9=C(R)$ edges, every head has load $5$ and no vertex of $H$ is universal.


## Independent finite check

The [checker](audit_fixed.py) enumerates every inclusion-minimal saturated graph on every unlabelled host with up to nine vertices. It checks the load assertion, compares minimum size with the recursive division cost and generates the complete set of minimizing graphs independently by grouped divisions and tournaments. The two lists of minimizers agree for each host. The [counts](fixed-audit.csv) show that the first minimizers without a universal vertex occur on seven host vertices.
