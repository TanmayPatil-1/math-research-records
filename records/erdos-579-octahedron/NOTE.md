# How the coefficient approaches 1/16

**LEAN-VERIFIED** · Tanmay Patil · 20 December 2026

OpenAI Codex developed the argument and wrote the proof under Tanmay Patil’s direction. See [the verification record](README.md) and [provenance](NOTICE).

**Theorem.** Fix $d<1/16$ and $c>0$. There are arbitrarily large finite simple graphs $F$ with no copy of $K_{2,2,2}$, at least $dn^2$ unordered edges and independence number below $cn$, where $n=|V(F)|$.

[Jordan with OpenAI Codex](https://conjectures.io/results/e4934265-aa96-4bf5-a3c0-d01153dfcfaa) disproved the original conjecture in 2026 at $3/2048$. The argument below builds on the ideas of Boolean profiles, masking and the five required cross edges described in [the account of that result](https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0579) and [the statement check](https://isitsolved.com/journal/2611.00439/erdos-579-iis-c-2196-statement-checked-against-ehss-1983). The proof here minimizes a penalty over biases and increasing families and constructs both graphs by deterministic edge choices. The [Lean file](Proof579.lean) implements the argument from scratch.

## 1. Where the constant comes from

Take two equally large sets $A,B$ with sparse internal graphs. Each side will have very small independence ratio. Write $I$ for the vertices of an auxiliary graph $G$. A vertex of $B$ projects to $i\in I$. Every vertex of $A$ has a label giving a subset $U$ of $I$. Join across the two sides exactly when $i\in U$.

Give each $i$ a string $v_i$ of $D$ bits. In every position exactly half the vertices have a one. Choose a uniform coordinate $j$ and take all $i$ with $v_i(j)=1$, independently retaining each with probability

$$
p=\frac{k}{2k+1}.
$$

This is a literal finite population of labels. Take all choices of $j$ and of one out of $2k+1$ symbols per vertex of $I$, with $k$ symbols retained. Use equally many copies of every label and every projection vertex. The resulting cross edge count is exactly

$$
\frac p2 |A||B|=\frac p8 n^2.
$$

Choosing $k$ large gives $p/8\ge d$. It remains to allow $p$ arbitrarily close to $1/2$ while enforcing the two graph constraints.

## 2. The five cross edges

Both internal graphs will have no triangles or four-cycles. In a copy of $K_{2,2,2}$, neither side can meet all three parts, since that would give a triangle. Thus a whole part lies in $A$ and a second whole part lies in $B$. The remaining part splits, since placing it wholly on one side gives a four-cycle.

The vertices in $B$ form a path with center and two leaves. The projection into $G$ maps edges to edges and is injective on each neighborhood. Thus its image is a star with distinct leaves $x,y$ and center $b$. Join two labels $U,V$ in the compatibility relation only when no such star in $G$ satisfies

$$
x,y\in U\cap V,\qquad b\in U\cup V.
$$

Indeed, take one vertex from the whole part in $A$ and the vertex of the split part in $A$. They are adjacent. They must both see the two leaves, and the first must see the center. These five cross edges violate compatibility. This argument allows extra edges in the putative copy.

## 3. A uniform bound for incompatible labels

Say a relation **hits** at level $\delta$ if every subset of at least a $\delta$ fraction of the vertices contains a related pair. A pair may be repeated if the relation has a loop. We need the following statement for the labels.

**Mask estimate.** Given $1/4\le p<1/2$ and $\delta>0$, some $\gamma>0$ has the following property. Suppose $G$ has no four-cycle, and the random label $U$ satisfies both conditions below.

1. For every increasing family $H$ of subsets of $I$, $\Pr(U\in H)\le\mu_p(H)$, where $\mu_p$ is independent Bernoulli measure.
2. For each edge $xy$ of $G$, $\Pr(x,y\in U)\le\gamma$.

Then compatibility hits at level $\delta$. The bound is uniform in the number of vertices of $G$.

To prove this, suppose a set $S$ of labels of probability at least $\delta$ has every pair incompatible, including repeated pairs. Let

$$
K=2/\delta,\qquad C=2/(1/2-p).
$$

Over increasing families $H$ and $p\le t\le1/2$, minimize

$$
\mu_t(H)+K\Pr(\ell\in S,\ U_\ell\notin H)-Ct.
$$

The choice exists by compactness and finiteness. For fixed $H$, the value at $1/2$ is strictly below its value at $p$, so a minimizer has $t>p$. The left derivative there is nonpositive, including when $t=1/2$. Differentiating the finite product average gives the sum of the expected coordinate differences of $1_H$. Since $H$ is increasing, these differences are zero or one. Their total expectation is at most $C$.

Comparison with the whole cube bounds the missed probability by $1/K$. Domination and monotonicity in $t$ then give $\mu_t(H)\ge\delta/2$.

For a set $J$ of coordinates, let $g$ be the conditional expectation of $1_H$ given those coordinates. Section 4 gives a $J$ of size at most $R=R(C,\delta/8)$ such that

$$
\mathbb E_t[g(1-g)]\le\delta/8.
$$

Remove from $S$ all labels containing all three vertices of some star with both leaves in $J$. Each pair of distinct leaves has at most one possible center, by absence of four-cycles. Each exceptional event requires selecting both endpoints of one of its edges. The loss in probability is at most $R^2\gamma$. Choose $\gamma$ so that $KR^2\gamma\le\delta/16$.

Take the upward closure $H'$ of the surviving labels' subsets that belong to $H$. It is contained in $H$. Every two of its members intersect outside $J$. Otherwise an incompatibility witness for the two underlying labels has both leaves in $J$, and one of the labels also contains the center. That label would have been removed.

In each fiber over $J$, couple two samples on the remaining coordinates by independently assigning the bit pair $(1,0),(0,1),(0,0)$ with probabilities $t,t,1-2t$. Both marginals have the correct law and their supports are disjoint there. At most one sample is in $H'$. Thus $H'$ has conditional probability at most $\min(g,1/2)$. Since

$$
\min(g,1/2)\le g/2+g(1-g),
$$

we have $\mu_t(H')\le\mu_t(H)/2+\delta/8$. This saves at least $\delta/8$ in measure and costs at most $\delta/16$ in the penalty. The contradiction proves the estimate.

## 4. A short derivation of the approximation estimate

Here are details of the uniform [Friedgut-type estimate](https://doi.org/10.1007/PL00009809) used above. All norms refer to $\mu_t$, with $1/4\le t\le1/2$. Write $D_i f$ for the value with bit $i$ set to one minus the value with that bit set to zero. The operator $T_r$ independently retains each bit with probability $r$ and resamples it otherwise. It preserves the mean, is self-adjoint, and $T_r T_s=T_{rs}$. Single-coordinate calculations followed by telescoping give the variance bound

$$
\mathbb E[(f-\mathbb E[f\mid J])^2]\le\sum_{i\notin J}\mathbb E[(D_i f)^2]
$$

and the smoothing estimate

$$
\|f-T_{s^2}f\|_2^2\le(1-s^2)\sum_i\mathbb E[(D_i f)^2].
$$

For the latter, the loss of squared norm at each coordinate is at most $1-s^2$ times its squared difference in expectation. Other resamplings commute with that difference and contract the norm. Now use $\langle f,T_{s^2}f\rangle=\|T_s f\|_2^2$ and $\|T_{s^2} f\|_2\le\|T_s f\|_2$.

For $0\le r\le1/10$, $\|T_r f\|_4\le\|f\|_2$. On two points with values $a,b$ and mean $m$, put $B=(b-a)^2/100$. Each resampled value $m+e$ has $e^2\le B$ and $\mathbb E e=0$. The estimate

$$
(m+e)^4\le m^4+4m^3 e+8m^2 B+3B^2
$$

suffices since $\mathbb E f^2\ge m^2+4B$. Induct over coordinates, applying this bound on one bit and the triangle inequality in $L^2$ to the mixture of squares on the remaining bits.

For an indicator $u$ of mean $m$, put $V_r=\|T_r u\|_2^2$. Self-adjointness and Cauchy–Schwarz give $V_r^2\le m V_{r^2}$. For $r\le1/10$, put $w=T_{r^2}u$. Then $V_r=\mathbb E[uw]$, and applying Cauchy–Schwarz twice gives

$$
V_r^4\le m^3\mathbb E[w^4]\le m^3 V_r^2.
$$

Thus $V_r^2\le m^3$. Repeated squaring of any fixed $0\le r<1$ brings it into this range. Consequently, for every $\beta>0$ some $\lambda>0$ gives $V_r\le\beta m$ whenever $m\le\lambda$, uniformly in dimension and bias.

Apply this with $f=1_H$, $u=D_i f$ and $r=s^2$. Keep the coordinates with $\mathbb E D_i f>\lambda$, at most $C/\lambda$ of them. Since $D_i T_r f = r T_r D_i f$, the variance bound for $T_r f$ off these coordinates is at most $\beta C$. Combining this with the smoothing estimate and contractivity of conditional expectation bounds the error for $f$ by

$$
6(1-s^2)C+3\beta C.
$$

Choose $s<1$ close enough to one and $\beta>0$ small enough to get the required $\delta/8$.

## 5. A supply of bit strings

Use every string of length $D$ equally often. Relate two strings when they are both one in at most $\gamma D$ positions. This relation hits at level $\delta$ for large $D$.

Indeed, if $S$ were an unrelated family of measure at least $\delta$, define $f(y)$ to be the minimum overlap of $y$ with a member of $S$. It is larger than $\gamma D$ on $S$ and zero at the bitwise complement of every element of $S$. Each coordinate changes it by at most one, so its variance is at most $D$ by Section 4. Pairing each string with its complement gives $\delta(\gamma D)^2\le4D$. Choose $D>4/(\delta\gamma^2)$.

Lift this relation to $G$ as in Section 6. Each vertex keeps the string of its original fiber, and every fiber has equal size. The labels of Section 1 are subsets of an independent Bernoulli-$p$ sample, giving domination. Both endpoints of an edge can be selected only if the chosen coordinate is a common one. Thus the second hypothesis in Section 3 holds as well.

## 6. Two finite graph constructions

All greedy counts in this section use ordered pairs for candidate edges. After insertion we forget their orientation. The cross edges counted in Section 1 are each counted once.

**Greedy estimate.** Suppose that for every set $S$ in a prescribed family of subsets of an $n$-element vertex set, at least a fraction $q>0$ of the available pairs lie in $S$. Assume this holds after every permitted sequence of insertions up to the required budget, with the supply nonempty and used pairs excluded. Choose an integer $k$ with $(1-q/2)^k<1/2$. If $e_S$ is the number of inserted pairs in $S$, the potential $\sum_S 2^{-e_S}$ can be reduced by a factor at most $1-q/2$ at each step, by averaging over the available pairs. It starts at most $2^n$. After $k(r+1)n$ steps it is below $2^{-rn}$, so every such $S$ contains more than $rn$ inserted pairs. Here $r$ is a nonnegative integer.

**First lift.** Start with a symmetric relation on $h$ labels hitting at level $\delta$. Replace each label by $m$ vertices, with $n=hm$. Any set of size at least $2\delta n$ has at least $\delta h$ fibers containing at least $\delta m$ of its vertices. Hence it contains at least $\delta^2 m^2$ candidate pairs that project to related labels. This works even for a related label paired with itself.

Choose $0<q\le1$ with $2qh^2\le\delta^2$, then choose $k$ as above. To obtain a simple graph without triangles or four-cycles, skip pairs already joined by a walk of length at most three, including zero. Keep maximum degree at most $\Delta$ by skipping endpoints with degree at least $\Delta-1$. Choose $(\Delta-1)q\ge8k(r+1)$ with $\Delta>1$. The sum of degrees bounds the number of skipped endpoints by $qn/4$. Pairs involving them cost at most $qn^2/2$. Short walks cost at most $n(1+\Delta+\Delta^2+\Delta^3)$, at most $qn^2/2$ for sufficiently large $m$. The greedy estimate applies throughout. Its $k$ is independent of $r$. This constructs the graph $G$ from Section 5 with more than $rn$ edges in every set of size at least $2\delta n$.

**Second lift.** Write $h=|I|$ for the new order of $G$. Replace each vertex by $m$ vertices, this time for *any* $m\ge1$. Candidate pairs project to the selected ordered edges of $G$. Their total is at most $2krhm^2$ for $r\ge1$. Each set of size at least $3\delta hm$ has at least $2\delta h$ fibers with at least $\delta m$ members. Thus it contains at least $rh\delta^2m^2$ candidate pairs.

Choose $0<q'\le1$ with $4kq'\le\delta^2$ and the corresponding greedy constant $k'$. Choose $r$ in the first lift large enough that $q'kr\ge2k'$. Exclude a candidate whenever either endpoint already has a neighbor above the other endpoint's projection. Each earlier edge rules out at most $4m$ pairs. During $k'hm$ insertions these exclusions cost at most $4k'hm^2$. A fraction at least $q'$ of the remaining pairs lies in every required set. With zero as the new edge quota parameter, the greedy estimate produces the graph on $B$ hitting at level $3\delta$. The projection is injective on neighborhoods. This also prevents triangles or four-cycles upstairs, since any such cycle would project to one downstairs.

## 7. Assembly and scope

Take $\delta=\min(c/3,1/3)$. Select $p$, then $\gamma$, then $D$, and make the first lift of the strings with the edge quota required by the second lift. Now the labels of $A$ are fixed. Section 3 gives a symmetric relation on them hitting at level $\delta$. Use the first lift on these labels with $r=0$ to produce the graph on $A$ hitting at level $2\delta$.

If there are $L$ labels and $h$ projection vertices, give each label $hm$ copies and each projection vertex $Lm$ copies. The second lift works at this size for $B$, while $m$ can be chosen as large as needed for $A$ and $N$. The independence number is below $2\delta|A|+3\delta|B|\le cn$. Sections 1 and 2 give the edge count and forbidden subgraph assertions.

In the convention $\theta(H)=\lim_{\epsilon\downarrow0}\limsup_{n\to\infty}\mathrm{RT}(n,H,\epsilon n)/n^2$, the theorem gives $\theta(K_{2,2,2})\ge1/16$. [Erdős, Hajnal, Sós and Szemerédi, Theorem 1 and p. 72](https://doi.org/10.1007/BF02579342) give the upper bound $1/8$. The proof file establishes the finite quantified lower bound, from which this limiting consequence follows. The exact density remains undetermined by these arguments.

## Lean guide

All declarations except the final disproof below are in `Octa`. The source imports just the pinned Formal Conjectures module.

| Part | Main declarations |
| --- | --- |
| Resampling and smoothing | `poincare`, `smooth_loss`, `bonami`, `small_energy`, `bounded_masks` |
| Intersection and minimizing the penalty | `Meets.coupling`, `avg_deriv`, `choose_mask`, `mask_lemma` |
| Label sampling | `profile_bound`, `screen_dom`, `screen_rare`, `screen_density`, `cube_hits` |
| Graph lifts | `Budget.select`, `Sparse.insert`, `first_lift`, `second_lift`, `robust_lift` |
| Exclusion and edge count | `no_pattern`, `Matched.free`, `Matched.edges`, `Matched.indep` |
| Final assembly | `balanced_lift`, `from_bits`, `density`, `octahedron_density`, `OMA.disproof` |
