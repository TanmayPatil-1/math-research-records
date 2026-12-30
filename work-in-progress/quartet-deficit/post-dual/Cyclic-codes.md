# Cyclic two-hop covers with a persistent last hub

> **Working draft · 29 December 2026.** This argument is awaiting review. See the [scope and open questions](../README.md) before using it.

Write $\log=\log_2$. The following two-hop system can be used as the input of [the cyclic polygon construction](../post-pair/Cyclic-frames.md). A cyclically ordered collection of active vertices and hubs is equipped with oriented active-hub incidences. An incidence never has both directions. Each ordered pair $x,y$ of distinct active vertices must have a witness, a hub $h$ strictly on the clockwise arc from $x$ to $y$ with $x\to h\to y$. Write $d_x$ for the number of incidences at $x$.

**Theorem.** For any real $u>\gamma$ there is a finite cyclic cover with
$$
 \sum_x 2^{-d_x/u}>1,
 \qquad
 \gamma=-1/\log q=1.68742427041755\ldots ,
 \qquad q^3+3q^4+q^5=1,\quad 0<q<1 .
$$
In particular, by the conversion and unequal-charge recursion in [Sections 2–7 of the cyclic polygon construction](../post-pair/Cyclic-frames.md), the minimum number $\sigma(n)$ of edges in a saturated triangulation-free convex geometric graph containing the boundary cycle satisfies
$$
 \limsup_{n\to\infty}\frac{\sigma(n)}{n\log n}\le\gamma .
$$
The corresponding asymptotic upper bound for the deficit $\binom n2-I(n)$ of minimally incompatible quartets follows from [the blocker correspondence](Polygon-saturation.md). Only cyclically consecutive prescribed pairs are needed.

## 1. Construction

Keep a distinguished last hub $e$, preceded by a list of active vertices in two nonempty consecutive groups $L,R$, with other hubs interleaved. Require $e\to L$ and $R\to e$ throughout. Start with a directed four-cycle $L\to h\to R\to e\to L$, each group a singleton.

Retain every old incidence and the order of the old vertices. Introduce four active vertices $u,v,w,z$ and four hubs $a,b,c,d$ in the following clockwise order, where the old hubs other than $e$ stay interleaved among $L,R$.
$$
 u,\ a,\ v,\ b,\ L,\ R,\ c,\ w,\ d,\ z,\ e .
$$
An entry lists hubs with the specified role. On old vertices, the incidences with $e$ are already present and are shown in parentheses.

| Vertex | Sends to | Receives from |
|---|---|---|
| $u$ | $a,b$ | $c,e$ |
| $v$ | $b,c$ | $a,e$ |
| $L$ | $a,c$ | $b,(e)$ |
| $R$ | $c,(e)$ | $b,d$ |
| $w$ | $d,e$ | $b,c$ |
| $z$ | $b,e$ | $a,c,d$ |

The new groups are $(u,v,L)$ and $(R,w,z)$. They retain the required directions at $e$. Every row uses distinct hubs in the two roles. A witness table for all ordered pairs touching a new vertex is given below. The row is the source. A dash means the old cover applies or the source equals the target.

| From / to | $u$ | $v$ | $L$ | $R$ | $w$ | $z$ |
|---|---|---|---|---|---|---|
| $u$ | – | $a$ | $b$ | $b$ | $b$ | $a$ |
| $v$ | $c$ | – | $b$ | $b$ | $c$ | $c$ |
| $L$ | $c$ | $a$ | – | – | $c$ | $c$ |
| $R$ | $c$ | $e$ | – | – | $c$ | $c$ |
| $w$ | $e$ | $e$ | $e$ | $d$ | – | $d$ |
| $z$ | $e$ | $e$ | $e$ | $b$ | $b$ | – |

All listed hubs lie in the required open clockwise arcs. For example $L\to a\to v$ uses the part of the circular order passing through $e$, and $z\to b\to R$ does the same. The old witnesses stay valid. This proves the recursion.

## 2. Evaluation

After $k$ steps there are $4k+2$ active vertices. Every step adds three incidences to each old active vertex and creates four new charges $4,4,4,5$. For $0<t<1$ the total weight $W_k(t)=\sum t^{d_x}$ satisfies
$$
 W_0(t)=2t^2,\qquad
 W_{k+1}(t)=3t^4+t^5+t^3 W_k(t),\qquad
 \lim_{k\to\infty} W_k(t)=\frac{3t^4+t^5}{1-t^3}.
$$
This limit exceeds one exactly when $t>q$. The root exists and is unique by strict monotonicity. Taking $t=2^{-1/u}$ proves the theorem.

For clarity on how the conversion incurs no additional asymptotic coefficient, substitute a copy of one input at every active vertex of another and inherit every external incidence on each vertex of the copy. Old ordered pairs between distinct copies use the original witnesses, and pairs internal to a copy use its own witnesses. The weight of a product is the product of the weights. If a conversion incurs nine extra incidences per active vertex, apply it once to a sufficiently large fixed power to make $t^9 W_k(t)^h>1$. The unequal-size recursion of the cited proof then applies for this fixed $u$. Let $u$ approach $\gamma$ only after taking the large-polygon limit.

## 3. Independent finite check

The adjacent script [check_cyclic.py](check_cyclic.py) constructs the tables, verifies every ordered pair after each iteration and checks the exact multiplicities of the charges. It brackets the root by integer arithmetic and computes the displayed decimal as a numerical aid. The argument in Sections 1–2 is independent of the script.

