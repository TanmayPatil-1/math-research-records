# Three weighted recursions for cyclic two-hop covers

> **Working draft · 29 December 2026.** This argument is awaiting review. See the [scope and open questions](../README.md) before using it.

All logarithms have base two. An *input* consists of a finite cyclic order of active vertices and hubs, and oriented incidences between actives and hubs, with at most one direction for each incidence. Every ordered pair of distinct active vertices $x,y$ needs a witness, a hub $h$ on the open clockwise arc from $x$ to $y$ with $x\to h\to y$. Let $d(x)$ be the number of incidences at $x$.

**Theorem.** There is a number
$$
 q=0.65539889038978823011\ldots,\qquad
 \gamma=-1/\log q=1.64054141503609\ldots
$$
such that for every $t\in(q,1)$ some finite input satisfies $\sum_x t^{d(x)}>1$.

The [cyclic polygon conversion](../post-pair/Cyclic-frames.md) then gives
$$
 \limsup_{n\to\infty}\frac{\sigma(n)}{n\log n}\le\gamma ,
$$
where $\sigma(n)$ counts the fewest edges including the boundary in a saturated triangulation-free graph on a convex $n$-gon. The same upper bound holds for $(\binom n2-I(n))/(n\log n)$ in the limit superior, where $I(n)$ is the largest minimally incompatible quartet family. This second implication uses the [correspondence for cyclically consecutive pairs](Polygon-saturation.md).

The proof below uses three finite incidence tables. The smaller [one-template construction](Cyclic-codes.md) gives $1.6874242704\ldots$ by a direct recurrence.

## 1. Substitution at a pair of adjacent active positions

A *marked input* has a hub $e$ such that, reading clockwise after $e$, the active vertices form two nonempty consecutive groups $L,R$, with $e\to L$ and $R\to e$. Hubs may be interleaved arbitrarily. The directed four-cycle $L\to h\to R\to e\to L$ with singleton groups is an example. Reflecting the circular order and reversing all incidences gives another marked input with the group weights exchanged.

A *template* has the same form, but its active positions are slots. Some disjoint pairs of slots $(x,y)$ are designated, each consecutive in the active order with $x$ first. No active slot intervenes, but hubs may intervene. All witness conditions must hold except for the single ordered demand $x\to y$ at each such pair. In particular $y\to x$ has a witness, say $h$.

**Substitution lemma.** For each designated pair independently choose any marked input. Replace the slot $x$ by the prefix $L$ of that input and $y$ by its suffix $R$. Every vertex in one group inherits all the incidences of the slot that it replaces. Keep the child input's incidences, identifying its marked hub with $h$. All other child hubs are new and private to that input. The result is a marked input. A child vertex replacing a slot of degree $d$ gains exactly $d-1$ incidences.

*Proof.* Read the child after its marked hub and cut the remaining list just before the first suffix active vertex. Put the two pieces at $x$ and $y$ in their own order, keeping the template's intervening hubs between them. The witness $h$ lies outside the open arc from $x$ to $y$, so the induced order on the child, including its identified marked hub, is preserved. The only contact repeated at any child vertex is at $h$ and the roles agree, because $y\to h\to x$. This proves the gain in degree.

The child witnesses cover all ordered pairs inside that child. Every pair with endpoints in different children or with a singleton slot inherits the template witness in the correct arc. Several child inputs may identify their marked hubs with the same original hub without creating any conflicting incidence. The marked hub of the template keeps its directions on the expanded groups. This proves the lemma. $\square$

## 2. Three weight functions

For $j=0,1,2$ and fixed $0<t<1$ define
$$
 W_j(P)=\sum_{x\in L(P)}t^{d(x)}+t^j\sum_{x\in R(P)}t^{d(x)} .
$$
At template $j$, a slot of degree $d$ has effective exponent $d$ in the prefix and $d+j$ in the suffix. A singleton slot contributes the corresponding power of $t$. For a designated pair subtract one from both effective exponents to get $a,b$. By reflecting the child when $a>b$, the total contribution of that child is
$$
 t^{\min(a,b)} W_{|a-b|}(P).
$$
The templates will use only differences $0,1,2$.

Start with $P_{0,0},P_{1,0},P_{2,0}$ all equal to the directed four-cycle. At step $k+1$, form $P_{j,k+1}$ from template $j$ by placing a fresh copy of $P_{|a-b|,k}$, reflected if necessary, at each designated pair. Thus
$$
 U_k=(W_0(P_{0,k}),W_1(P_{1,k}),W_2(P_{2,k}))^\top
$$
obeys an affine recurrence.

## 3. Explicit tables

Each table is in clockwise order. The first symbol specifies the group. A plus followed by a minus designates a pair. An asterisk denotes a singleton. The next two columns list outgoing and incoming hubs. The final column lists the hubs encountered strictly after that slot and before the next, in order, with a dot for an empty gap. Hub names are local to their own table. In particular the final gap of template 1 contains the marked hub $i$ followed by $a$.

~~~text
TEMPLATE 0 l
L+ abdfg ehijl .
L- abefg hijl a
L+ bdfgi aehjl .
L- befgi ahjl b
L+ adfgi bhjl c
L- dfgj behl d
L+ efgj bdhkl .
L- efgjk bdhl e
L+ abfgi dehjl .
L- bfgj dehl f
L+ gh efl .
L- egh fl g
L+ fh gl .
R- hl gi h
R+ il gh .
R- gil fhj i
R+ gjl cfhi .
R- cgjl fhi j
R+ fgl ahij .
R- afgl bhij kl

TEMPLATE 1 i
L+ bef dgi .
L- bd gi b
L+ dg bfi c
L- dfg bei d
L+ efg abdi .
L- aefg bdi e
L+ bfg cdei .
L- bcfg dei f
L+ beg dfi .
R- gi dfh g
R+ hi dfg .
R- fhi bdg h
R+ di bgh .
R- bfi degh ia

TEMPLATE 2 h
L+ abcf degh .
L- adf egh a
L* bcef adgh b
L* cdef abgh c
L* bdef acgh d
L+ aef cdgh .
L- acef bdgh e
L* fg aeh f
L+ eg afh .
L- ag fh g
R+ h fg .
R- fh aeg h

~~~

A direct check of the tables uses only the following test. Number the slots from $0$ in the displayed order and let $g(h)$ be the index of the row listing $h$ in the last column. For slots $x\ne y$ in a table of $m$ rows check for an outgoing hub of $x$ that is incoming at $y$ and satisfies
$$
 (g(h)-x)\bmod m < (y-x)\bmod m.
$$
The three tables have $20,14,12$ slots, with $10,7,4$ designated pairs. The test succeeds for all $370,175,128$ required ordered pairs respectively. In order down each table one possible list of the reverse witnesses at the designated pairs is

~~~text
0    e e j k j e l g c a
1    d f a c i f b
2    d c a f
~~~

For a reproducible full verification see [check_templates.py](check_templates.py), which reads [the identical tables](template-codes.txt). It also constructs the first three iterations and verifies every ordered pair of the expanded inputs.

The pairs give the following $(\min(a,b),|a-b|)$ in order.

~~~text
0    (8,1) (8,1) (7,1) (8,0) (7,2) (4,0) (3,0) (3,2) (6,0) (6,1)
1    (3,2) (4,1) (6,0) (6,0) (5,0) (5,1) (5,2)
2    (5,2) (6,1) (3,1) (4,2)
~~~

Together with the four singletons of template 2 this gives
$$
 U_{k+1}=M(t)U_k+v(t),
$$
where
$$
 M(t)=
 \begin{pmatrix}
 t^3+t^4+t^6+t^8 & t^6+t^7+2t^8 & t^3+t^7 \\
 t^5+2t^6 & t^4+t^5 & t^3+t^5 \\
 0 & t^3+t^6 & t^4+t^5
 \end{pmatrix},\qquad
 v(t)=\begin{pmatrix}0\\0\\t^5+3t^8\end{pmatrix}.
$$

## 4. The coefficient

For $0\le t\le0.656$, with $w=(100,81,68)^\top$, direct substitution gives
$$
 M(t)w\le M(0.656)w<(98,80.4,51)^\top<0.995 w .
$$
Consequently the powers of $M(t)$ tend to zero uniformly there, by comparing each column with a multiple of $w$. The unique fixed vector
$$
 U(t)=\sum_{i\ge0}M(t)^i v(t)=(I-M(t))^{-1}v(t)
$$
is continuous. Its first coordinate is strictly increasing, since the power series has nonnegative coefficients and at least one positive term of positive degree.

Write the rows of $M$ as $(a,b,c)$, $(d,e,f)$ and $(0,g,h)$, and put $y=t^5+3t^8$. Then
$$
 U(t)_0=\frac{y(bf+c(1-e))}
 {(1-a)((1-e)(1-h)-fg)-bd(1-h)-cdg}.
$$
At $t=0.655$ this lies between $0.969$ and $0.970$, and at $0.656$ between $1.049$ and $1.050$. Define $q$ to be the unique solution $U(q)_0=1$ in that interval. Exact rational substitution gives
$$
 65539889038978823011 < 10^{20} q < 65539889038978823012 .
$$

For each $q<t\le0.656$, $U_k$ tends to $U(t)$ from any starting vector, so for large enough $k$ the total weight of the ordinary input $P_{0,k}$ is strictly greater than one. For larger $t$ use an input already working at $0.656$. This proves the theorem.

To see the asymptotic implication, fix $u>\gamma$ and choose $t=2^{-1/u}$. Substituting copies of one ordinary input at every active vertex of another and inheriting the outer incidences multiplies the total weights. The conversion to a polygon frame adds nine incidences per active vertex. Applying it once after taking a sufficiently large fixed product power gives a frame with total weight still at least one. The unequal-charge recursion in [the conversion proof](../post-pair/Cyclic-frames.md) therefore gives $\sigma(n)\le u n\log n+O_u(n)$. Let $u$ decrease to $\gamma$ after taking the limit superior.

A [longer set of tables and a rational certificate](Rational-template.md) improve this upper coefficient to $1.63811039925$.
