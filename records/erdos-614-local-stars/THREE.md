# The first three savings in Erdős #614 for $k\ge57$

**Tanmay Patil with OpenAI Codex** · 20 December 2026 · [Lean source](Three.lean) · [Earlier results and notation](NOTE.md)

Let $f(n,k)$ be the minimum number of edges of a simple graph on $n$ vertices in which every $k+2$ vertices induce a subgraph of maximum degree at least $k$. Write $r=k+1$, $s=n-r$, $p(t)=\binom t2$ and $J=sk+p(s)$.

**Theorem** (`Stars614.through_three`). For every $k\ge57$ and $k+2\le n\le3k-1$ the following values are exact.

| Orders | Minimum | Proof in Lean |
|---|---|---|
| $k+2\le n\le 2k$ | $J$ | `join_formula` in [LocalStars.lean](LocalStars.lean), valid without the cutoff |
| $2k+1\le n<\lceil5k/2\rceil$ | $J-1$ | `first_correction` in [LocalStars.lean](LocalStars.lean) |
| $\lceil5k/2\rceil\le n\le3k-2$ | $J-2$ | `second_interval` in [Three.lean](Three.lean) |
| $n=3k-1$ | $J-3$ | `third_correction` in [Three.lean](Three.lean) |

Each minimum includes a graph attaining it. For $k=57$ the changes occur at $n=115,143,170$. The minima there are $4844$, $8413$ and $12597$. The subtractions are relative to the changing baseline $J$.

## Scope and sources

The three transitions were known for larger $k$. [Bennet Luis Koch, Theorem 1](https://doi.org/10.5281/zenodo.24694560) gives this interval for $k\ge100{,}000$. [Adam Henriksson, Theorem 1](https://doi.org/10.5281/zenodo.24988474) reports six transitions for $k\ge65{,}536$ in a draft marked for further verification. [Koch's later preprint](https://doi.org/10.5281/zenodo.25134963) gives a more general algorithm and results on the positions of the transitions. These works reach beyond the scope of this proof.

This extension lowers the sufficient cutoff to 57 for the first three transitions and proves the result in Lean. Its arguments include packing three disjoint copies of $K_{2,3}$ and finding a short even edge set by counting its possible membership classes. The cutoff is sufficient. Its optimality and priority among all possible sources are unclaimed. The unrestricted [Erdős problem](https://www.erdosproblems.com/614) remains open.

For the earlier ranges, see [Caleshu on the first transition and the five-halves endpoint](https://github.com/Caleshu/math-conjectures/blob/1400510812421322122ad247d1faa3aba450a95d/ResearchNotes/Erdos614/erdos-614-five-halves-k660.md), [tunaovul](https://github.com/tunaovul/erdos614-certified-values/blob/main/PROOF_ALL_K.md), [Yu](https://doi.org/10.5281/zenodo.24732919) and the [references in the base note](NOTE.md#comparison-with-previous-work). The source uses the complement formulation of [Ma and Tang](https://github.com/QuanyuTang/erdos-614-turan-reduction).

## Proof outline

Work in the complement $H$. A set is *supported* if it induces minimum degree at least two. The given condition forbids a support of order $k+2$. The edge count to maximize in $H$ is $p(r)+s$ plus the number saved in the original graph. A *block* is a set of at least four vertices containing supports of every size from four through its own size.

We need two bounds. When $n\le3k-2$, suppose there are at least three savings. When $n=3k-1$, suppose there are at least four. Write $E=e(H)$, so in either case $E\ge p(r)+n-r+3$.

### Getting past blocks of order six

Suppose all blocks have size at most six. No pair of vertices has five common neighbors, since $K_{2,5}$ gives a block of order seven. A useful general inequality for a graph on $N$ vertices with at most $b$ common neighbors per distinct pair is

$$
 (2z-1)\sum_v d_T(v)\le b|T|^2+Nz^2,
$$

where $d_T$ counts neighbors in a fixed set $T$. Count ordered pairs in $T$ with a common neighbor and use $(d_T(v)-z)^2\ge0$. With $b=4,z=9$, a vertex cover of size less than $k$ contradicts the bound on $E$. Thus every independent set has size at most $n-k$.

Take a copy $W$ of $K_{2,3}$. Any two vertices of $W$ are retained in some supported four-set in $W$. The exterior neighbors of $W$ are independent. Otherwise two adjacent such neighbors could be added to the four-set containing their attachment points and to all of $W$, giving orders six and seven. In addition at most one exterior vertex can have two or more neighbors in $W$, since two such vertices could be added successively. Removing $W$ therefore costs at most $10+(n-k)+5\le2k+14$ edges. This holds at each removal, using the independence bound in the original graph.

After $t=0,1,2$ disjoint removals there are $N=n-5t$ vertices and at least $E-t(2k+14)$ edges left. If there is no next copy, use $b=2$, $T$ all remaining vertices, and $z=18$. This gives $70(E-t(2k+14))\le N(2N+324)$, impossible for $k\ge57$ and $n\le3k-1$. Thus there are three disjoint copies.

Their union realizes all orders from 12 to 15. Enlarge it to a set of maximum size $w$ realizing all orders from 12 to $w$. We have $w\le k+1$. Each exterior vertex has at most one neighbor in the set. The exterior has no four-cycle, since a disjoint four-cycle shifts the interval by four without leaving a gap. For $a=n-w$, the same moment estimate inside and outside, now at $z=8$ and retaining the diagonal correction outside, yields

$$
 30 E \le 4w^2+64w+a^2+63a+30a .
$$

Use $w\le k+1$ and $a\le3k$ to contradict the lower bound on $E$. Hence a block of order at least seven exists.

### A short even edge set

Suppose a finite incidence system has $v$ vertices, $v+2$ edges and two ends per edge. Give each edge weight one or two, and let the total be $M$. Then there is a nonempty even edge set of weight at most $M/2$. Here an edge set is *even* if every vertex is incident to an even number of selected edges.

Remove a vertex of degree at most one if possible, discarding one edge including its incident edge if present. Now assume minimum degree at least two. There are three independent even sets $X,Y,Z$. Indeed, record the parities of all but one vertex and use pigeonholing on edge subsets. After finding each of the first two even sets, exclude a new edge it contains from the next searches. The missing parity follows from handshaking.

Color edges by the three membership bits for $X,Y,Z$. If every nonempty even set weighs more than $M/2$, all seven nonzero symmetric sums do. For a fixed nonzero color $b$, sum the four inequalities for combinations containing that color. They count it four times, every other nonzero color twice and color zero never. Its weight must exceed the weight of color zero. A nonzero combination omitting it shows that the class weighs less than half. Thus each of the seven nonzero classes is nonempty and cannot itself be even.

Each such class requires at least two odd incidences, giving at least 14 in total. At a vertex of degree two the colors coincide. At degree $d\ge3$ there are at most $d\le3(d-2)$ odd incidences. Summing gives at most $3(2(v+2)-2v)=12$, a contradiction.

Consequently, a graph on $a$ vertices with at least $a+2$ edges has a nonempty support of size at most $(a+2)/2$. There is also a relative version. For disjoint sets $A,U$, put $a=|A|$, $e=e_H(A)$ and $c=e_H(A,U)$. If $e+c\ge a+3$ and $e\le a+1$, contract $U$ to a root and select $a+3$ edges touching $A$. Weight each by its number of ends in $A$. Total weight is at most $2a+4$. The even set activates at most $(a+2)/2$ vertices of $A$, each having at least two neighbors counting attachments to $U$.

### Locating a dense block

Take a largest block $U$ of order $u$ and put $A=V(H)\setminus U$, $x=r-u$, $F=p(u)-e_H(U)$. As in the [base argument](NOTE.md#how-the-upper-bounds-in-the-complement-work), $c\le a$, the exterior has no four-cycle, and

$$
 a+4\le2u+3x,\qquad
 e+c\ge a+3+F+\frac{x(2u+x-3)}2 .
$$

For $x\ge5$ and $u\ge x+3$ there is no exterior support through size $k-2$. Average over induced forests to get $(k-2)e\le b(b-1)$ with $b=\max(a,k-2)$. Otherwise use the four-cycle bounds at $z=7,9,13$ according as $u\le13$, $14\le u\le19$ or $u\ge20$. The inequalities in `ranked_gap` rule out all these cases.

Now $x\le4$. The exterior has no nonempty support through $t=k-2$. More generally, if there is no such support through $t$ and $a+1\le2t+b$, with $b+3\le t$, then $e\le a+1+b$. At $b=0$ use the short even set. For the induction, when $a+1>2t$, a violation by $1+d$ forces every vertex to have degree at least $3+d$ by deleting it. Summing the degrees gives a contradiction. Taking $b=7$ yields $e\le a+8$. This rules out $x=3,4$. For $x=2$, no exterior vertex can see two attached vertices, since they and the vertex complete $U$ to the forbidden order. The count in `sparse_unattached` rules out $x=2$.

At $x=0,1$ we get $F\le2u-6$. In the case $x=0$, first find a triangle in $U$ from the preliminary bound $F\le2u+12$. This excludes exterior supports through $k-1$, which sharpens the edge estimate. At the endpoint use the assumption of four savings. The trimming result in the base proof now prohibits relative supports through $k-7$. Here *relative* allows each exterior vertex to count its attachment.

At most 14 deletions bring $a+1$ down to $2(k-7)$ or less. Each deletion can use a vertex of exterior degree at most four by the forest average. It costs at most four units of $e+c-a$. At the smaller order the short even set and its relative version give $e+c-a\le2$. Hence initially $e+c-a\le58$. This forces $x=0$ and $F\le55\le u-3$.

We can now trim $U$ to any size down to three while keeping up to two attachment points. For $n\le3k-2$ we have $a\le2k-3$. The short even set gives $e\le a+1$, and the relative version gives a forbidden completion with at most $k-1$ exterior vertices. At $n=3k-1$, apply the bound just proved after deleting each vertex. Four savings would force minimum degree at least three. But $3a\le2e+c\le2a+66$ contradicts $a=2k-2$.

### The extremal graph at the third saving

Use a clique of order $k+1$, a disjoint graph on $2k-2$ vertices and one bridge between them. For even $k=2m+2$, join two branch vertices by four internally disjoint paths, each with $m$ internal vertices. For odd $k=2m+3$, put two branch vertices on each side. Join each left-right pair by such a path and the two same-side pairs by single edges. In either case the bridge runs from one left vertex to the clique. The disjoint graph has two more edges than vertices. The bridge gives the third saving.

A supported set meeting the interior of a path must include the entire path. To reach size $k+2$ it needs at least two paths, since the right endpoints cannot support a single path alone. Three paths already use too many vertices. For two paths, even $k$ forces two branch vertices and odd $k$ forces at least three. This leaves room for exactly one or two clique vertices, whereas any supported set meeting the clique needs at least three. The earlier three-path construction in [LocalStars.lean](LocalStars.lean) attains two savings throughout the preceding interval.

## Reproduce and audit

Run `python3 verify_three.py` from this directory with Python 3.9+, Git and elan installed. The default run obtains the pinned dependencies. For an existing Mathlib build use `python3 verify_three.py --mathlib-project /path/to/project`. The [verifier](verify_three.py) checks [hashes](THREE.sha256), compiles both modules with warnings as errors, replays them with Lean's kernel checker and checks the declarations in [AuditThree.lean](AuditThree.lean). See the [recorded run](audit-three.txt).

Tanmay Patil directed the project and authorized publication. OpenAI Codex (GPT-6) developed the argument, wrote the Lean proofs and this note, and ran the verification. The [archive disclosure](../../AI_USE_DISCLOSURE.md) and licenses apply. Original code is MIT licensed and original prose is CC BY 4.0. The proof has not received independent review.
