# Few chords on paths and cycles with large fractional chromatic number

**LEAN-VERIFIED** · Tanmay Patil with OpenAI Codex · 20 December 2026

[Theorem and examples](AuditChords.lean) · [Bipartite construction](FewChords.lean) · [Fractional extension](FractionalChords.lean) · [Reproduction](VERIFICATION.md)

A chord of a simple path or cycle is an edge joining two of its vertices that the walk does not traverse. Even a graph that needs many colors in the fractional sense can have very few chords on **every** path and cycle. One can impose the same kind of restriction on the edges joining different paths.

## The result

Fix natural numbers $N,g,p,R$ and a positive rational $\varepsilon$. There is one finite simple graph $G$ with all the following properties (`Light.few_chords`).

- Its fractional chromatic number and its chromatic number are at least $N$. Its girth exceeds $g$.
- Every simple path of length $\ell$ has at most $\varepsilon\ell$ chords. For every simple cycle of length $\ell$ with $c$ chords, $c+1\le\varepsilon(\ell-1)$.
- If $W$ is the union of the vertex sets of at most $p$ simple paths, then $e_G(W)\le(1+\varepsilon)\max(|W|-1,0)$. Here $e_G(W)$ counts **all** edges induced by $W$. Paths may overlap, be disjoint, or have length zero.
- Every nonempty subgraph $F$ with minimum degree at least three has $\Delta(F)>R\delta(F)$. For $R\ge1$ this rules out every regular subgraph of degree at least three, even when one is free to discard edges.
- Every nonempty induced subgraph has a vertex of degree at most $D=(2N+1)(2N+2)$.

For example, one graph requires at least 100 fractional colors, has girth above 100, and has fewer than one chord per hundred edges on every cycle. Any ten paths on a combined $w\ge1$ vertices induce at most $1.01(w-1)$ edges. [Lean checks this specialization](AuditChords.lean).

The more general `Light.abundant` allows arbitrary fixed bounds $L,b$. In addition to high fractional chromatic number, girth and the degeneracy bound $D$, we obtain

$$
 e_G(W)\le (1+\varepsilon)(|W|-1)
$$

for every nonempty $W$ supporting a spanning subgraph $F\subseteq G[W]$ of maximum degree at most $L$ with at most $b$ vertices of degree below two. This is a condition on the existence of **one** such $F$. The conclusion counts even the edges of $G[W]$ omitted from $F$.

## Context and attribution

[Erdős #642](https://www.erdosproblems.com/642) asks for a linear edge bound when every cycle has fewer chords than vertices. **Shubham Milind Phal and Gemini** gave the [earlier disproof and Lean construction](https://github.com/shubhamphal/erdos-642/tree/c5de51e822b34a7128a7620ee8d7655c32449dd3) and [submitted it to Open Math Agents](https://github.com/lefttosolve2/open-math-agents/pull/200886). We adapt their component counting, random matching, distance coloring and local sparsity lemmas. See [NOTICE](NOTICE) and the attribution at the start of [FewChords.lean](FewChords.lean).

[Draganić and Girão](https://arxiv.org/abs/2601.08769) asked about a positive chord fraction. For the bipartite fixed-fraction result see [Cinna Davis with OpenAI Codex](https://itsdavis.com/solved-conjectures/results/linear-chord-fraction/), their [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/linear-chord-fraction/PROOF.md) and [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/blob/main/lean/Conjectures/LinearChordFraction.lean). See also [Jamar Johnson's manuscript](https://doi.org/10.5281/zenodo.25123338) on paths and cycles. Their work on controlling the graph before a new piece is attached informed the argument below. [Xiaolin Wang](https://arxiv.org/abs/2612.28629) gives quantitative bounds for the original extremal function. [Janzer, Steiner and Sudakov](https://arxiv.org/abs/2410.02437) studied large fractional chromatic number with forbidden regular subgraphs. [Nguyen and Walczak, Theorem 2.1](https://arxiv.org/abs/2609.40192) obtained large fractional chromatic number while requiring that every subgraph of bounded maximum degree be 2-degenerate, extending a construction of Kohlmeyer and Kruer. [Allen, Dhawan and Noel](https://arxiv.org/abs/2607.26271) studied sharp fractional chromatic bounds in terms of degeneracy under a girth condition.

The contribution of this record is a proof via bounded-degree spanning subgraphs and a construction enforcing the above conditions simultaneously. The bounds here are qualitative in the order of the graph. We make no claim of priority for the original problem or of independent review. Tanmay Patil directed the research. OpenAI Codex developed the argument and wrote the formalization and notes, with the prior work indicated above. See the [archive disclosure](../../AI_USE_DISCLOSURE.md).

## 1. The inequality preserved during construction

Call a vertex of $W$ a defect if it has at most one neighbor in $W$ in the *chosen* subgraph $F$. Write $d$ for the number of defects. The condition `Thin` requires

$$
 e_G(W)\le (1+t)|W|+C d
$$

for every $W$ and every choice of $F\subseteq G[W]$ with maximum degree at most $L$. We also require every nonempty set of at most $g$ vertices to span fewer edges than vertices (`Short`). For each stage the constant $C$ is fixed **before** choosing $t>0$, $L$ and $g$. This order lets us absorb a bounded number of defects at the end.

### The bipartite input

`high_girth_boards` gives, for every right degree $r$, a constant $C_r$ sufficient for `Thin`. For any fixed left-to-right size requirement $B\ge1$, all sufficiently large right sizes $M$ are possible with at most $M/B$ left vertices. Every right vertex has exactly $r$ neighbors. A stronger intermediate version (`supply`) keeps maximum degree bounded independently of $M$ and ensures that small connected sets of size $s\le\gamma M$ span at most $s-1+\lfloor\eta s\rfloor$ edges. Here $\eta>0$ can be arbitrarily small, and $\gamma>0$ may depend on the fixed parameters.

Induct on $r$, starting with isolated vertices and $C_0=1$. Write $c=C_r$. While constructing degree $r+1$ we assign different coefficients to left and right defects,

$$
 A=2c+2,\qquad B'=A+r+1=C_{r+1}.
$$

Start with $m$ isolated left vertices. Attach a fresh degree-$r$ graph by a matching from its entire right side to an equally large set of original left vertices. These sites have pairwise distances greater than $2K$ in the graph constructed so far. Choose $K\ge1$ with $(c+1)/K\le t/4$ and the local sparsity tolerance below both $1/K$ and $t/4$. If the old coefficient of $|W|$ is $1+\sigma$ with $0\le\sigma<t$, the new coefficient can be $1+(\sigma+t)/2$.

For a test set $W$, let $x,y$ count its old and new vertices, respectively, and let $z$ count matching edges inside $W$.

- **Small sets.** When $x+y$ lies within the old local sparsity radius, the old part spans at most $(1+t/4)x$ edges. Around the $z$ matched old sites take disjoint radius-$K$ balls in the old induced graph on these $x$ vertices. A ball with fewer than $K$ vertices is an entire component, necessarily a tree, with at most one outgoing matching edge. The sum of the degrees shows it contains a defect even after attachment. Thus $z\le x/K+d_{\rm old}$. The new part satisfies `Thin` at tolerance $t/4$ with at most $d_{\rm new}+z$ defects after cutting the matching. The extra cost $(c+1)z$ fits the displayed choices.
- **Large sets.** Suppose the whole fresh piece has $u$ left vertices and $W$ includes $a$ fresh right vertices, of which $b$ are defects. Every other fresh right vertex needs at least one internal edge of $F$, so $a\le b+Lu$. Cutting the matching adds at most $z\le a$ old left defects. At most $ra$ new internal edges and $a\le y$ matching edges contribute. The extra $(A+r)a$ is at most $B'b+(A+r)Lu$. By choosing the fresh piece's left side sufficiently small compared with the old local radius, the last term is bounded by $(t-\sigma)(x+y)/2$.

This is `thin_join`. It holds for **every** matching of separated sites, and survives deletion of fresh right vertices. The adapted `random_matching_params` selects a matching and deletes a bounded number of fresh right vertices so that local sparsity persists with a slightly larger tolerance and a positive new radius proportional to the size of the matching.

To use all the sites, `many_cells` and `can_round` descend from separation greater than $2K$ to separation greater than zero. For sites pairwise farther apart than $j$, a distance coloring partitions them into boundedly many classes with separation greater than $2K$. When previous classes have been processed, the next class still has separation greater than $j+1$. Indeed, a new walk of length at most $j+1$ would first reach a site of a previous class along an old prefix of length at most $j$. The size thresholds and degree bounds can therefore be chosen uniformly for the finitely many steps. Very small classes may be skipped within the allowed loss. All other matchings involve at least a fixed positive fraction of $m$ sites, so their output radii are still proportional to $m$.

After $4B+1$ rounds, with at most $m/(4B+1)$ extra left vertices and at most that much shortfall from $m$ new right vertices per round, there are at most $2m$ left and at least $4Bm$ right vertices. Take $m=\lfloor M/(2B)\rfloor$ and trim to $M$ right vertices. This proves `supply`. Taking $\eta=1/(g+32)$ and $M$ large gives `Short` at the desired cutoff.

## 2. Raising the fractional chromatic number

Use nonnegative vertex weights of total $s$ such that every independent set has weight at most one (`Score`). For any fractional coloring, sum its coverage constraints against these weights. Interchanging the sums gives total color weight at least $s$. A single vertex starts at $s=1$.

Let the current graph be $H$ on $X$. Take a bipartite graph as above on sides $A,Y$, where $|Y|=M>0$, $|A||X|\le M$, and each $y\in Y$ has $r\ge 4s^2+2s$ neighbors. Replace each $a\in A$ by a copy of $H$. For each incidence $ay$, independently choose a single endpoint $x$ in that copy with probability $w(x)/s$, and join it to $y$. Call the resulting graph $G$.

Assign raw weight $\deg(a)w(x)$ to $(a,x)$ and $r$ to $y$. Total raw weight is $Mr(s+1)$. For a proposed independent set $S$ put $S_a=\{x:(a,x)\in S\}$, and let

$$
 T(S)=\sum_{y\in S\cap Y}\ \sum_{a\sim y} w(S_a).
$$

Independence requires missing every indicated $S_a$, an event of probability at most $\exp(-T(S)/s)$. There are at most $2^{2M}$ possible sets. Hence one choice of endpoints has $T(S)\le 2Ms$ for all independent $S$ at once. This is `choose_ports` applied in `raise_score`.

For each $y$ outside $S$ the contribution of its neighbors to the left-side weight is at most $r$. For $y$ inside $S$ count its own $r$ and use $T(S)$ for the left-side contribution. Thus $S$ has raw weight at most $M(r+2s)$. Normalization gives score at least

$$
 \frac{r(s+1)}{r+2s}\ge s+\frac12 .
$$

Scale down to equality if needed. The choice of endpoints affects the score, but the following estimates hold for **all** endpoint choices.

## 3. Preserving sparsity when replacing vertices by copies

Suppose $H$ has coefficient $c$ at tolerance $t$, and the bipartite graph has coefficient $b$ at tolerance $u$. Set $h=2c+1$. Take a small positive $\rho$ and choose the cutoff in $H$ large enough that any set of size $n$ exceeding it has $\rho n\ge1$. Both graphs have cutoff at least the requested $g$.

For $W$ with a witness $F$, let $x$ vertices lie in $m$ occupied copies and let $y$ lie in $Y$. Write $d,j$ for their respective defect counts. In each occupied copy let $n$ count the selected vertices, $e$ the induced internal edges, $a$ the outgoing edges of $F[W]$, and $d_i$ the defects in that copy measured before cutting those edges. We have

$$
 \mathbf{1}_{a\le1}\le d_i+\rho n,\qquad
 e+h\le (1+t)n+ca+h(d_i+\rho n).
$$

For a small copy we have $e\le n-1$. If there are no defects, summing degrees gives $a\ge2$, which pays the remaining $2c=h-1$. For a large copy, cutting the outgoing edges creates at most $a$ defects, so `Thin` gives $e\le(1+t)n+c(d_i+a)$ and $\rho n\ge1$ supplies the slack (`block_charge`).

Project the selected copies and right vertices to the bipartite graph. The $z$ external witness edges project without multiplicity, with maximum degree at most $(|X|+1)L$. The right-hand degrees are unchanged. A left-hand defect means $a\le1$, so the projected graph has at most $d+j+\rho x$ defects. Let $q$ count all induced bipartite edges on this projection. This may overcount the external edges actually in $G[W]$ because an endpoint can lie outside $W$. Put

$$
 Q=u(x+y)+b\bigl(d+j+\rho(x+y)\bigr).
$$

The bipartite inequality gives $z\le q\le m+y+Q$, while $2y\le z+2j$. Hence $z\le 2m+2Q+2j$. Sum the copy inequalities and add $q$. The coefficient of $m$ cancels because $h=2c+1$. The result (`lift_arith`) is

$$
 e_G(W)\le \bigl(1+t+hu+h(b+1)\rho\bigr)|W|+h(b+1)(d+j).
$$

The new defect coefficient $h(b+1)$ depends only on the stage and $r$. Choose $t,u,\rho$ so the three error terms fit the target tolerance. We may then choose $H$ first, and only afterward specify the required degree bound and ratio for the bipartite graph.

The small-set condition also persists. For a nonempty set of size at most $g$, the copies contribute at most $x-m$ edges and the projection at most $m+y-1$. Degeneracy rises to at most the larger of the previous bound and $r$, since a selected right vertex has degree at most $r$ and a set without right vertices lies in a disjoint union of copies.

## 4. Finishing the proof

At stage $k$ the score is $1+k/2$ and the degeneracy bound is $(k+1)(k+2)$. Use $r=(k+2)(k+3)$ for the next step. After $2N$ steps this gives more than enough weight for fractional chromatic number at least $N$ (`rich_all`).

Use tolerance $\varepsilon/2$ and take the final cutoff large enough that $Cb+1+\varepsilon\le(\varepsilon/2)|W|$ beyond it, now with $b$ the prescribed defect limit. Smaller sets already have at most $|W|-1$ edges. This proves `abundant`.

Apply the result with tolerance $\min(\varepsilon,1/2)$, $L=2p+2+RD$ and $b=2p+2$. A cycle uses a degree-two witness with no defects. A path contributes at most two defects. The union of $m\le p$ paths has a witness of maximum degree at most $2m$ and all its defects lie among the endpoints. Subtract the traversed edges to obtain the individual chord bounds.

Finally suppose a nonempty subgraph has minimum degree at least three and maximum degree at most $R$ times its minimum degree. Degeneracy gives a vertex of degree at most $D$, so all degrees are at most $RD$. Use the subgraph itself as witness. Its vertices span at most $3(|W|-1)/2$ edges by the result, but at least $3|W|/2$ by summing degrees. This contradiction proves `Sparse.uneven`.
