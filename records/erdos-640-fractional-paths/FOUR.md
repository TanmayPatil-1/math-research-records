# Four colors on path unions with unbounded fractional chromatic number

**LEAN-VERIFIED** · Tanmay Patil with OpenAI Codex · 20 December 2026

**Theorem.** For all integers $N,p,g\ge0$ there is a finite simple graph $G$ such that

* every fractional coloring of $G$ has cost at least $N$, so $\chi(G)\ge N$,
* every odd closed walk in $G$ has length greater than $g$, and
* the vertex set of any union of at most $p$ simple paths induces a **four-colorable** graph.

The paths can overlap. The induced graph includes every chord and every edge between different paths. There is no bound on path length. For instance, take $N=100$, $p=10$ and $g=100$. Every ten paths together need at most four colors, although the whole graph has fractional chromatic number at least 100 and no odd cycle of length at most 100. Deleting one edge from each cycle shows that the same conclusion holds for any union of at most $p$ cycles.

[Lean source](FourPaths.lean) · [Exact statement and example](AuditFour.lean) · [Kernel audit](audit-four.txt) · [Base proof](FractionalPaths.lean)

### Context

The [original Erdős–Hajnal problem](https://www.erdosproblems.com/640) asks about the ordinary chromatic number and one odd cycle. Shubham Milind Phal with Gemini gave the [first Open Math Agents solution](https://github.com/lefttosolve2/open-math-agents/pull/192872). Their [construction](https://github.com/shubhamphal/erdos-640) attains the sharp bound of three on unions of paths, with arbitrarily large odd girth and ordinary chromatic number. Here we impose the stronger global condition on **fractional** colorings. The local bound obtained here is four. Whether one can get three in this fractional statement is left open by this argument.

This theorem strengthens the [six-color result](NOTE.md). That note gives the sparse sampling lemma, the branch construction and the literature on related fractional estimates. We use its definitions of $L_s$, a trace and an admissible set. Readers interested in the improvement can start with Sections 2 and 4 below.

## 1. Two resolutions of the same board

Write $L_s(H)$ if every probability distribution on independent sets of $H$ has a vertex of inclusion probability at most $1/s$. By normalizing a fractional coloring this implies $\chi_f(H)\ge s$. The induction will go from $s$ to $s+1/2048$. Set

$$
\delta=(s+1/2048)^{-1},\qquad c=1-s\delta=\delta/2048,\qquad r>s/c,
$$

with $r$ an integer. We retain the old finite set $B$ of labels. It is now the vertex set of a graph $F$. Every edge of the old graph $H$ has adjacent labels in $F$.

Recall [the sampling lemma](NOTE.md#2-a-sparse-sampling-lemma). With $r$ parts, a test uses one position per part and specifies one label at each position it uses. For any chosen sparsity budget $a$ and tolerance $\eta$ the lemma gives tests satisfying two conditions.

* Every nonempty set of $t\le a$ distinct tests uses at least $(r-1)t+1$ positions.
* Given any labeling and a random set $S$ of positions, if the expected density of $S$ is below $\eta/32$, some matching test has probability below $\eta$ of lying entirely in $S$. Density here means the probability of containing a uniform transversal, one independent choice per part.

Take **coarse tests** with tolerance $\delta$ and a budget chosen in Section 5. Let $P$ be their set of positions, in $r$ parts of size $L$. Write $u(e)$ for the positions used by a coarse test $e$ and $w_e(a)$ for its prescribed label at $a\in u(e)$.

Take **fine tests** with tolerance $\delta/32$, one part for each $a\in P$ and $M$ choices within each part. The fine sparsity budget is the actual mark budget $q$. A fine test $b$ chooses a position $j_b(a)$ over every $a$ and specifies an old label $v_b(a)$ there.

The full board has $r$ parts of size $LM$. A position $(a,j)$ consists of a coarse position and a fine choice over it. Make sibling copies of $H$ along prefixes of this board, ordered part by part as in the [branch construction](NOTE.md#3-the-graph-and-the-weighted-branch-argument). Each branch and pair $(e,b)$ give a terminal. It is adjacent to the branch vertices at

$$
(a,j_b(a)),\qquad a\in u(e),
$$

provided all those vertices have old labels agreeing with **both** prescriptions. Otherwise the terminal is isolated. Terminals are mutually nonadjacent.

The new label graph $F'$ has one copy of $F$ for each $a\in P$, and one vertex for each coarse test $e$. Join $e$ to $(a,w_e(a))$ for all $a\in u(e)$. A sibling vertex gets its old label in the appropriate coarse copy. A terminal gets label $e$. This map sends edges to edges. The label graph is fixed before we choose $M$, $q$ or the size of the sibling graph.

## 2. Why the fractional lower bound survives

Assume a random independent set hits every vertex of the new graph with probability at least $\delta$. The weighted branch argument from the base proof only uses edges inside sibling copies. It gives a branch for which the random set $S$ of positions missed by the independent set has

$$
\mathbb E\, d(S)<2c=\delta/1024.
$$

We need a matching pair of tests for which all the selected positions are missed with probability below $\delta$.

Independently draw a uniform coarse transversal $D$. Form a random mask on the fine board. It contains every fine choice over positions outside $D$, and contains only choices in $S$ over positions in $D$. The expected density of this mask is exactly $\mathbb E\,d(S)$. Indeed, a uniform fine transversal chooses independently over every coarse position. Keeping just its choices on $D$ gives one uniform position in each of the original $r$ parts of size $LM$.

Apply fine sampling to this mask with the old labels along the branch. We get a matching fine test $b$ for which the random set of coarse positions

$$
S_b=\{a:(a,j_b(a))\in S\}
$$

has expected density below $\delta/32$. Next use coarse sampling with the labeling $a\mapsto v_b(a)$ and the mask $S_b$. A coarse test $e$ matches these labels and has $\Pr(u(e)\subseteq S_b)<\delta$. Its paired terminal can be in the independent set only in that event. This contradicts the assumed inclusion probabilities. Thus $L_{s+1/2048}$ holds.

## 3. Local two-colorings with prescribed values

Say that a graph is **bipartite on $g$ vertices** if every induced subgraph on at most $g$ vertices has a proper coloring with colors 0 and 1. This property passes to any graph mapping to it by a homomorphism.

When $F$ has this property and the coarse sparsity budget is at least $g$, the new label graph $F'$ has it too. To see this, fix at most $g$ vertices in $F'$. Project the vertices in the copies of $F$ back to $F$ and two-color that projection. We can flip the colors separately in the different copies. We want the neighbors of each selected coarse test to have a common color, so that its own color is forced to be the opposite one.

In every nonempty family of $t\le g$ tests, some test shares at most one position with the others. Indeed, with $m$ used positions of degrees $d_a$, sparsity gives

$$
\sum_a(d_a-1)=rt-m\le t-1.
$$

Positions of degree at least two support at most $2(t-1)$ incidences in total, since $d_a\le2(d_a-1)$ there. If each test shared two positions that would require at least $2t$ incidences. Remove the test just found and solve for the rest by induction. On putting it back, at most one of its positions already has its flip fixed. All the other flips can be chosen to match that one color. This proves the claim.

We also need to preserve some values through later choices. A binary color prescription on a set $Z$ of labels is **robust to size $h$** if, for every set $W$ of at most $h$ labels, there is a function agreeing with the prescription on $Z$ that is proper on $F[W]$. Thus robustness to size two guarantees that adjacent prescribed labels have distinct colors.

A prescription robust to size $2h$ can be extended to any one further label, retaining robustness to size $h$. If the two choices both failed, take one obstruction of size at most $h$ for each value. Their union contradicts the original robustness. Consequently up to $m$ extra labels can be prescribed if we start with robustness to size $2^m h$. On a graph bipartite on $h$ vertices any single prescribed value is robust to size $h$, by flipping the colors when needed.

## 4. Closing a small set of prescriptions

Suppose at most $k$ labels in $F'$ have prescribed colors. We construct a set $U$ of coarse tests and a set $W$ of coarse positions. Initially $U$ consists of the prescribed terminal labels. Let $S$ be the positions of the prescribed labels in the copies of $F$. At all stages keep

$$
W=S\cup\bigcup_{e\in U}u(e).
$$

Enlarge $U$ by either of the following rules until neither applies.

1. Add a test outside $U$ that meets $W$ at least twice.
2. Add two distinct tests outside $U$ that each meet $W$ and share a position outside $W$.

The first move adds at most $r-2$ positions, and the second at most $2r-3$. Thus the inequality

$$
2|W|+3|U|\le 5k+2r|U|
$$

holds initially and is preserved. If $U$ is nonempty and has size at most $5k+2$, the sparsity bound gives $|W|\ge(r-1)|U|+1$, whence $|U|\le5k$. Since a move adds at most two tests, the process never gets past $5k$ provided the budget is at least $5k+2$.

The resulting sets have two crucial properties. Every test outside $U$ meets $W$ at most once. For any $x$ outside $W$, **at most one** test using $x$ meets $W$. The second property will let us choose a single color for a fine test even when it occurs with many different coarse tests.

Prescribe colors also at every terminal label in $U$ and all its neighbors. The total number of prescribed labels is now at most

$$
K=k+5k+5kr.
$$

Starting with robustness $2^K\cdot 2(h+1)$ ensures that the enlarged prescription is robust to size $2(h+1)$. In particular, the neighbors of every test in $U$ have the color opposite to that test.

## 5. The induction and the fourth color

The assertion for $s$ is as follows. Given the number $k$ of permitted prescribed labels, first choose a required robustness $h$. Then for every $g$ choose a finite nonempty label graph $F$ bipartite on $\max(g,h)$ vertices. For every pair $p,q$ of trace and mark budgets we can now choose a finite nonempty graph $H$ mapping to $F$ with $L_s(H)$ and this extension property.

> For every set $X$ covered by at most $p$ traces each with at most $p$ exceptions, mark any set $Y$ of at most $q$ vertices. Given a binary prescription on at most $k$ labels robust to size $h$, there is a proper coloring of $H[X]$ by 0, 1, 2, 3. Each marked vertex in $X$ uses 0, 1 or 2. If its label is prescribed it receives that exact value.

One vertex suffices at $s=1$. For the step choose $r$ as in Section 1. Invoke the previous assertion for $K+1$ labels, obtaining the old robustness $h$. Take the new robustness to be $h'=2^K\cdot 2(h+1)$. Use the old graph of labels with girth parameter $\max(g,h')$ and take the coarse sparsity budget at least $\max(g,h',5k+2)$. Section 3 now gives exactly the required local bipartiteness of $F'$.

Once $p,q$ are known, choose the fine tests. With $d=rLM$ full positions, invoke the old assertion at trace and mark budgets $p+z,q+z$ where $z=(p+1)(p+2d)$. The [restriction argument of the base proof](NOTE.md#4-why-overlapping-paths-stay-six-colorable) allows us to use the old extension property separately in every sibling copy. In each copy mark all vertices of $Y$ there, and every vertex whose strict descendant region meets $X$. This includes every neighbor in $X$ of every terminal in $X$.

### Choosing requests and target colors

Carry out the closure in Section 4 for the given new prescription. Collect the fine tests $b$ of marked terminals. There are at most $q$ of them. The fine sparsity inequality and Hall's theorem allocate to each such $b$ its selected positions over **all but one** coarse position $x_b$, with no fine position allocated twice. To an allocated position request the old label $v_b(a)$. Other fine positions may request any old label.

At every fine position over $a\in W$, restrict the enlarged prescription to the copy of $F$ at $a$. Extend it to the one requested old label using Section 3. At most $K+1$ old labels are now prescribed, with robustness at least $h$. Write down the binary color of the requested label at each such position.

Choose a target color $t_b$ for each marked fine test as follows. If $x_b$ is outside $W$ and a coarse test using $x_b$ meets $W$, there is only one such coarse test. Its unique position $a$ in $W$ differs from $x_b$. Let $t_b$ be the color just written down at $(a,j_b(a))$. In every other case put $t_b=0$.

Over positions outside $W$, prescribe the requested label alone, using the target color of the fine test to which the position is allocated. This is robust to size $h$ by Section 3. Apply the old extension property in each sibling copy, using the prescription for its position.

### Finishing the coloring

* A marked terminal with $e\in U$ takes the prescribed color of $e$. Its neighbors in $X$ have the opposite color.
* For a marked terminal with $e\notin U$, all its neighbors in $X$ except possibly one have color $t_b$. Away from $W$ the only possible exception is $x_b$. Inside $W$ there is at most one selected position. If these would be two different exceptions, the definition of $t_b$ makes the inside position agree with the target. Thus at most two colors occur among the neighbors and one of 0, 1, 2 is free.
* An unmarked terminal takes color 3. All its neighbors in $X$ are locally marked, so they avoid 3.

This respects the original prescribed values and proves the induction step.

Iterate $2048N$ times and use zero prescribed labels, trace budget $p+2$ and mark budget zero. Each simple path supplies a trace with at most two exceptional numbers. Use girth parameter $g+1$ since a walk of length at most $g$ visits at most $g+1$ vertices. Its colors alternate in a proper two-coloring of those vertices, so a closed walk of that length must have even length. This proves all three conclusions.

## Verification and credit

Run the following from this directory using Python 3.9 or newer, Git and [elan](https://github.com/leanprover/elan).

```sh
python3 verify_four.py
```

The script also accepts `--mathlib-project /path/to/project` with an existing matching build. The recorded check used that option, Lean 4.33.1 and [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). It checks [the six input hashes](FOUR.sha256), compiles both modules with warnings as errors, runs kernel replay on each and checks [40 axiom reports](audit-four.txt). Two fresh runs produced identical reports. Only `propext`, `Classical.choice` and `Quot.sound` occur in the final theorem's axiom report.

| Proof step | Main Lean declarations in `PathSpan` |
| --- | --- |
| Two samplers | `mean_density`, `composite_accurate`, `grid_raise` |
| Bipartiteness and extensions | `one_join`, `forest_signs`, `label_sparse`, `Robust.extra`, `Robust.extend` |
| Closure and color requests | `close_zone`, `plan_exists`, `Sealed.target`, `ownership`, `Plan.route` |
| Sibling copies and terminals | `Wiring.paint_nodes`, `Wiring.paint_terminal`, `Wiring.extend_four` |
| Iteration | `tower_step`, `four_tower` |
| Final conclusions | `SmallTwo.no_odd`, `path_union_four`, `four_fractional_paths` |

Tanmay Patil directed this research and authorized its publication. OpenAI Codex developed the mathematical argument, wrote the formal proof and prepared the exposition and verification files. See [the base record](NOTE.md) for background and [the project disclosure](../../AI_USE_DISCLOSURE.md). This is a machine-checked research record. Independent peer review and priority are separate questions.
