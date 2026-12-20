# Large fractional chromatic number with six-colorable unions of paths

**LEAN-VERIFIED** · Tanmay Patil with OpenAI Codex · 20 December 2026

**Theorem.** Given any nonnegative integers $N$ and $p$, there is a finite simple graph $G$ with $\chi_f(G)\ge N$ such that the union of the vertex sets of any $m\le p$ simple paths in $G$ induces a six-colorable graph.

Paths can share vertices and edges. Their lengths are unrestricted. The induced graph includes every chord and every edge between the paths. For example, one can require a fractional chromatic number of at least 100 even when ten paths together never need a seventh color. The same bound holds for unions of at most $p$ cycles, since deleting an edge of a cycle preserves its vertex set.

[Lean proof](FractionalPaths.lean) · [Statement and axiom checks](AuditPaths.lean) · [How to reproduce the checks](VERIFICATION.md)

### Relation to Erdős 640

The [original question](https://www.erdosproblems.com/640) concerns ordinary chromatic number and a single odd cycle. **Shubham Milind Phal with Gemini** have the [first Open Math Agents solution](https://github.com/lefttosolve2/open-math-agents/pull/192872). Their [construction](https://github.com/shubhamphal/erdos-640) achieves the sharp local bound of three colors for unions of any prescribed number of simple paths, together with arbitrarily large odd girth. For the connection between paths and cycles see [Raphael Steiner's discussion](https://www.erdosproblems.com/forum/discuss/640) and [Cameron and Clow](https://arxiv.org/abs/2506.19100).

Our [shorter ordinary proof](https://github.com/lefttosolve2/open-math-agents/pull/327485) uses a tree of choices and sparse tests. Here we strengthen the **global** requirement to fractional chromatic number. We keep the six-color bound of our shorter proof while allowing overlapping paths as in Phal and Gemini's theorem. This record makes no claim of priority for the original problem. The six-color bound may admit improvement.

## 1. What has to be forced

A fractional coloring puts nonnegative real weights on independent sets so that each vertex belongs to sets of total weight at least one. Its cost is the total weight. Write $L_s(H)$ for the following assertion.

> Under every probability distribution on independent sets of $H$, some vertex has inclusion probability at most $1/s$.

For $s\ge1$ this is equivalent to $\chi_f(H)\ge s$. Normalizing a fractional coloring of cost less than $s$ would give inclusion probabilities all greater than $1/s$. Conversely, if the least inclusion probability is greater than $1/s$, divide the probabilities by that minimum to get a coloring of cost less than $s$. In Lean, `Scarce` uses the homogeneous inequality for arbitrary finite weights, including zero mass. The main theorem spells out the lower bound on the cost of every fractional coloring. Taking ordinary color classes with weight one gives $\chi(G)\ge N$ as well.

Each step will raise $s$ by $1/64$. The difficulty is that a vertex in a fractional coloring can spend its unit of weight across many sets. A test that merely finds all the names of ordinary colors gives too little information. We need a test that meets nearly all the probability mass.

## 2. A sparse sampling lemma

Fix $r,b\ge1$, $q\ge0$ and $0<\delta\le1$. Take $r$ parts, each with $L$ positions. A row selects one position in each part. A **test** consists of a row and a word prescribing one of $b$ labels at each selection. For a set $S$ of positions let $d(S)$ be the probability that a uniform row lies in $S$. A test matches a labeling if the labels at its selections are the prescribed word.

There is a choice of $L$ and a finite family $T$ of tests with both properties below.

1. Every nonempty family of $t\le q$ distinct tests in $T$ uses at least $(r-1)t+1$ distinct positions.
2. For any labeling and any finite random set $S$ of positions with $\mathbb E\,d(S)<\delta/32$, there is a matching test whose row lies in $S$ with probability less than $\delta$.

The first property has a useful consequence. In any family of at most $q$ tests we can request **one label per position** and meet all but at most one prescription of each test. Make $r-1$ copies of each test and assign each copy a different position it uses. Hall's condition follows from property 1, so this assignment exists. At an assigned position request the label prescribed by its test.

### Keeping the rows sparse

Put $a=b^r$. Choose an integer $C>16rba/\delta$ and set

$$
D=4rC,\qquad L=4r^2(1+Dr)^{qr}+1,\qquad M=CL.
$$

We choose a list of $M$ tests. Sparsity concerns the underlying set of distinct tests. Keep each position in at most $D$ distinct tests. Join two positions when an earlier test uses both. Each position has at most $Dr$ neighbors, so a ball of radius $qr$ has size at most $(1+Dr)^{qr}$.

Exclude rows hitting a position already at capacity and rows with two selections at distance at most $qr$. In any one part at most $M/D$ positions are at capacity. Summing over the $r$ parts excludes at most a quarter of the rows. For each ordered pair of distinct parts, after fixing the first selection there are at most $(1+Dr)^{qr}$ forbidden second selections. Summing the resulting fractions excludes less than another quarter. Thus at least half of all rows remain available after any initial segment.

Adding any available row preserves property 1. For a family containing the new test, separate the older tests in it into components connected by shared positions. Each such component uses at most $qr$ positions, so it meets the new row at most once. By induction a component of $t$ tests supplies at least $(r-1)t$ positions outside the new row. Include all $r$ positions of the new row to finish the count.

### Choosing a list that works for every labeling

A query $z$ consists of a labeling and a fixed set $S$. For a test $e$ let $I$ indicate that its row is contained in $S$. Give $e$ score $R_z(e)=(I-\delta)/2$ if it matches and score zero otherwise. Subtract the offset

$$
u_z=\frac{4d(S)-\delta/4}{a}.
$$

At a given step take a uniform available row and an independent uniform word. Conditional on the row, the probability of a match is $1/a$. For $I$ equal to zero or one,

$$
\exp((I-\delta)/2)\le1+2I-\delta/4.
$$

The conditional restriction to available rows multiplies the chance of $I=1$ by at most two. Hence $\mathbb E\exp(R_z)\le1+u_z\le\exp(u_z)$ for every fixed query. At each step one can choose a test for which the potential

$$
\sum_z \exp\left(\sum_{\text{steps so far}}(R_z(e)-u_z)\right)
$$

does not increase. Its initial value is $(2b)^{rL}\le\exp(2brL)$. Bounding each final summand separately and using $2brL\le M\delta/(8a)$ gives

$$
\sum_{j=1}^M R_z(e_j)\le \frac M a\left(4d(S)-\frac{\delta}{8}\right).
$$

Now fix the labeling and average this inequality over any distribution on $S$ as in property 2. The right side is negative. Some list entry has negative expected score, so it matches and its probability of lying in $S$ is less than $\delta$. This proves the lemma.

## 3. The graph and the weighted branch argument

Begin with a labeled graph $H$ satisfying $L_s(H)$, $s\ge1$. The old label set is finite and has size $b$. Choose

$$
\delta=(s+1/64)^{-1},\qquad c=1-s\delta=\delta/64,\qquad r>s/c.
$$

Take tests from Section 2 and order the $rL$ positions one part at a time. At each position, for each possible prefix of earlier choices, put a fresh copy of $H$ on the possible next choices. The choices form a tree, with graph edges inside each sibling copy and no parent-child edges. For every full branch and each test matching the old labels along that branch, add a terminal adjacent to exactly the branch vertices at the test's selected positions. All terminals are independent. Label a sibling vertex by its part and its old label. Give the terminals a single additional label. The new number of labels is $rb+1$, independent of $L$ and $q$.

Suppose a random independent set $A$ contains every vertex of this graph with probability at least $\delta$. We build a branch. After $i$ entire parts have been chosen, let $u(A)$ be the conditional probability that a uniform row of those parts avoids $A$ on this prefix. Write $U_i=\mathbb E\,u(A)$, with $U_0=1$.

At each position of the next part, restrict $A$ to the current sibling copy and weight its law by $1-u(A)$. The homogeneous form of $L_s(H)$ gives a choice $v$ satisfying

$$
s\,\mathbb E[(1-u(A))\,1_{v\in A}]\le1-U_i.
$$

Since $\Pr(v\in A)\ge\delta$, subtraction yields

$$
s\,\mathbb E[u(A)\,1_{v\notin A}]\le(s-1)U_i+c.
$$

Only the earlier **complete** parts enter $u$. We can therefore choose all positions of the next part successively, averaging this inequality over them to obtain $sU_{i+1}\le(s-1)U_i+c$.

It follows that $U_r<2c$. Indeed, if $U_{i+1}\ge2c$, then $U_i\ge U_{i+1}+c/s$ by the recurrence, and $U_r\ge2c$ would force $U_0>1$. Now take $S$ to be the positions on the completed branch whose vertices avoid $A$. Its expected row density is $U_r<\delta/32$. Property 2 yields a matching test whose row misses $A$ with probability less than $\delta$. Its terminal can belong to $A$ only in that event, a contradiction. This proves $L_{s+1/64}$.

## 4. Why overlapping paths stay six-colorable

A **trace** is an injective numbering of a set of vertices by natural numbers, with at most $p$ exceptional numbers. At each nonexceptional number used, the vertex has neighbors in the trace numbered one less and one more. A simple path gives a trace with at most two exceptions, its endpoints. A set $X$ is admissible for budget $p$ if it is covered by at most $p$ traces, each with at most $p$ exceptions. Numberings on different traces are independent, even at vertices they share.

Our induction assertion at level $s$ fixes a nonempty finite label set. For **every** $p,q$ we can then choose a finite labeled graph satisfying $L_s$ and the following requirement. Given any admissible $X$, a set $Y$ of at most $q$ marked vertices and a specified label, the graph on $X$ has a proper six-coloring in which every marked vertex uses colors 1–5 and every marked vertex with the specified label uses colors 1–2. A one-vertex graph works at $s=1$.

For the step, choose the tests and positions first. Write $d=rL$ and $w=(p+1)(p+2d)$. Invoke the old assertion with budgets $p+w,q+w$ to obtain the sibling graph $H$. This order is possible because the old label set was fixed before the budgets.

**Restricting to a sibling copy.** A vertex in this copy is active if its strict descendants include a vertex of $X$, counting terminals on branches through it. For a single covering trace, enlarge its exceptions by the numbers immediately before and after the numbers of trace vertices on the prefix leading to the copy. The enlarged set has size at most $p+2d$.

A strict descendant region meeting this trace must contain an enlarged exception. Otherwise its least and greatest numbers require a predecessor and a successor outside the region. All edges leaving it go to the vertex at its root or to the prefix. The enlargement excludes the prefix in both cases, leaving one root vertex that would have to carry two different numbers. Distinct descendant regions at the copy are disjoint. Summing over the traces bounds the number of active vertices by $p(p+2d)\le w$. The argument works with overlaps because it only uses an upper bound on a union.

Within this copy, restrict each covering trace and add exceptions at its own active vertices. Every other retained vertex has its required neighbors there. Thus $X$ restricted to the copy is admissible for $p+w$. Mark the active vertices as well as the old marks, using at most $q+w$ marks. In particular, every neighbor in $X$ of a terminal in $X$ is locally marked.

**Coordinating the colors.** Apply the consequence of property 1 to the tests of the marked terminals. Use the resulting requests at each position in all its sibling copies.

* If the specified label is a pair $(i,j)$, replace every request in part $i$ by $j$. The inductive coloring of the copies puts every marked vertex of that pair in colors 1–2. Each marked terminal in $X$ has at most two neighbors in $X$ outside colors 1–2, one from the original request exception and one from the changed part. At least one of colors 3–5 is available.
* If the specified label is the terminal label, keep the requests and swap the pairs of colors 1–2 and 3–4 in each local coloring. Each marked terminal in $X$ has at most one neighbor in $X$ outside 3–4. One of colors 1–2 is available.

In both cases all unmarked terminals in $X$ can take color 6. Every neighbor they have in $X$ is locally marked and avoids 6. This completes the induction.

Iterate to $s\ge N$ and take trace budget $p+2$ and mark budget zero. The paths themselves provide the covering traces. This proves the theorem.

## 5. Context and provenance

The older literature includes [Charbit and Sereni on fractional coloring of Zykov products](https://www.sciencedirect.com/science/article/pii/S0893965910003915), the Rigaud–Walczak result on Burling graphs [reported in Combinatorica](https://doi.org/10.1007/s00493-025-00164-0), and [Davies, Hatzel and Yepremyan on graphs of small Hall ratio](https://arxiv.org/abs/2612.18967). [Cinna Davis's research notes](https://itsdavis.com/solved-conjectures/docs/erdos-neumann-lara-research/) give related estimates for Burling and twincut graphs. In the latter calculation the terminal sees a whole branch. Here a terminal sees only a sparse selection of its branch. The sampling lemma controls the mass missed by that selection while simultaneously allowing the local color requests.

Tanmay Patil directed this project and authorized publication. OpenAI Codex developed the argument, wrote the Lean formalization and prepared the checks and exposition. The related work above is cited for context. The verification covers the stated theorem, with no assertion of independent peer review or exhaustive priority search. See the repository's [AI-use disclosure](../../AI_USE_DISCLOSURE.md).
