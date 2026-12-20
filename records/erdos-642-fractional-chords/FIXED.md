# Few chords at fixed degeneracy

**LEAN-VERIFIED** · Tanmay Patil with OpenAI Codex · 20 December 2026

[Exact statement and examples](AuditFixed.lean) · [Proof](FixedChords.lean) · [Construction used here](NOTE.md) · [Audit](audit-fixed.txt)

A finite graph can need **more than 100 fractional colors** even if every nonempty induced subgraph has a vertex of degree at most **459**. In the same graph every cycle can have length above 100 and fewer than one chord per hundred edges. Every subgraph of maximum degree at most a million can have average degree less than 2.02.

The key is to choose the degree once, then improve the fractional coloring lower bound in small steps without ever raising that degree.

## Statement

Fix a real $T>1$ and an integer $d\ge2$ satisfying

$$
T(1-1/T)^d<1.
$$

For arbitrary nonnegative integers $g,p,R,L,b$ and a positive rational $\varepsilon$, there exists a finite simple graph $G$ with all the following properties (`Light.fixed_chords`).

- The fractional chromatic number satisfies $\chi_f(G)>T$. The girth exceeds $g$ and the degeneracy is at most $d$.
- Every simple path of length $\ell$ has at most $\varepsilon\ell$ chords. If a simple cycle of length $\ell$ has $c$ chords then $c+1\le\varepsilon(\ell-1)$. Any union of at most $p$ simple paths with $w\ge1$ distinct vertices induces at most $(1+\varepsilon)(w-1)$ edges, even when paths intersect.
- Every nonempty subgraph $F$ of maximum degree at most $L$ on $w$ vertices has at most $(1+\varepsilon)(w-1)$ edges. If at most $b$ vertices of $F$ have degree below two, the same bound holds for **all** edges of $G$ induced by $V(F)$, including those omitted from $F$.
- For every nonempty subgraph $F$ with minimum degree at least three, $\Delta(F)>R\delta(F)$. In particular $R=1$ excludes every regular subgraph of degree at least three.

Fractional colorings assign nonnegative real weights to independent sets and cover each vertex to total weight at least one. The formal statement gives a single lower bound $s>T$ on the cost of **every** such coloring. Degeneracy at most $d$ means each nonempty induced subgraph has some vertex of degree at most $d$. The graph itself can have much larger maximum degree.

For $T=100$, `Light.hundred` checks $100\cdot99^{459}<100^{459}$ in the Lean kernel. The previous [construction](NOTE.md) gave degeneracy at most 40,602 for $\chi_f\ge100$. The second example in [the audit](AuditFixed.lean) combines the numerical guarantees in the opening paragraph with $\chi(G)\ge101$, the union bound for ten paths and the exclusion of regular subgraphs of degree at least three. The third example gives $\chi_f>2.618$ at degeneracy at most two and arbitrarily large girth. These are existence proofs. We do not claim that 459 is the smallest possible degree bound.

## Comparison and credit

[Allen, Dhawan and Noel](https://arxiv.org/abs/2607.26271) proved an upper bound $(1+o(1))d/\log d$ for $d$-degenerate graphs of girth at least five, with matching examples at arbitrarily high fixed girth. Our condition is sufficient whenever $d\ge T\log T$ (`Light.log_suffices`), by $1-1/T<\exp(-1/T)$. Taking $T=d/\log d$ for all sufficiently large $d$ therefore attains the sharp leading constant with the additional sparsity conditions above. The Lean code proves the explicit sufficient inequalities. The asymptotic comparison uses their upper bound.

[Nguyen and Walczak, Theorem 2.1](https://arxiv.org/abs/2609.40192) obtained $\chi_f>T$ with degeneracy at most $\lfloor4608T^2\ln(4T)\rfloor$ and every subgraph of maximum degree at most $L$ being 2-degenerate. Here $\varepsilon\le1/2$ gives that conclusion since every nonempty such subgraph has average degree less than three. Smaller $\varepsilon$ brings this upper bound arbitrarily close to two. The degree bound for $G$ is independent of $L,\varepsilon,g,p,R,b$.

[Erdős #642](https://www.erdosproblems.com/642) was [disproved earlier by Shubham Milind Phal and Gemini](https://github.com/lefttosolve2/open-math-agents/pull/200886). Their work supplies parts of our bipartite construction. See [NOTICE](NOTICE) and [the earlier note](NOTE.md) for details, including the results of Cinna Davis with OpenAI Codex and Jamar Johnson on small chord fractions. This extension concerns the simultaneous degree, coloring and sparsity bounds. Tanmay Patil directed the research. OpenAI Codex developed the argument and wrote the formal proof and notes with the prior work credited here. See the [AI disclosure](../../AI_USE_DISCLOSURE.md). This archive makes no claim of priority or independent review.

## Proof

### 1. Keep the degree fixed

Use a finite graph $H$ on $X$ with nonnegative vertex weights $w$ of total $s$, assigning weight at most one to each independent set. This gives $\chi_f(H)\ge s$ by summing the coverage inequalities against $w$. Start with a single vertex and $s=1$.

Suppose $s\le T$. Put $q=(1-1/T)^d$. Define a tolerance $a$, a loss $c$ and a score increment $\eta$ by

$$
a=\frac{1-Tq}{4T},\qquad c=q+2a,\qquad \eta=\frac{1-Tc}{1+c}.
$$

Both $a$ and $\eta$ are positive, and $(s+\eta)(1+c)\le s+1$ (`tune`). Our aim is to raise the score to $s+\eta$ without increasing the degree bound $d$.

Take the bipartite graph from [the construction](NOTE.md) with parts $A,Y$, with each vertex of $Y$ having exactly $d$ neighbors. Put $n=|A||X|$ and $M=|Y|>0$. We may require $(1+a)n\le a^2 M$. Replace each $i\in A$ by a copy of $H$. For every incidence $iy$ choose an endpoint in copy $i$ independently according to $w/s$ and join it to $y$. Every choice has degeneracy at most $d$ if $H$ does, since the new vertices have degree $d$ and the remaining copies are disjoint.

### 2. Estimate the number of available new vertices

Fix a subset of the copies with independent sections $S_i\subseteq X$. Write $u_y$ for the average of the $d$ numbers $w(S_i)$ over neighbors $i$ of $y$. These numbers lie in $[0,1]$. A vertex $y$ is available if all its chosen endpoints miss the sections. Its probability of being available is

$$
p_y=\prod_{i\sim y}(1-w(S_i)/s)
\le(1-u_y/T)^d\le1-u_y+u_y q.
$$

The first inequality follows from the arithmetic and geometric mean inequality and $s\le T$. The second follows by interpolating the convex power between $1$ and $1-1/T$. Hence $u_y+p_y\le1+q$ (`weighted_miss`).

We need the count of available vertices to be close to its expectation for all choices of the sections at once. We can test every one of the $2^n$ subsets of the copies, even those with dependent sections. For one such test let $I_y$ be the indicator of availability and take $\lambda=a/(1+a)$. Since $\exp(\lambda)\le1+a$,

$$
\mathbb E\exp(\lambda I_y-a p_y)
\le(1+a p_y)\exp(-a p_y)\le1.
$$

The indicators for a fixed test are independent across $Y$. Thus the expectation of the sum, over all tests, of $\exp(\lambda\sum_y I_y-a\sum_y p_y)$ is at most $2^n\le\exp(n)$. Some outcome has that sum at most $\exp(n)$, so each exponent is at most $n$. Multiplying by $1+a$ and using $(1+a)n\le a^2M$ and $\sum_y p_y\le M$ gives

$$
\sum_y I_y\le\sum_y p_y+2aM
$$

for every test (`uniform_choice`). Only the subset in the copies had to be specified. The available new vertices were counted together.

### 3. Raise the score

Give $(i,x)$ raw weight $\deg(i)w(x)$ and $y$ raw weight $d$. The total is $Md(s+1)$. In any independent set the sections in the copies are independent and every included $y$ is available. Its raw weight is at most

$$
d\sum_y(u_y+I_y)\le d\sum_y(u_y+p_y)+2adM
\le Md(1+q+2a).
$$

Multiply all weights by $(s+\eta)/(Md(s+1))$. The resulting score is $s+\eta$ and each independent set has weight at most one (`fixed_raise`). As $\eta$ is fixed, finitely many stages suffice to pass $T$ (`fixed_rich`).

### 4. Recover the sparsity bounds

The [projection and counting argument](NOTE.md) works for every endpoint choice. In each stage it preserves the small-set girth condition and an edge estimate with a fixed penalty per vertex of degree below two in a chosen spanning subgraph. The degree limit and the required ratio of the sizes of the two sides of the bipartite graph can be chosen after the old graph is known. The fixed penalty is absorbed at the last stage by choosing the initial small-set cutoff large enough for the given parameters (`bounded_abundant`).

To count the edges of a subgraph of maximum degree at most $L$ with no restriction on its number of low-degree vertices, repeatedly remove a vertex of degree at most one while more than one vertex remains. At most one edge is lost each time. Apply the induced bound to the remaining graph of minimum degree at least two, or use zero edges for a singleton. Restoring each deleted vertex increases the allowance by $1+\varepsilon$, proving the edge bound (`Sparse.all_edges`). Path unions, cycles and the degree ratio follow as in the earlier construction.

## Reproduce

Install Git, Python 3.9 or later and [elan](https://github.com/leanprover/elan). From this directory run

```sh
python3 verify_fixed.py
```

An existing project with the [pinned Mathlib](lakefile.toml) build can be used with `python3 verify_fixed.py --mathlib-project /path/to/project`. The local runs used that option. The original Lake default target covers the earlier result. Use [the verifier](verify_fixed.py) for this extension.

Two fresh local builds using Lean 4.33.1 produced the same [audit transcript](audit-fixed.txt). The verifier checks the [source hashes](FIXED.sha256) and version pins, compiles all three proof modules with warnings as errors in a temporary directory, replays each with `leanchecker` and checks the four examples. The 32 new axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. Run `python3 verify.py` separately for the earlier [61-report audit](VERIFICATION.md). These checks assume the pinned toolchain and installed library dependencies.
