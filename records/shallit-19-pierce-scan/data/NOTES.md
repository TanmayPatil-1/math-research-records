# Shallit Problem #19 — Pierce expansions: exploratory report

Date: 2026-11-27. Status: **PARK** (see verdict below).

## 1. Exact statement (primary source)

Jeffrey Shallit, "Open Problems in Automata Theory: An Idiosyncratic View",
Univ. of Waterloo, Open Problem 19 (£200) — slides pp. 46–49
(`https://cs.uwaterloo.ca/~shallit/Talks/bc4.pdf`):

> Let a > b > 0 be integers. Define b_0 = b and b_{i+1} = a mod b_i for i ≥ 0.
> Let P(a,b) be the least index n such that b_n = 0.
> Open Problem 19 (£200): Find good estimates for how big P(a, b) can be, as a function of a.
> It is known that P(a, b) = O(a^{1/3}). However, the true behavior is
> probably O((log a)^2). There is a lower bound of Ω(log a), which can be
> obtained by choosing a = lcm(1, 2, …, n) − 1, b = n.
> **I offer £200 for a significant improvement to either the known upper or
> lower bound.**

Notes:
- This is the same problem as Open Problem 16 in Shallit's earlier WORDS 2005
  talk ("My Favorite Open Problems in Words",
  `https://cs.uwaterloo.ca/~shallit/Talks/wordsm.pdf`, slides 42–44), where it
  carried no explicit prize amount. The prizeproblems.org listing ("Shallit #19,
  £200") mirrors the bc4 numbering; prizeproblems.org itself could not be
  reached/verified independently in this session (site not indexed by search),
  but the £200 and the "significant improvement to either bound" wording are
  confirmed verbatim from Shallit's own slides.
- Sponsor: Jeffrey Shallit personally. "Significant improvement" is at his
  discretion; there is no formal claim procedure published with the problem.
  No evidence found that the £200 has been claimed or paid to anyone.
- P(a,b) is the length of the Pierce expansion of b/a.

## 2. Current best bounds (timeline)

| Result | Upper bound on max_b P(a,b) | Source |
|---|---|---|
| Shallit (1986) | O(a^{1/2+ε}) (Archimedean) | Fibonacci Quart. 24 (1986) |
| Erdős–Shallit | O(a^{1/3+ε}) | cited in Chase–Pandey |
| Chase–Pandey (15 Nov 2022) | O(a^{1/3 − 2/177 + ε}) ≈ O(a^{0.32203}) | arXiv:2211.08374 |
| Yoo (21 Sep 2026, unrefereed Zenodo) | claims O(a^{3/10+ε}) = O(a^{0.3}) | Zenodo 22875524; self-declared "NOVELTY_NOT_ESTABLISHED", no formal certificate |
| **Davies (27 Oct 2026)** | **O(a^{β*+ε}), β* = (41301 − 3√82849)/137480 ≈ 0.2941336553** | Hexagon (hexagonmath.org), "Hankel determinants and the length of finite Pierce expansions"; also gives an elementary proof of 3/10+ε |

Lower bound: max_b P(a,b) ≫ log a / log log a for all large a
(Chase–Pandey 2022). The lcm construction gives P(a,b) ~ log a on the
subsequence a = lcm(1..k)−1, b = k.

Shallit's own talks page (`https://cs.uwaterloo.ca/~shallit/talks.html`,
crawled 2026-11-27) still lists the current bound as n^{3/10} "(LLM,
unpublished so far)" — i.e. Shallit has NOT yet registered Davies' 0.29413
result as the current bound (or the page is stale). Either way the frontier
moved twice in Sep–Oct 2026, both times by AI-driven efforts.

Davies paper details (from Hexagon listing, verified 2026-11-27):
- Method: Hankel determinants of a moment sequence along orbit tails +
  Castryck–Cluckers–Dittmann–Nguyen curve counting + effective Hilbert
  irreducibility sieve. Exponent approaches 5/17 = 0.2941176… as a limit;
  the paper comes within 1.61·10⁻⁵ of 5/17. Rational version:
  P(a,b) ≪ a^{4317/14677+ε} (Thm 10.9).
- "All results are formalised in Lean 4 with Mathlib." Repo:
  github.com/jasondavies/pierce-length-bound; Palomar registry
  PALOMAR-2026-10-27-000017. AI transparency statement: "This paper was
  produced entirely by artificial intelligence."
- "Shallit's conjectured O((log a)^2) bound remains open."
- CAUTION: the arXiv identifiers 2610.00598 / 2610.00588 that appear next to
  this paper in search results are WRONG (they resolve to an astro-ph and a
  stat paper respectively). The Davies paper is distributed via Hexagon, not
  arXiv, as far as could be established here.

Related 2026 checkpoint: Baraskar–Vukusic, "Bounds for sets of remainders"
(arXiv:2508.20853) §5, eq. (13) restates the Chase–Pandey bounds and confirms
the problem open (pre-Davies).

## 3. What counts as an improvement

- Upper: any exponent < 0.2941337 (Davies) with a proof; in practice Shallit
  would have to judge it "significant". Note Davies' own method has a hard
  barrier at 5/17 ≈ 0.2941176, so the next improvement needs a new idea, not
  a parameter tweak. A proof of O((log a)^2) would settle the problem.
- Lower: any improvement over ≫ log a / log log a (all large a), or a better
  constant/family on a subsequence. Finite examples alone do not prove an
  asymptotic lower bound.

## 4. What we computed (this session)

All code in this directory; runtimes are wall-clock on a loaded VM
(an Erdős-64 hunt was using ~93% of one core concurrently).

### 4a. Exact P(n) = max_{1≤a≤n} P(n,a) for n = 2..100000
- `pierce.c` — memoized iterative chain-length computation, O(n) modular
  operations per n (each x visited once). Compiled with gcc -O2.
- Output: `pierce_scan.csv` (99,999 rows: n, P(n), argmax a). Runtime ~63 s
  wall for n = 10001..100000 (plus 0.4 s for n ≤ 10000).
- `verify.py` — independent naive re-simulation (no shared memoization):
  full check n = 2..2000 (1,999 values, 0 mismatches); all 26 record values
  re-checked (0 mismatches); 60 random sampled values re-checked
  (0 mismatches).
- `analyze.py` — records and growth ratios; output `records.csv`.

Findings:
- max P(n) over n ≤ 10^5 is 35, attained at n = 93596 (a = 59745).
- 26 record values; P(n)/log n at records rises slowly from ~1.9 to ~3.4,
  while P(n)/(log n)^2 falls from ~0.87 to ~0.27 — consistent with growth
  near c·log n, far below the Davies upper envelope (max P(n)/n^0.29413
  = 2.81 over the range, i.e. actual values sit far under the proven bound,
  as expected; the bound is an asymptotic worst case, not tight at 10^5).
- Record chains beat the classical lcm construction's ratio P/log a ≈ 1.0
  by up to ~3.4× (e.g. n = 23399, P = 34, P/log n = 3.38). This is a
  finite observation only: it does not improve any asymptotic lower bound,
  because no parametric family generalizing the record examples was found.
- Record chains show a scaling phenomenon: the quotient sequence
  floor(n/b_j) of the n = 93596 = 4 × 23399 record shares its entire tail
  with the n = 23399 record (quotients 31, 63, 68, 110, 123, 153, 163, 259,
  262, 288, 329, 584, 599, 615, 806, 935, 974, 1017, 2924, 3342, 4679, 5849,
  7799, 11699, 23399). Suggests chains can be lifted by scaling, a possible
  (purely theoretical) direction for a lower-bound family — not pursued here.

### 4b. Verification of Shallit's Ω(log a) construction
- `lcm_check.py`: for a = lcm(1..k) − 1, b = k, confirms P(a,k) = k for
  k = 3..42 (a up to 2.19×10^17; k = 43 exceeds int64). P/log a ≈ 1.02–1.05
  for large k, matching the theory (chain k, k−1, …, 1, 0).

## 5. Verdict: PARK

Reasons:
1. **Frontier moved twice in the last ~2 months, both times by AI efforts.**
   Yoo (Sep 2026) claimed 3/10; Davies (Oct 2026) proved 0.29413 with a
   Lean 4 formalization. The low-hanging "significant improvement" has just
   been picked twice. Beating Davies needs a genuinely new idea past the
   5/17 method barrier — theory, not search.
2. **No finite computation can touch the prize.** The upper bound is an
   asymptotic proof problem; the lower bound needs a parametric family.
   Our exact P(n) table is real, verified data, but it is background, not
   prize-eligible: it neither proves a new exponent nor exhibits a new
   lower-bound family.
3. **Small, discretionary prize with unclear claim status.** £200, judged
   "significant" by Shallit personally; unknown whether Davies/Yoo have
   already approached him. Expected value of further effort here is low
   versus the open Erdős targets.
4. **No originality risk taken:** nothing here reproduces or claims Davies'/
   Yoo's work; our artifacts (exact P(n) table, records, lcm verification)
   are independently computed and labeled as such.

Kept as reference: the exact P(n) table to 10^5, the record chains (possible
seed for a future lower-bound-family investigation), and the source audit
above. Revisit only if (a) Shallit updates his page / clarifies the prize
status, or (b) a concrete new lower-bound family idea emerges from the
record-chain scaling pattern.
