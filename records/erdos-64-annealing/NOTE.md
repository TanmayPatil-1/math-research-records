**Verification status: SUPERSEDED — calibration data (see §1). Labels: EXACT COMPUTATION + INDEPENDENT CROSS-VALIDATION (scoped precisely in §2 and VERIFICATION.md)**

# Erdős #64 (Erdős–Gyárfás): C₃₂ obstruction counts in simulated-annealing cubic graphs — a superseded calibration record

## 1. The problem, and why this record is superseded

Erdős problem #64 (Erdős–Gyárfás), per erdosproblems.com/64 (OPEN;
$1,000 Erdős prize), as stated in the working record
(`erdos64/RESULTS.md`, 2026-11-27):

> Every finite graph with minimum degree δ ≥ 3 contains a cycle of
> length 2^k (k ≥ 2)?

Erdős and Gyárfás believed the answer is NO — indeed, they believed
that for every r there are graphs with minimum degree at least r and
no power-of-2 cycle at all. Liu and Montgomery disproved that
stronger belief: sufficiently large average degree forces every even
cycle length in [(log ℓ)⁸, ℓ], for some large ℓ, hence in particular
a power-of-2 cycle (Hong Liu and Richard Montgomery, "A solution to
Erdős and Hajnal's odd cycle problem", arXiv:2010.15802 (2020);
J. Amer. Math. Soc. 36 (2023), 1191–1234). The conjecture is
therefore true for every sufficiently large minimum degree; the
case δ = 3 asked here remains open. A counterexample on n vertices
must avoid C₄, C₈, …, C_{2^k} for all 2^k ≤ n. All graphs in this
record are cubic (δ = 3 exactly).

**Superseded framing (read first).** This record is **calibration
data, not a frontier result and not a claim of novelty**. September
2026 literature already covers this ground more strongly:

- Daniel Garcia, "Small graphs without power-of-two cycles: a lower
  bound of 24, a correction to a construction of Exoo, and explicit
  bounds for f(k)", arXiv:2609.04686 (submitted 4 Sep 2026). By a
  SAT-based exhaustive search certified by DRAT proofs, every graph
  with δ ≥ 3 on at most 23 vertices contains a C₄ or a C₈; hence any
  counterexample has at least 24 vertices, and the smallest δ ≥ 3
  graph with no C₄ and no C₈ has exactly 24 vertices. The paper also
  shows that the lemma underlying Exoo's 450-vertex construction for
  f(5) ≤ 450 is false, repairs the construction (so the bound
  stands), and gives the first bound for f(6), f(6) ≤ 32,640.
- Guillaume Ducoffe and Bogdan Dumitru, "Towards a more structured
  search for Erdős-Gyárfás counter-examples", arXiv:2609.28594
  (submitted 23 Sep 2026). Structural properties of any minimal
  counterexample (more than 2/3 of its vertices have degree 3,
  improving Carr's 4/7; it is biconnected or a 1-clique-sum of two
  biconnected graphs), and verification of the conjecture for every
  graph of order at most 40, every bipartite graph of order at most
  66, and every cubic graph of order at most 48.

  Garcia and Ducoffe–Dumitru supply broader research context for
  this problem; neither reproduces this record's C₃₂ measurements.
- Finite verification frontier for counterexamples. Royle verified
  the conjecture for every graph of order at most 15 (reported in
  Markström 2004), so any counterexample has at least 16 vertices.
  Markström 2004 (K. Markström, "Extremal graphs for some problems
  on cycles in graphs", Congr. Numer. 171 (2004), 179–192) verified
  it for every cubic graph of order at most 28, so a cubic
  counterexample has at least 30 vertices. Both bounds are now
  superseded: Arjun Balaji ("Verifying the Erdős–Gyárfás Conjecture
  up to 31 Vertices with SAT Modulo Symmetries", Zenodo, 2026,
  doi:10.5281/zenodo.21190438) verified that every graph with
  minimum degree at least 3 on at most 31 vertices contains a cycle
  of length 4, 8 or 16, so any counterexample has at least 32
  vertices; and Ducoffe–Dumitru above verified the conjecture for
  every cubic graph of order at most 48, so a cubic counterexample
  has at least 50 vertices. For the cubic bipartite class, Julius
  Tranquilli ("A 60-Vertex Lower Bound for Cubic Bipartite
  Counterexamples to the Erdős-Gyárfás Conjecture",
  arXiv:2608.02675 (2026)) showed that every cubic bipartite graph
  on at most 58 vertices contains a cycle of length 4, 8 or 16,
  raising that class's published lower bound from 30 to 60.
  Relevance to this record: its n = 32 and n = 40 graphs are the
  first orders past Balaji's general verification frontier, but —
  being cubic — they sit inside Ducoffe–Dumitru's cubic
  verification range (order at most 48), so no cubic counterexample
  exists at those orders at all; only the n = 56, 62 and 64 graphs
  lie past the verified cubic frontier (and Tranquilli's bound does
  not apply to them, as they are not restricted to be bipartite).
- Exoo (G. Exoo, "Three graphs and the Erdős–Gyárfás conjecture",
  arXiv:1403.5636): f(4) ≤ 78 and f(5) ≤ 450, where f(k) is the
  order of a smallest cubic graph with no cycle of length 2^m for
  any m ≤ k. The f(4) witness is thus a cubic graph on 78 vertices
  with no cycle of length 4, 8, 16 or 32; the f(5) bound rests on
  the construction corrected by Garcia above (his Theorem 4.2: a
  cubic graph on 450 vertices with no cycle of length 4, 8, 16
  or 32).

The record is published only as a reproducibility artifact in this
repository's negative-results section: exact cycle counts for a set of
saved annealing checkpoints, documenting quantitatively *why* the
naive-annealing route stalls — the C₃₂ obstruction is dense, not
sparse. **No counterexample was found, none is claimed, and nothing
here is close to prize-eligible.**

## 2. This record

Simulated-annealing searches over cubic graphs (§3) produced saved
checkpoint graphs (`best*.json`). Their forbidden-length cycle counts
are:

| n | graph | C₄ | C₈ | C₁₆ | C₃₂ | status of the C₃₂ count |
|---|-------|----|----|-----|-----|--------------------------|
| 24 | best_n24.json | 0 | 0 | 228 | 0 (trivial: 32 > 24; not a stored count) | exact (see caveat a) |
| 32 | best2_n32.json | 0 | 4 | 208 | **8** | exact, both implementations complete |
| 40 | best2_n40.json | 0 | 1 | 471 | **36,455** | exact per the search-side counter (complete); the independent verifier's run was budget-capped at 27,875 (incomplete) — consistent, not confirming (caveat b) |
| 48 | best2_n48.json | 0 | 3 | 486 | ≥ 95,246 | lower bound only (search-side incomplete count) |
| 56 | best2_n56.json (= best_n56.json) | 0 | 0 | 186 | ≥ 174,732 | lower bound only (search-side incomplete count) |
| 62 | best_n62.json | 0 | 0 | 560 | not counted | search-side counts only |
| 64 | best2_n64.json | 0 | 0 | 907 | ≥ 58,945 | lower bound only (search-side incomplete count; caveat c) |

What this shows, stated narrowly:

- **C₄ was driven to 0 at every n tried** (n = 24, 32, 40, 48, 56, 62,
  64), in every saved graph.
- **C₈ was *not* driven to 0 at every n.** It is 0 at n = 24, 56, 62,
  64, but the best saved graphs still contain C₈ = 4 (n = 32), 1
  (n = 40), and 3 (n = 48). (The working record's prose assessment
  says C₄ and C₈ were "killed to 0 at every n tried"; its own table —
  and both verifiers — contradict that for C₈, and this note follows
  the table.)
- **{4,8}-free at the proven-minimal order:** the n = 24 graph has
  C₄ = C₈ = 0 (and C₃₂ = 0, vacuously informative since 32 > 24 is
  not a forbidden length at this order; it still has C₁₆ = 228, so it
  is not a counterexample). 24 is the proven-minimal order of a
  {4,8}-free δ ≥ 3 graph per Garcia (arXiv:2609.04686) above.
- **C₁₆ plateaus.** The best C₁₆ count obtained is 186 at n = 56;
  other orders gave 208–907. Short low-temperature refinements helped
  (255 → 186 at n = 56, per the working record) but the search did
  not approach 0 at any order. Known {4,8,16}-free cubic examples
  were built by structured gadget constructions, not raw local
  search — Exoo's sits at n = 78, and none exists on at most 28
  vertices (Markström; §1).
- **C₃₂ is the decisive obstruction, and it is dense.** Where the
  count is exact it is already large (8 at n = 32; 36,455 at n = 40),
  and the incomplete counts at n = 48, 56, 64 are lower bounds of
  95,246 / 174,732 / 58,945 respectively — i.e. of these, only the
  n = 56 bound exceeds 10⁵ (n = 48 falls just short, at 95,246). Breaking one 32-cycle per repair round made no measurable
  dent at n ≥ 40 (at n = 32 the repair rounds oscillated, C₃₂ bouncing
  between 8 and 17 with best 8).

**What is NOT claimed.** No counterexample to Erdős #64; no bound on
f(k) improved; no optimality for any saved graph (for n ≥ 48 the
search selected "best" graphs by comparing *incomplete* C₃₂ counts,
so the checkpoints are best-effort, not optima); no absence claim for
C₆₄ at n = 64 (the search found 0 sixty-four-cycles before its budget
cutoff with the count incomplete — that is not evidence of absence,
and the independent verifier only enumerates lengths ≤ 32).

Caveats on individual rows:

- (a) n = 24 (and n = 62): the counts stored in `best_n24.json` /
  `best_n62.json` come from the search program's own counting. No
  output file from either independent verifier for these two graphs
  is present in the working folder, so these two rows are **not**
  covered by the cross-validation label (see VERIFICATION.md).
- (b) n = 40, C₃₂ = 36,455: the search-side counter reports this
  count complete (`best2_n40.json`: `count_complete: {32: True}`;
  `hunt2_run.log`, repair round 1). The independent verifier
  (`verifier2_best2_n40.json.txt`) hit its per-length time budget at
  C₃₂ = 27,875 with `complete=False`. 27,875 ≤ 36,455 is consistent
  with the exact count but does not confirm it.
- (c) n = 64, C₃₂: the working record's table prints "≥ 73,354".
  That figure is the search log's *pre-repair* value
  (`hunt2_run.log`: "n=64 after SA: … 32: 73354"). The saved graph
  `best2_n64.json` itself stores C₃₂ = 58,945 (incomplete), matching
  the log's final-best line. This note reports the saved graph's
  figure, 58,945; the table value in the working record does not
  describe the saved graph.

## 3. Method and implementations, in exact detail

All code is Python (pure Python; ~25–40 ms/step, which limits how
far the searches could be pushed).

- `hunt.py` — simulated annealing over cubic graphs using
  degree-preserving switches, with an exact delta energy for lengths
  {4, 8, 16} (inclusion–exclusion path counting over touched edges).
  Per the working record, the delta counting was validated against
  brute force on the cube graph Q₃, and by full recounts after every
  run — all matched. Runs of ~1.5–8.4k steps. Produces
  `best_n{n}.json` with stored `counts_4_8_16`.
- `hunt2.py` — adds the full penalty set 2^k ≤ n. Exact per-step delta
  for L = 32 is infeasible in this setup (it needs simple-path counts
  of length 31), so L ≥ 32 is handled by an outer repair loop: exact
  canonical-DFS counts (budget-capped), extract one offending cycle,
  break it with the least-{4,8,16}-damaging switch, SA-polish, repeat.
  Produces `best2_n{n}.json` with stored `counts` and
  `count_complete` flags; run record in `hunt2_run.log`.
- `verify.py` — independent verifier #1: canonical-DFS cycle
  enumeration (own code, does not import the search programs), a
  brute-force combinations cross-check for C₄, and a time-boxed exact
  DFS count of 32-cycles; checks minimum degree from the raw edge
  list.
- `verify2.py` — independent verifier #2: canonical DFS per length
  (own code), enumerating **all** cycle lengths 3..min(n, 32),
  checking δ ≥ 3, simplicity, and multi-edges from the raw edge list.
  Each length has a per-length time budget (default 20 s); a length
  whose budget expires is reported with `complete=False` and its
  partial count is a lower bound. Outputs in `verifier2_*.json.txt`
  and `verify2_batch1.log` / `verify2_batch2.log`.

**Exactly what was cross-validated.** `verify2.py`'s completed counts
agree exactly with the search-side stored counts for C₄, C₈, and C₁₆
at n = 32, 40, 48, 56, and 64, and for C₃₂ at n = 32 (8, complete in
both). For C₃₂ at n ≥ 40, `verify2.py`'s budget-capped partial counts
(27,875 at n = 40; 44,354 at n = 48; 30,429 for best2_n56 and 44,602
for best_n56 — the same graph, counted in two separate capped runs)
are all ≤ the search-side figures, i.e. consistent lower bounds, not
confirmations. The n = 24 and n = 62 rows have no verifier output
files in the working folder.

## 4. Honest scope

This is a negative/calibration record about one search method
(Python-speed simulated annealing with a repair loop) on one problem.
It quantifies an obstruction for that method; it says nothing about
the truth of Erdős #64, and the September 2026 literature cited in §1
supersedes it as a picture of the frontier. The working record's own
verdict, which this note adopts: park the naive-annealing route; a
scale-up would be rational only with a compiled annealer (≥ 100× step
rate) and/or gadget-based construction. The durable output is the
artifacts — code plus verified saved graphs — not any claim.

## Source + Provenance

Working record: `erdos64/RESULTS.md` in the program archive (updated
2026-11-27), with `hunt.py`, `hunt2.py`, `refine.py`, `verify.py`,
`verify2.py`, `best_n24.json`, `best_n56.json`, `best_n62.json`,
`best2_n32.json`, `best2_n40.json`, `best2_n48.json`,
`best2_n56.json`, `best2_n64.json`, `verifier2_best2_n32.json.txt`,
`verifier2_best2_n40.json.txt`, `verifier2_best2_n48.json.txt`,
`verifier2_best2_n56.json.txt`, `verifier2_best2_n64.json.txt`,
`verifier2_best_n56.json.txt`, `verify2_batch1.log`,
`verify2_batch2.log`, `hunt2_run.log`.
Provenance: Bucephalus agent(s), directed by Tanmay Patil; working
record 2026-11-27.
