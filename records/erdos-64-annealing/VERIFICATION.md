# Verification — erdos-64-c32-obstruction

**Labels backed:** EXACT COMPUTATION + INDEPENDENT CROSS-VALIDATION,
each scoped below. This record is **not** labelled INDEPENDENTLY
REPRODUCED: the independent verifier did not fully re-derive the
headline C₃₂ counts at n ≥ 40 (its per-length budget expired; see
"C₃₂ at n ≥ 40"). It is also labelled SUPERSEDED in NOTE.md — a
framing status, not an evidence label: September 2026 literature
covers this ground more strongly, and the record is calibration data.

## EXACT COMPUTATION — what backs it

Cycle counts produced by exact enumeration (canonical DFS counting
of simple cycles; no sampling, no heuristics in the *counting* step —
the heuristics are in how the graphs were *found*, not in how they
were counted):

- Search-side counters (`hunt.py` full recounts; `hunt2.py` exact
  canonical-DFS counts) stored in each `best*.json`. `hunt2.py`'s
  counts carry explicit completeness flags (`count_complete`).
- Exact (complete) C₃₂ counts: **8 at n = 32** and **36,455 at
  n = 40**, both with `count_complete: {32: True}` in
  `best2_n32.json` / `best2_n40.json`, matching `hunt2_run.log`
  (n = 32 repair round 1; n = 40 repair round 1, final best).
- C₄ / C₈ / C₁₆ counts at every saved graph, as tabulated in NOTE.md
  §2 — exact wherever the enumerating run completed, which includes
  all lengths ≤ 16 in every `verify2.py` output file present
  (completeness above length 16 varies by graph — n = 48 has
  C₂₆–C₂₈ incomplete and n = 64 has C₂₂ and above incomplete; see
  the per-length flags in the verifier outputs).

Lower bounds are **not** exact counts and are not labelled as such:
C₃₂ at n = 48 (≥ 95,246), n = 56 (≥ 174,732), and n = 64 (≥ 58,945)
are incomplete search-side counts (`count_complete: {32: False}`);
NOTE.md prints them only with "≥".

## INDEPENDENT CROSS-VALIDATION — what backs it, and its limits

`verify2.py` is a separate implementation (own canonical-DFS code;
does not import the search programs' counting logic) that re-reads
each saved graph's raw edge list, checks simplicity, absence of
multi-edges, and δ ≥ 3, and enumerates all cycle lengths
3..min(n, 32) under a per-length time budget (default 20 s),
reporting `complete=True/False` per length. `verify.py` is a second
independent verifier (canonical DFS plus a brute-force combinations
cross-check for C₄).

Where `verify2.py` completed, it agrees **exactly** with the
search-side stored counts:

- n = 32: C₄ = 0, C₈ = 4, C₁₆ = 208, C₃₂ = 8 — all complete, full
  agreement (`verifier2_best2_n32.json.txt`).
- n = 40: C₄ = 0, C₈ = 1, C₁₆ = 471 — complete, agreement.
- n = 48: C₄ = 0, C₈ = 3, C₁₆ = 486 — complete, agreement.
- n = 56: C₄ = 0, C₈ = 0, C₁₆ = 186 — complete, agreement (both
  `verifier2_best2_n56.json.txt` and `verifier2_best_n56.json.txt`;
  the two files are the same graph).
- n = 64: C₄ = 0, C₈ = 0, C₁₆ = 907 — complete, agreement.

## C₃₂ at n ≥ 40 — explicitly NOT cross-validated as exact

- n = 40: `verify2.py` reached 27,875 with `complete=False`
  (budget-capped). This is consistent with the exact 36,455
  (27,875 ≤ 36,455) but does not confirm it. The exactness of 36,455
  rests on the search-side counter alone.
- n = 48: `verify2.py` partial count 44,354 (`complete=False`) vs the
  search-side lower bound 95,246. Both are lower bounds from
  incomplete enumerations; neither confirms the other, and no exact
  count exists in the artifacts.
- n = 56: `verify2.py` partial counts 30,429 (best2_n56) and 44,602
  (best_n56) in two separate capped runs of the same graph, vs the
  search-side lower bound 174,732. Same status as n = 48.
- n = 64: `verify2.py` partial count 24,131 (`complete=False`) vs the
  search-side lower bound 58,945 for the saved graph. Same status.

## Rows with no verifier artifact

No `verify.py` or `verify2.py` output file for `best_n24.json` or
`best_n62.json` is present in the working folder. Their counts
(n = 24: C₄ = 0, C₈ = 0, C₁₆ = 228; n = 62: C₄ = 0, C₈ = 0,
C₁₆ = 560; C₃₂ not counted at n = 62) rest on `hunt.py`'s own
counting as stored in the JSON files, backed only by the working
record's statement that `hunt.py`'s delta counting was validated
against brute force on Q₃ and by full recounts after every run.
They are included under EXACT COMPUTATION (search-side) only, and
are excluded from the cross-validation claim.

## Discrepancies found in the source artifacts (and how NOTE.md resolves them)

1. **C₈ "killed to 0 at every n".** `RESULTS.md`'s assessment prose
   says this; its own results table, the `best2_*.json` stored
   counts, `hunt2_run.log`, and every `verifier2_*.txt` agree
   instead that C₈ = 4 (n = 32), 1 (n = 40), 3 (n = 48). NOTE.md
   follows the table/artifacts and corrects the prose claim.
2. **n = 64 C₃₂.** `RESULTS.md`'s table prints ≥ 73,354, which is
   `hunt2_run.log`'s pre-repair "after SA" value. The saved graph
   `best2_n64.json` stores 58,945 (incomplete), matching the log's
   final-best and ALL DONE lines. NOTE.md reports 58,945 for the
   saved graph.
3. **"All counts cross-verified by two independent
   implementations"** (the `RESULTS.md` table header) is accurate
   only for the completed counts listed above. For C₃₂ at n ≥ 40 it
   overstates the artifacts; NOTE.md and this file scope the claim
   accordingly.

## Sourcing corrections applied after the GPT gate (2026-11-28)

The GPT gate (watch item (b)) required the §1 supersession references
to be verified against primary sources, or struck. Outcome
(full detail in `SOURCING_FIX.md` in this folder):

1. **arXiv:2609.04686 — author identified and cited in full.** The
   paper is Daniel Garcia, "Small graphs without power-of-two
   cycles: a lower bound of 24, a correction to a construction of
   Exoo, and explicit bounds for f(k)", submitted 4 Sep 2026
   (verified at https://arxiv.org/abs/2609.04686). NOTE.md §1 now
   cites it with author, title, and date, and states what it
   establishes. This is the same paper GPT's ruling described as
   "Daniel Garcia's September 4, 2026 preprint".
2. **Ducoffe–Dumitru — verified and cited in full.** Guillaume
   Ducoffe and Bogdan Dumitru, "Towards a more structured search
   for Erdős-Gyárfás counter-examples", arXiv:2609.28594, submitted
   23 Sep 2026 (verified at https://arxiv.org/abs/2609.28594).
   NOTE.md §1 now cites it directly and states what it establishes;
   it also states explicitly that Garcia and Ducoffe–Dumitru supply
   broader context and do not reproduce this record's C₃₂
   measurements.
3. **STRUCK: the farev / Arevalo simulated-annealing comparison.**
   Earlier drafts stated (§1) that an independent SA hunt reported
   in a July 2026 Mathematica note ("farev") reached a {4,8}-free
   cubic graph on 56 vertices with 56 sixteen-cycles, and (§2) that
   this record's best C₁₆ count of 186 at n = 56 compared "against
   56 in the published SA hunt". The note's primary source could not
   be located or inspected despite extensive searching (web search,
   MathWorld, the Garcia paper's full text, community/note
   repositories), so both claims have been removed from NOTE.md.
   This record's own C₁₆ figures are unaffected: they rest on the
   saved graphs and verifier outputs listed below. (GPT's ruling
   also asked that, if cited, the result be described as a publicly
   reported computational result rather than a peer-reviewed one;
   with the primary source uninspected, the claims are struck
   instead.)

## Claude-audit fixes applied (2026-11-28)

The fresh-Claude gate audit returned PASS-WITH-NOTES, flipping to
PASS once three items resolved. Full detail in `AUDIT_FIXES.md` in
this folder. Summary:

1. **Liu–Montgomery sentence rewritten.** The earlier wording ("The
   strong form is false — …") was ambiguous about whose claim was
   false. Verified against arXiv:2010.15802 and erdosproblems.com/64:
   Liu–Montgomery proved the conjecture for all sufficiently large
   (average, hence minimum) degrees, thereby disproving
   Erdős–Gyárfás's stronger belief that counterexamples exist at
   every minimum degree. NOTE.md §1 now states this plainly, with
   the full citation (J. Amer. Math. Soc. 36 (2023), 1191–1234);
   the label "strong form" is dropped.
2. **Finite-frontier bounds updated.** The Markström 2004 statements
   (Royle: none on ≤ 15 vertices; cubic counterexample ≥ 30) were
   verified but are no longer current. NOTE.md §1 now adds Balaji
   (Zenodo, 2026, doi:10.5281/zenodo.21190438: all δ ≥ 3 graphs on
   ≤ 31 vertices verified, so any counterexample has ≥ 32
   vertices), Ducoffe–Dumitru's cubic verification to order 48
   (cubic counterexample ≥ 50), and Tranquilli (arXiv:2608.02675:
   cubic bipartite counterexample ≥ 60), with an explicit relevance
   note for this record's orders.
3. **Garcia / Ducoffe–Dumitru details confirmed in the full texts**
   (arXiv HTML versions): Garcia's DRAT certification (§8 of
   arXiv:2609.04686), the Exoo f(5) construction repair (§4), and
   f(6) ≤ 32,640 (§5, Theorem 5.1); Ducoffe–Dumitru's 40 / 66 / 48
   verification bounds (abstract, §1, §5 Theorem 5.1 of
   arXiv:2609.28594). No wording needed softening; there is no
   disagreement with the abstract-based sourcing pass.
4. **Exoo glosses corrected.** f(k) is now defined as in the sources
   (smallest *cubic* graph with no cycle of length 2^m, m ≤ k), the
   f(5) ≤ 450 bound is cited with Garcia's correction, and the §2
   "{4,8,16}-free examples" sentence no longer reads as a proven
   lower bound of 78.

## Files in the working record relied on

- `RESULTS.md` — primary narrative source (problem statement, prior
  work, method, results table, assessment).
- `best_n24.json`, `best_n56.json`, `best_n62.json`,
  `best2_n32.json`, `best2_n40.json`, `best2_n48.json`,
  `best2_n56.json`, `best2_n64.json` — saved graphs with stored
  counts and completeness flags.
- `verifier2_best2_n32.json.txt`, `verifier2_best2_n40.json.txt`,
  `verifier2_best2_n48.json.txt`, `verifier2_best2_n56.json.txt`,
  `verifier2_best2_n64.json.txt`, `verifier2_best_n56.json.txt`,
  `verify2_batch1.log`, `verify2_batch2.log` — independent verifier
  outputs.
- `hunt2_run.log` — search run record (per-round counts and
  completeness, final-best summary).
- `hunt.py`, `hunt2.py`, `refine.py`, `verify.py`, `verify2.py` —
  implementations (read for method and independence).

## Provenance

Bucephalus agent(s), directed by Tanmay Patil. Working record:
`erdos64/RESULTS.md`, 2026-11-27. Record status: SUPERSEDED
calibration data — see NOTE.md §1.
