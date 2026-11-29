# Sourcing fix — Record 8 (Erdős #64 C₃₂ obstruction)

Executed 2026-11-28, per the GPT gate ruling on watch item §5.3 of
`GATE_PACKET_record8_erdos-64-c32-obstruction.md`: ruling **(b)** —
primary-source verification of the supersession references before the
Claude audit, with unsupported attributions struck. All sources below
were opened and read directly (arXiv abstract pages / full text), not
taken from search snippets.

## Reference-by-reference outcome

### 1. Daniel Garcia preprint (Sep 4, 2026) — VERIFIED; it is arXiv:2609.04686

- **Primary source:** https://arxiv.org/abs/2609.04686 (abstract page
  read in full; HTML full text also inspected).
- **Exact citation:** Daniel Garcia, "Small graphs without
  power-of-two cycles: a lower bound of 24, a correction to a
  construction of Exoo, and explicit bounds for f(k)", arXiv:2609.04686
  [math.CO], submitted 4 Sep 2026. Sole author. Graphs, scripts and
  certificates archived at doi:10.5281/zenodo.22180583.
- **What it establishes (per the abstract):** by a SAT-based exhaustive
  search certified by DRAT proofs, every graph with minimum degree at
  least 3 on at most 23 vertices contains a cycle of length 4 or 8;
  consequently any counterexample has at least 24 vertices, and the
  smallest δ ≥ 3 graph with no 4-cycle and no 8-cycle has exactly 24
  vertices. The lemma underlying Exoo's 450-vertex construction for
  f(5) ≤ 450 is false (the Tutte–Coxeter graph contains alternating
  8-cycles; the graph as specified contains 32-cycles); the
  construction is repaired and verified, so the bound stands. An exact
  window calculus gives f(k) ≤ 15·n₃(2^{k−2}+1) for k ≥ 4, in
  particular f(6) ≤ 32,640 — the first bound for f(6). Exoo's
  78-vertex witness for f(4) ≤ 78 is optimal among gadget designs on
  bases with at most 12 vertices.
- **Note:** GPT's ruling treated "the Garcia preprint" and
  "arXiv:2609.04686" as two items; they are one and the same paper
  (Garcia is the author of 2609.04686, submitted Sep 4, 2026).

### 2. Ducoffe–Dumitru — VERIFIED (GPT's arXiv ID was correct)

- **Primary source:** https://arxiv.org/abs/2609.28594 (abstract page
  read in full).
- **Exact citation:** Guillaume Ducoffe and Bogdan Dumitru, "Towards
  a more structured search for Erdős-Gyárfás counter-examples",
  arXiv:2609.28594 [math.CO], submitted 23 Sep 2026.
- **What it establishes (per the abstract):** structural properties of
  any minimal counterexample — the fraction of its degree-3 vertices
  exceeds 2/3 (improving Carr 2026's 4/7), and it is either biconnected
  or the 1-clique-sum of two biconnected graphs; and verification of
  the conjecture for every graph of order at most 40, every bipartite
  graph of order at most 66, and every cubic graph of order at most 48.

### 3. Arevalo ("farev") SA note — STRUCK (primary source not inspectable)

- **The claim as drafted:** a July 2026 Mathematica note by "farev"
  (Fabian Arevalo) reported SA hunts reaching a {4,8}-free cubic graph
  on 56 vertices with only 56 sixteen-cycles — the source of the
  draft's "186 vs 56" comparison at n = 56.
- **Search performed:** repeated web searches (author name, handle
  "farev", the specific figures, Wolfram Community / Mathematica
  StackExchange / Zenodo / Hexagon angles); MathWorld's
  Erdős–Gyárfás page and AI-Assisted Results index; the full text of
  Garcia (arXiv:2609.04686) — no citation of any annealing hunt. The
  author is real (a 2026 unrefereed AI-assisted note by Arevalo on
  peaceable queens is cited by a third party), but no Erdős–Gyárfás
  note by him could be located at any inspectable primary source.
- **Disposition:** per ruling (b), the claim is struck rather than
  carried on the pipeline summary's authority. GPT's fallback wording
  condition (describe it as "a publicly reported computational
  result", not peer-reviewed) is therefore moot for this record.

### 4. arXiv:2609.04686 — VERIFIED (see item 1)

The draft's unattributed citation ("Sep 2026, SAT + DRAT-certified:
no counterexample on ≤ 23 vertices; smallest {4,8}-free δ ≥ 3 graph
has exactly 24 vertices") is substantively accurate against the
abstract and is now cited in full as Garcia (2026), above.

## Exact edits made

**NOTE.md §1** (superseded framing):

1. Replaced the hedge "(the backlog's summary names Ducoffe–Dumitru
   and Garcia; the working record's prior-work section documents,
   among others)" with direct citations; no backlog-summary-derived
   reference remains anywhere in the draft.
2. Replaced the bare bullet "arXiv:2609.04686 (Sep 2026, SAT +
   DRAT-certified): …" with a full bibliographic bullet for Garcia
   (author, title, arXiv ID, submission date) stating what the paper
   establishes, including the Exoo-construction repair and the first
   f(6) bound.
3. Added a full bibliographic bullet for Ducoffe–Dumitru
   (arXiv:2609.28594) stating what it establishes, followed by the
   sentence: "Garcia and Ducoffe–Dumitru supply broader research
   context for this problem; neither reproduces this record's C₃₂
   measurements." (GPT wording condition.)
4. Removed the farev bullet in full ("An independent
   simulated-annealing hunt (farev/Matematica note, Jul 2026) reached
   a {4,8}-free cubic graph on 56 vertices with only **56**
   sixteen-cycles — far better than this record's best of 186 at the
   same order (see §2).").
5. Exoo bullet: removed "f(6) ≤ 32,640" from the Exoo attribution
   (that bound is Garcia's, now stated in his bullet) and pointed the
   f(5) ≤ 450 entry at Garcia's repair.

**NOTE.md §2:**

6. C₁₆ bullet: removed "against 56 in the published SA hunt at the
   same order (§1)"; the bullet now reports only this record's own
   figure (best 186 at n = 56; other orders 208–907).
7. The minimal-order sentence now reads "per Garcia
   (arXiv:2609.04686) above" instead of "per arXiv:2609.04686 above".

**NOTE.md §3:**

8. Removed the unreferenced comparative clause "which is the main
   reason these counts trail the published SA frontier" (it leaned on
   the struck SA comparison); the sentence now reads "which limits
   how far the searches could be pushed".

**VERIFICATION.md:**

9. Added the section "Sourcing corrections applied after the GPT
   gate (2026-11-28)" recording items 1–3 above, including the strike
   and its reason, and a pointer to this file.

Nothing else in the draft was changed; the SUPERSEDED status line,
framing, count table, caveats, and labels are untouched. The §4
honest-scope sentence "the September 2026 literature cited in §1
supersedes it" now rests on the two verified September 2026 papers
(Garcia; Ducoffe–Dumitru) plus the working record's prior-work items.
