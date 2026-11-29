# Claude-audit fixes — Record 8 (Erdős #64 C₃₂ obstruction)

Executed 2026-11-28, per the fresh-Claude gate audit (Follow-up 2):
verdict **PASS-WITH-NOTES**, flipping to PASS once items 1–3 below
resolve. All sources were opened and read directly (arXiv abstract
pages and arXiv HTML full texts), not taken from search snippets.
Edits are in `NOTE.md` §1–§2; `VERIFICATION.md` gained a summary
section ("Claude-audit fixes applied (2026-11-28)").

## Item 1 — Liu–Montgomery sentence: REWRITTEN (was must-change)

- **The defect.** The draft read: "The strong form is false —
  Liu–Montgomery 2020 (arXiv:2010.15802) proved that sufficiently
  large average degree forces all even cycle lengths in
  [(log ℓ)⁸, ℓ], hence a power-of-2 cycle — but δ = 3 remains
  untouched." The undefined label "strong form" made it ambiguous
  whose claim was false, and readable as if a form of the
  *conjecture* had been disproved — the opposite of what happened.
- **Verified facts.** (i) Erdős and Gyárfás believed the answer is
  negative, "and in fact for every r there must be a graph of
  minimum degree at least r without a cycle of length 2^k"
  (erdosproblems.com/64). (ii) Liu–Montgomery "solved [it] in the
  affirmative if the minimum degree is larger than some absolute
  constant … (therefore disproving the above stronger conjecture of
  Erdős and Gyárfás)", with the stronger theorem: sufficiently large
  average degree gives every even cycle length
  m ∈ [(log ℓ)⁸, ℓ] for some large ℓ (erdosproblems.com/64, citing
  [LiMo20]). (iii) The paper's own abstract: "an average degree
  condition is sufficient for this problem" (arXiv:2010.15802).
  (iv) Garcia (arXiv:2609.04686, §1): Liu–Montgomery "proved that a
  power-of-two cycle is forced once the average degree exceeds an
  absolute (uncomputed) constant, which refutes the stronger belief
  of Erdős and Gyárfás that no minimum degree suffices."
- **Disposition.** Sentence rewritten to state the theorem plainly:
  the conjecture is *true* for every sufficiently large minimum
  degree; what was disproved is Erdős–Gyárfás's stronger belief in
  counterexamples at every minimum degree; δ = 3 remains open.
  Full citation added: Hong Liu and Richard Montgomery, "A solution
  to Erdős and Hajnal's odd cycle problem", arXiv:2010.15802 (2020);
  J. Amer. Math. Soc. 36 (2023), 1191–1234. The label "strong form"
  is dropped.

## Item 2 — Markström currency: VERIFIED, then UPDATED with the stronger current bounds

- **The draft's claims check out but are stale.** "Royle: none on
  ≤ 15 vertices" — Garcia (arXiv:2609.04686, §1): the published
  state of the art was "any counterexample has at least 16 vertices,
  obtained by Royle's search through 15 vertices reported in [6]"
  ([6] = Markström 2004); Garcia also warns that the figure "17"
  circulating in secondary sources "is not supported by any primary
  source we could locate". Ducoffe–Dumitru (arXiv:2609.28594, §1):
  "In [19], Royle verified the conjecture for every graph of order
  at most 15." — "Markström: a cubic counterexample has ≥ 30
  vertices" — Garcia (§1): "For cubic graphs Markström showed that
  all cubic graphs on at most 28 vertices contain a 4-, 8- or
  16-cycle"; Ducoffe–Dumitru (§1): "In [15], Markström further
  verified the conjecture for every cubic graph of order at most
  29" (the same content: cubic orders are even). Full citation now
  in NOTE.md: K. Markström, "Extremal graphs for some problems on
  cycles in graphs", Congr. Numer. 171 (2004), 179–192 (per
  Garcia's reference [6]).
- **Balaji (Zenodo, 2026) — scope CONFIRMED.** Arjun Balaji,
  "Verifying the Erdős–Gyárfás Conjecture up to 31 Vertices with
  SAT Modulo Symmetries", Zenodo, 2026, doi:10.5281/zenodo.21190438.
  Scope, per the author's research page (arjunbalaji.in/research):
  the pipeline "verifies every graph of minimum degree 3 on at most
  31 vertices contains a cycle of length 4, 8 or 16", raising the
  counterexample bound to 32. Independently corroborated by both
  citing papers: Ducoffe–Dumitru (§1: "best known results … 31 for
  general graphs [2]", ref. [2] = Balaji with this DOI; §5,
  Theorem 5.1 discussion: "The previous bound for general graphs
  was 31 [2]") and Tranquilli (arXiv:2608.02675: "a public 2026
  SAT/SAT-Modulo-Symmetries computation excludes all
  minimum-degree-three graphs through order 31, giving the more
  broadly applicable bound n ≥ 32 [1]"). *Access note:* the Zenodo
  record page itself returned HTTP 403 to the audit browser (both
  via doi.org and zenodo.org) and was not re-opened; the scope rests
  on the author's page plus the two citing papers, which agree
  exactly. This is general graphs with δ ≥ 3 (not cubic-only), as
  the task asked to determine.
- **Tranquilli (arXiv:2608.02675) — scope CONFIRMED.** Julius
  Tranquilli, "A 60-Vertex Lower Bound for Cubic Bipartite
  Counterexamples to the Erdős–Gyárfás Conjecture", submitted
  2 Aug 2026. Abstract (read in full): "every simple cubic
  bipartite graph on at most 58 vertices contains a cycle of length
  4, 8, or 16. Consequently, any cubic bipartite counterexample …
  has at least 60 vertices, improving the established published
  lower bound for this class from 30 to 60." Scope: cubic bipartite
  only (certified exhaustive computation; also archived at
  doi:10.5281/zenodo.21695513).
- **Disposition.** NOTE.md §1's Markström/Royle bullet is replaced
  by a "Finite verification frontier" bullet carrying: Royle ≤ 15
  (→ counterexample ≥ 16); Markström cubic ≤ 28 (→ cubic
  counterexample ≥ 30), both dated and cited; then the superseding
  results — Balaji (any counterexample ≥ 32), Ducoffe–Dumitru's
  cubic verification to 48 (cubic counterexample ≥ 50), Tranquilli
  (cubic bipartite ≥ 60) — and an explicit relevance note: this
  record's n = 32 and n = 40 graphs are the first orders past
  Balaji's general frontier but, being cubic, sit *inside*
  Ducoffe–Dumitru's verified cubic range (≤ 48), so no cubic
  counterexample exists at those orders at all; only n = 56, 62, 64
  lie past the verified cubic frontier, and Tranquilli's bipartite
  bound does not apply to them.

## Item 3 — Garcia / Ducoffe–Dumitru details: ALL CONFIRMED IN THE FULL TEXTS

Claude could not see these details in the text it retrieved; each
was checked in the arXiv HTML full text.

| Detail as stated in NOTE.md | Full-text location | Verdict |
|---|---|---|
| Garcia: search "certified by DRAT proofs" | arXiv:2609.04686, abstract ("every level of the exhaustive search is certified by a DRAT proof checked with drat-trim") and §8 ("the static formula … was solved once by a standalone CaDiCaL 2.1.3 with DRAT proof logging, and the proof was checked with drat-trim. All twenty proofs were accepted (s VERIFIED)") | CONFIRMED in full text — kept, no hedge |
| Garcia: Exoo's f(5) ≤ 450 lemma false; construction repaired, bound stands | §4: Proposition 4.1 (the Tutte–Coxeter graph has an 8-cycle alternating between chord and outer edges; Exoo's G₄₅₀ as specified therefore contains a 32-cycle) and Theorem 4.2 (a corrected orientation gives a cubic graph on 450 vertices with no cycle of length 4, 8, 16 or 32; hence f(5) ≤ 450) | CONFIRMED in full text — kept |
| Garcia: first bound f(6) ≤ 32,640 | §5: Theorem 5.1 (f(k) ≤ 15·n₃(2^{k−2}+1) for k ≥ 4; "in particular f(6) ≤ 15·2176 = 32,640") | CONFIRMED in full text — kept |
| Ducoffe–Dumitru: verification for every graph of order ≤ 40 | arXiv:2609.28594, abstract; §1 ("Our contributions"); §5, Theorem 5.1, case (1) | CONFIRMED in full text — kept |
| Ducoffe–Dumitru: bipartite ≤ 66, cubic ≤ 48 | Same locations; Theorem 5.1, cases (2)–(3) | CONFIRMED in full text — kept |
| Ducoffe–Dumitru: > 2/3 degree-3 vertices (improving Carr's 4/7); biconnected or 1-clique-sum | Abstract; §2–§3 | CONFIRMED in full text — kept |

- **Reconciliation with the sourcing pass.** There is **no
  disagreement** to reconcile: every detail the sourcing worker
  reported from the abstracts is present, with the same content, in
  the full texts. Nothing in NOTE.md needed an "abstract reports"
  hedge, and nothing was softened or deleted under this item.
  Claude's non-visibility of these passages was a limitation of the
  text it retrieved, not an error in the record.

## Item 4 — Royle / Exoo: VERIFIED; glosses corrected

- **Royle ≤ 15** — verified (sources under item 2). NOTE.md now
  phrases it as "verified the conjecture for every graph of order
  at most 15 (reported in Markström 2004)".
- **Exoo f(4) ≤ 78** — Garcia (§1): "Exoo gave 54 ≤ f(4) ≤ 78";
  Remark 4.3 reconstructs and confirms Exoo's G₇₈ (no cycle of
  length 4, 8 or 16); Proposition 6.1: 78 is optimal among gadget
  designs on bases with at most 12 vertices. Source: G. Exoo,
  "Three graphs and the Erdős–Gyárfás conjecture", arXiv:1403.5636.
- **Exoo f(5) ≤ 450** — now cited as Exoo's bound *with Garcia's
  correction* (item 3): the original construction's lemma is false
  and the graph as specified contains a 32-cycle; the bound stands
  via Garcia's repaired orientation (Theorem 4.2).
- **Gloss fixes.** The old bullet glossed f(4) ≤ 78 as "(a δ ≥ 3
  graph avoiding {4, 8, 16} on 78 vertices)" — wrong on two counts:
  f(k) is defined over *cubic* graphs (Garcia, §1: "let f(k) denote
  the order of a smallest cubic graph with no cycle of length 2^m
  for any m ≤ k"), and the f(4) witness avoids 32 as well. NOTE.md
  now gives the definition and the corrected glosses. The §2
  sentence "Known {4,8,16}-free examples exist only at n ≥ 78
  (Exoo)" read as a proven lower bound of 78; it now reads that
  Exoo's example sits at n = 78 and that none exists on at most 28
  vertices (Markström).

## Item 5 — Kept intact (verified, not edited)

- The sentence "Garcia and Ducoffe–Dumitru supply broader research
  context for this problem; neither reproduces this record's C₃₂
  measurements." stands verbatim (NOTE.md §1); the newly added
  Balaji/Tranquilli material makes no reproduction implication
  either.
- The n = 40 C₃₂ = 36,455 flag sits in the §2 table's status column
  next to the number ("exact per the search-side counter
  (complete); the independent verifier's run was budget-capped at
  27,875 (incomplete) — consistent, not confirming (caveat b)"),
  and again in caveat (b) and VERIFICATION.md.
- The n = 24 / n = 62 rows remain excluded from the
  cross-validation scope (NOTE.md caveat (a) and §3;
  VERIFICATION.md, "Rows with no verifier artifact").
- The n = 64 discrepancy remains visible (NOTE.md caveat (c):
  working record's ≥ 73,354 vs the saved graph's 58,945;
  VERIFICATION.md, discrepancy 2).
- The struck Arevalo/"farev" C₁₆ = 56 comparison remains struck:
  it appears nowhere in NOTE.md; VERIFICATION.md mentions it only
  in the sourcing section that documents the strike.

## Files changed

- `NOTE.md` — §1: Liu–Montgomery passage rewritten; Markström/
  Royle bullet replaced by the finite-frontier bullet; Exoo bullet
  rewritten with definition and citations. §2: {4,8,16}-free
  examples sentence corrected.
- `VERIFICATION.md` — new section "Claude-audit fixes applied
  (2026-11-28)" summarising items 1–4.
- `AUDIT_FIXES.md` — this file.
