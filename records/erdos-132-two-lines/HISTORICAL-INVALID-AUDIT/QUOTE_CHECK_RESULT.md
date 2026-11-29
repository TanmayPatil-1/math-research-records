# Quote-check result — A6 blind Claude audit of "Rare distances on two lines"

**Date:** 2026-11-29 16:24 ET. **Checker:** fleet (mechanical, per
`QUOTE_CHECK_PROTOCOL.md`, pre-registered 2026-11-29 before the audit was run).
**Pinned manuscript:** `audit/claude-a6/two-lines-final.tex`, sha256
`2d8ab3da16085ade899fd36836d4fb2c2844398243f48852b8c28e8dc8153ea8` —
**re-verified before the check: MATCH.** Companion PDF sha256
`8ec6e27ba98e5167797becc8af90fa32acc47663506956ddb2d0c14fa34f57b5` — MATCH.
**Audit checked:** `audit/claude-a6/AUDIT_REPORT.md` (verdict as returned:
SOUND WITH REPAIRS).

## Governing rule (protocol, step 2, quoted verbatim)

> **Substring check.** For each quotation: normalize whitespace (collapse
> runs of whitespace/newlines to single spaces, trim) in both the quotation
> and the pinned `.tex` source, then test exact substring membership.
> LaTeX-level differences count as failures unless they are purely the
> whitespace normalization above (e.g. a quotation that silently drops a
> `$`, changes a symbol, or alters a word is a FAIL, not a match).

The auditor worked from the rendered PDF, so most of its quotations are
renderings of the LaTeX source. Per the tasking for this check, quotations
differing from the source **only** by LaTeX markup/rendering (`$…$`,
`\times`→`×`, `\lfloor`→`⌊`, operator spacing, hyphen→minus sign,
`\ref{…}`→printed lemma number) are recorded below as **MARKUP-VARIANT**
with the exact source text shown. Under the protocol's literal step-2 text
(quoted above) those items are also step-2 FAILs; the disposition in
`AUDIT_DISPOSITION.md` does **not** depend on that stricter reading, because
quotation Q8 fails under **both** readings (see below).

## Quotation inventory

16 quoted strings appear in `AUDIT_REPORT.md`. Two are excluded from Q:
the owner's preamble (the auditor's own words, not attributed to the
manuscript) and `"at height √M"` in Finding 1, which is the auditor's
*proposed replacement text*, not a quotation of the manuscript.
**Q = 14** quotations attributed to the manuscript or the packet sources.

## Per-quotation results

| # | Quotation (as in the audit) | Claimed source / pinpoint | Result | Exact source text and location |
|---|---|---|---|---|
| Q1 | "Rare distances on two lines" | manuscript title | **FOUND** | `{\Large\bfseries Rare distances on two lines}` (also `pdftitle`), .tex title block |
| Q2 | "applied with the translating set T = A × A" | manuscript, §1 convexity derivation | **MARKUP-VARIANT** | .tex line 51: "applied with the translating set $T=A\times A$" — differs only by `$…$`, `\times`→`×`, spacing around `=` |
| Q3 | "with a certain absolute constant 0 < c < 1" | ENR, via `SOURCES_ENR.md`, printed p. 195 | **MARKUP-VARIANT** | `SOURCES_ENR.md`, Theorem 1 blockquote: "with a certain absolute constant $0 < c < 1$" — differs only by `$…$` |
| Q4 | "intersect in at least 2\|S\| − q > \|S\|/2 points" | manuscript, Lemma 2 (l:row) | **MARKUP-VARIANT** | .tex line 65 (inside the proof of `\label{l:row}`, lemma at line 59): "intersect in at least $2\|S\|-q>\|S\|/2$ points" — differs only by `$…$`, spacing, hyphen→minus |
| Q5 | "at most n" | manuscript, §5 parallel construction | **MARKUP-VARIANT** | .tex line 128: "which is at most $n$" — differs only by `$…$` |
| Q6 | "Each is heavy" | manuscript, §6 finite instance | **FOUND** | .tex line 135: "Each is heavy." (exact substring) |
| Q7 | "one point at height M above ⌊(m−1)/2⌋" | manuscript, intersecting construction (Finding 1) | **NOT-FOUND — FABRICATED** | No such text exists. The actual sentence, .tex line 130: "one point at height $\sqrt M$ above $\lfloor(m-1)/2\rfloor$". The quotation **omits `\sqrt` (√)**, a symbol present in the source and in the rendered PDF (pdftotext: "one point at height √…"). Dropping it changes the mathematical meaning: height M vs. height √M (squared height M). This is the protocol's step-2 "changes a symbol" case, not a markup-rendering difference. |
| Q8 | "with squared height M" | manuscript, parallel construction (Finding 1) | **MARKUP-VARIANT** | .tex line 128: "with squared height $M$" — differs only by `$…$` |
| Q9 | "Lemma 3 would give D ≥ 2m − O(n^{2/3}) > 3n/2 + O(1)" | manuscript, intersecting case (Finding 3) | **MARKUP-VARIANT** | .tex line 104: "Lemma~\ref{l:pins} would give $D\ge2m-O(n^{2/3})>3n/2+O(1)$" — differs only by `\ref`→printed "Lemma 3", `$…$`, `\ge`→`≥`, spacing, hyphen→minus |
| Q10 | "m ≥ n/2" | manuscript (Finding 3) | **MARKUP-VARIANT** | .tex line 102: "Write $m\ge n/2$ for its size" — differs only by `$…$`, `\ge`→`≥`, spacing |
| Q11 | "The proof of Lemma 3 gives E = \|H ∩ C\| = O(n^{2/3})" | manuscript (Finding 4) | **MARKUP-VARIANT** | .tex line 106: "The proof of Lemma~\ref{l:pins} gives $E=\|H\cap C\|=O(n^{2/3})$" — differs only by `\ref`→"Lemma 3", `$…$`, `\cap`→`∩`, spacing |
| Q12 | "(1−o(1))2^{r−1} − O(1)" | manuscript (Finding 5) | **MARKUP-VARIANT** | .tex line 130: "$(1-o(1))2^{r-1}-O(1)$" — differs only by `$…$`, hyphen→minus |
| Q13 | "revision pinned at the link, accessed 29 November 2026" | manuscript, reference [7] (Finding 6) | **FOUND** | .tex line 153, `\bibitem{begcdn}` (7th bibitem): "revision pinned at the link, accessed 29 November 2026." (exact substring) |
| Q14 | "subject to completion of the author's substantive human review" | manuscript, disclosure (Finding 7) | **FOUND** | .tex line 24: "subject to completion of the author's substantive human review." (exact substring) |

**Counts:** Q = 14. FOUND (exact, whitespace-normalized): 4 (Q1, Q6, Q13,
Q14). MARKUP-VARIANT: 9 (Q2, Q3, Q4, Q5, Q8, Q9, Q10, Q11, Q12).
NOT-FOUND: 1 (Q7). **Fabrication count: 1 under any reading (Q7).**
Step-2 failures under the protocol's literal text: 10 of 14 (the 9
markup variants + Q7).

**Pinpoint check (protocol step 3):** every other quotation's stated
pinpoint is correct — Q4 occurs inside the proof of Lemma `l:row`; Q9/Q11
occur at the intersecting-case lines the findings cite; Q13 is in bibitem
[7] (`begcdn`); the auditor's reference numbering ([2]=clemen, [3]=sssz,
[6]=wigert, [7]=begcdn, [8]=kw, [9]=sol) matches the bibliography order.
Q7's pinpoint (the intersecting construction) is the right location, but
the quoted text at that location is not what the manuscript says — see
Finding-1 premise check in `AUDIT_DISPOSITION.md`.

## Numerical check (protocol step 4) — against `COMPUTE_FACTS.md`

| Claim in the audit | Reference | Result |
|---|---|---|
| 22,366 pairs | COMPUTE_FACTS: 22,366 | MATCH |
| Shared lengths 53, 19, 13, 11 (§6 "Manuscript" column) | .tex line 135: "the four shared lengths $53,19,13,11$" | MATCH |
| Shared (d, s): 11 (4), 13 (8), 19 (16), 53 (52) | derived: s² = d² − 105 → 16, 64, 256, 2704 = 4², 8², 16², 52² | MATCH (exact) |
| Multiplicities 394, 382, 354, 214 (for d = 11, 13, 19, 53) | COMPUTE_FACTS: 394 / 382 / 354 / 214 | MATCH |
| Largest non-shared multiplicity 210 | COMPUTE_FACTS: 210 | MATCH |
| Rare distances 203 | COMPUTE_FACTS: 203; .tex line 135 | MATCH |
| Distinct distances 207; manuscript "not stated" | COMPUTE_FACTS: 207; "207" does not occur in the .tex | MATCH (both) |
| §5 intersecting count: n=212, M=105 → D = R = 312 = 316 − 4 | auditor's own construction count. Arithmetic: 316 − 4 = 312 ✓. Consistency with .tex line 130: list total (m−1) + (1 + ⌈(m−1)/2⌉) at m = 211 is 210 + 106 = 316 ✓; M = 105 has exactly 4 factor pairs a<b ((1,105), (3,35), (5,21), (7,15)), each reducing the distinct count by one per the manuscript ✓ | CONSISTENT |
| B = 2k + C(k,2) ≤ 104 | arithmetic at k = 13: 26 + 78 = 104 ✓; formula matches .tex line 104 | MATCH |
| n − R = 1 + 2S_h + S_r consistent with n−R ≤ 1+2E | 212 − 203 = 9 = 1 + 2·4 (S_h = 4, S_r = 0) ✓ | CONSISTENT |
| Brute-force ranges (Lemma 2, L ≤ 22; multiplicity, n = 210–213; three lines, m = 2..40) | auditor's own computations, presented as such; outside COMPUTE_FACTS scope | AUDITOR-ATTESTED (not fleet-verified, not contradicted) |

No numerical claim contradicts `COMPUTE_FACTS.md`.

## External-claim check (protocol step 5)

| Claim | Scoping in the audit's own words | Assessment |
|---|---|---|
| ENR Theorem 1 / eq. (2.3) | "VERIFIED against the extract only… I did not check the publisher PDF." | Pinpoint supports it: `SOURCES_ENR.md` quotes (2.3) with "a certain absolute constant $0 < c < 1$", printed p. 195. Honestly scoped. SUPPORTED |
| Petridis, Theorem 1.2 | "VERIFIED, arXiv version" | External source, **not in the packet**; cannot be checked against packet material. Recorded as auditor-attested, not fleet-verified. |
| Elsholtz–Technau–Technau maximal-order formula | "VERIFIED via that secondary statement. I did not access Wigert's 1907 paper." | External source, not in the packet. Honestly scoped; auditor-attested, not fleet-verified. (The manuscript's `\bibitem{wigert}` does cite arXiv:1709.04799 for the formula.) |
| References [2], [3], [7], [8], [9] | "Those are UNVERIFIED." | Acceptable under step 5 only if the verdict does not rest on them. The audit's verdict rests on its own reconstruction — and, decisively, on Finding 1, which fails on its own terms (see disposition). |

## Bottom line

One quotation (Q7) is fabricated in the protocol's sense under **any**
reading of step 2: it drops the symbol `\sqrt` that is present in both the
pinned source and the rendered PDF the auditor read, reversing the meaning
of the sentence it purports to quote. Nine further quotations are
markup-rendering variants (step-2 FAILs under the protocol's literal text,
faithful renderings in content). All numerical claims check out. The
disposition is in `AUDIT_DISPOSITION.md`.
