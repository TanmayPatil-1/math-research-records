# Audit disposition — A6 blind Claude audit of "Rare distances on two lines"

**Date:** 2026-11-29. **Checker:** fleet (mechanical quote-check per the
pre-registered `QUOTE_CHECK_PROTOCOL.md`). **Audit checked:**
`AUDIT_REPORT.md`, returned via the owner 2026-11-29 ~16:21 ET (manual run;
verdict as returned: SOUND WITH REPAIRS). **Pinned manuscript:**
`two-lines-final.tex`, sha256
`2d8ab3da16085ade899fd36836d4fb2c2844398243f48852b8c28e8dc8153ea8`
(re-verified MATCH before the check; PDF `8ec6e27b…7b5` MATCH).
**Q = 14** quotations attributed to the manuscript or packet sources.
Full per-item evidence: `QUOTE_CHECK_RESULT.md`.

## Protocol outcome: FAIL — the audit is INVALID

Per the protocol's failure rule: "**Any fabricated quotation** (a quotation
failing step 2), **any false pinpoint** (step 3), or **any unsupported
factual claim presented as established** (steps 4–5) renders the audit
**INVALID**. An invalid audit's verdict — favorable or unfavorable — is not
consumed, in whole or in part."

### Decisive failure (sufficient on its own, under any reading of step 2)

**Finding 1 rests on a fabricated quotation.** The audit states:

> The intersecting construction says "one point at height M above
> ⌊(m−1)/2⌋".

That sentence does not exist in the manuscript. The actual
intersecting-construction sentence, verified directly against the pinned
source, **.tex line 130**, is verbatim:

> "For intersecting lines use $m=n-1$ consecutive integer points on the
> horizontal axis and one point at height $\sqrt M$ above
> $\lfloor(m-1)/2\rfloor$."

The manuscript already says **height $\sqrt M$** — i.e., squared height M,
exactly the semantics Finding 1 demands. The √ is also present in the
rendered PDF the auditor read (pdftotext extraction: "one point at height
√…"). The quotation omits `\sqrt`, which is the protocol step-2 case
"changes a symbol": it reverses the meaning of the quoted sentence.

Finding 1 is therefore also an **unsupported factual claim presented as
established**: the claimed defect does not exist, and the proposed "fix"
("write 'at height √M'") reproduces the manuscript's existing text. The
auditor's supporting computation is predicated on the misquote: it checks
√(52² + 105²) ≈ 117.17 ≠ 53 for a point at height M = 105, whereas the
manuscript's actual configuration (squared height 105) gives
√(52² + 105) = √2809 = **53 exactly** — fleet-verified arithmetic,
consistent with the finite instance (.tex line 135) and `COMPUTE_FACTS.md`.

The audit's overall verdict is expressly "**determined by finding 1**", so
the verdict SOUND WITH REPAIRS rests on the fabricated quotation. Per the
protocol it is **not consumed, in whole or in part**.

### Further step-2 failures (protocol's literal text)

Nine further quotations (Q2, Q3, Q4, Q5, Q8, Q9, Q10, Q11, Q12 in
`QUOTE_CHECK_RESULT.md`) differ from the pinned source only by LaTeX
markup/rendering (`$…$` dropped, `\times`→`×`, `\lfloor`→`⌊`, `\ge`→`≥`,
`\cap`→`∩`, operator spacing, hyphen→minus, `\ref{l:pins}`→"Lemma 3").
They are faithful in content and are recorded as MARKUP-VARIANT with exact
source text in the result file; under the protocol's literal step-2 text
("a quotation that silently drops a `$` … is a FAIL, not a match") they are
also step-2 failures. The INVALID disposition does not depend on this
stricter reading — the Finding-1 fabrication is decisive alone — but the
tension is recorded here for the escalation ruling, since it was not
waivable by the checker after the audit output was seen.

### What passed

Pinpoints (step 3) are otherwise accurate, including the bibliography
numbering. All numerical claims (step 4) match `COMPUTE_FACTS.md`,
including the §6 table (22,366 pairs; shared lengths {53, 19, 13, 11} with
multiplicities 394/382/354/214; max non-shared 210; rare 203; distinct
207) and the §5 construction count 312 = 316 − 4, which is arithmetically
correct and consistent with the manuscript's construction. The ENR
VERIFIED claim (step 5) is supported by its pinpoint in `SOURCES_ENR.md`
and honestly scoped ("against the extract only"). The Petridis and
Elsholtz–Technau–Technau VERIFIED claims concern external sources outside
the packet and are recorded as auditor-attested, not fleet-verified.
None of this cures the failure above: the protocol admits no partial
consumption of an invalid audit.

## Disposition of the audit's findings

Because the audit is INVALID, **no finding is consumed** and **no
manuscript change is made** (Step 3 of the tasking — preparing a submission
copy — is not executed). For the record:

1. **Finding 1 (REPAIR — intersecting-construction height wording):**
   REJECTED as founded on a fabricated quotation / false premise. The
   manuscript already reads "at height $\sqrt M$" (.tex line 130); the
   wording is correct as it stands. No change.
2. **Findings 2–6 (NOTEs: notation collisions and unstated branches;
   m ≥ n−13 justification; Lemma 3 application at b=1; the
   (1−o(1))2^{r−1} − O(1) factor; reference [7]/[6] citation completeness):**
   NOT CONSUMED (invalid audit). No text change. Recorded here only as
   unverified auditor observations, available for whatever process the
   escalation ruling establishes.
3. **Finding 7 (NOTE):** correctly identifies that the disclosure sentence
   — verbatim-accurate (Q14, FOUND): "subject to completion of the
   author's substantive human review" — names a step this AI audit cannot
   satisfy. That is the owner's substantive-review gate, the next gate in
   the chain, not a manuscript defect. Recorded; not consumed as an audit
   finding.

## Protocol-mandated stop

Per the protocol: on INVALID, record the failure and **stop** — "There is
**no automatic retry** and no silent re-run with a softened prompt.
Escalate for a ruling on how to proceed." This disposition, with
`QUOTE_CHECK_RESULT.md`, is that record. Escalated to the parent agent /
GPT for a ruling on how the A6 gate is to be satisfied. The pinned final
artifacts (`two-lines-final.tex` / `.pdf`) are untouched, and no
submission version has been created.
