# Quote-check protocol — pre-registered (before the A6 audit is run)

**Status:** registered 2026-11-29, before the audit output exists. The audit's
verdict is **not consumed** until this protocol has been run on the returned
audit text and has passed. No step of this protocol may be waived after the
audit output is seen.

**Pinned manuscript:** `audit/claude-a6/two-lines-final.tex`,
sha256 `2d8ab3da16085ade899fd36836d4fb2c2844398243f48852b8c28e8dc8153ea8`
(re-verify the hash before running the check; a mismatch stops everything).
**Numerical reference:** `audit/claude-a6/COMPUTE_FACTS.md`.
**External-source reference:** `audit/claude-a6/SOURCES_ENR.md`.

## Procedure

1. **Quotation extraction.** Extract every passage the audit presents as a
   quotation of the manuscript (quotation marks, block quotes, or text
   explicitly attributed to the manuscript). Record the total count $Q$.
2. **Substring check.** For each quotation: normalize whitespace (collapse
   runs of whitespace/newlines to single spaces, trim) in both the quotation
   and the pinned `.tex` source, then test exact substring membership.
   LaTeX-level differences count as failures unless they are purely the
   whitespace normalization above (e.g. a quotation that silently drops a
   `$`, changes a symbol, or alters a word is a FAIL, not a match).
3. **Pinpoint check.** For each quotation's stated pinpoint (section,
   equation, or lemma label), verify that the quoted text actually occurs at
   that location in the manuscript.
4. **Numerical check.** Every numerical claim in the audit (counts,
   multiplicities, thresholds, constants stated as computed values) is
   checked against `COMPUTE_FACTS.md` where applicable, or flagged as
   independently derived with its derivation shown. A numerical claim that
   contradicts `COMPUTE_FACTS.md` without a shown derivation is a failure.
5. **External-claim check.** Every claim the audit marks VERIFIED is checked
   against its stated pinpoint (for ENR: the quotations in
   `SOURCES_ENR.md`). A VERIFIED claim whose pinpoint does not support it is
   a failure. UNVERIFIED claims are acceptable only if the audit's verdict
   does not rest on them; if it does, that is recorded as a protocol finding
   (the verdict is then treated as conditional, not clean).
6. **Record.** Write the results into `audit/claude-a6/AUDIT_DISPOSITION.md`:
   date, checker, $Q$, per-item failures with the offending text, and the
   protocol outcome (PASS / FAIL).

## Failure rule

**Any fabricated quotation** (a quotation failing step 2), **any false
pinpoint** (step 3), or **any unsupported factual claim presented as
established** (steps 4–5) renders the audit **INVALID**. An invalid audit's
verdict — favorable or unfavorable — is not consumed, in whole or in part.

On INVALID: record the failure in `AUDIT_DISPOSITION.md` with the evidence,
and **stop**. There is **no automatic retry** and no silent re-run with a
softened prompt. Escalate for a ruling on how to proceed. One valid,
substantive audit that passes this protocol is sufficient; do not run
additional audits to shop for a preferred verdict.
