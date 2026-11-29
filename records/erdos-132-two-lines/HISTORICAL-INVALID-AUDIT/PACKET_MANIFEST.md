# A6 blind audit packet — manifest

Assembled 2026-11-29, after GPT's final artifact clearance (PASS) of the
manuscript. This packet is everything the independent auditor receives, and
nothing else.

## Contents

| File | sha256 | Role |
|---|---|---|
| `two-lines-final.tex` | `2d8ab3da16085ade899fd36836d4fb2c2844398243f48852b8c28e8dc8153ea8` | The manuscript under audit (LaTeX source; the quote-check target) |
| `two-lines-final.pdf` | `8ec6e27ba98e5167797becc8af90fa32acc47663506956ddb2d0c14fa34f57b5` | The manuscript under audit (compiled, 4 pp.; attached for the auditor) |
| `SOURCES_ENR.md` | `3bb446a4bd023dd65b7a86e95f4f32e05f4dd00c59ccfb696fc110eb0adf356b` | Verbatim ENR Theorem 1 / eq. (2.3) quotations + pinpoints (evidence only) |
| `COMPUTE_FACTS.md` | `71b5dbe969d26fa940f3ceb5d6062838cb442f3aaa6c72fb0a08cc034a5be7ef` | Raw enumeration counts for the finite instance (numbers only) |
| `AUDIT_PROMPT.md` | `317a532102f088bf2da0e4adef9248a925e892bf72935f6afdb689aef0a71052` | The exact prompt to paste into the fresh audit conversation |
| `QUOTE_CHECK_PROTOCOL.md` | `da4be399573c4899bf8ed493b100e452ae667e99baf3f942900d7b0193e23cd2` | Pre-registered mechanical verification, run on the returned audit before its verdict is consumed |
| `PACKET_MANIFEST.md` | (this file) | Contents, blindness attestation, launch instructions |

The manuscript copies are byte-identical copies of
`publication/two-lines-final.tex` / `publication/two-lines-final.pdf`;
their hashes were verified against the cleared artifacts at assembly time.
The originals were not modified.

## Blindness attestation

This is a **blind** audit: the auditor must form an independent judgment with
no knowledge of any prior assessment of this manuscript. Accordingly, the
following were **deliberately excluded** from the packet:

- All prior fleet audit reports (`audit/AUDIT.md`, `audit/AUDIT2_LEMMAS.md`,
  `audit/AUDIT2_PARALLEL.md`) and their verdicts (SOUND / SOUND WITH
  REPAIRS), repair lists, and severity assessments.
- `audit/ENR_VERIFICATION.md` and the full `audit/ENR_PRIMARY_VERIFICATION.md`.
  The latter contains the fleet's own substitution check and an explicit
  CONFIRMED verdict on the manuscript's ENR invocation, plus references to
  GPT rulings; only its verbatim ENR quotations and bibliographic pinpoints
  were extracted into `SOURCES_ENR.md`. The auditor must perform the
  substitution check independently.
- The full `compute/REPORT.md`, which is written as verdict prose (PASS
  labels, findings, assessments of the paper). Only its raw verifiable
  counts were extracted into `COMPUTE_FACTS.md`.
  `compute/SMALLN_REMARK.md` was likewise excluded (interpretive prose).
- All GPT rulings and reviews (the supervisory ruling, the final review,
  the final artifact clearance) and everything derived from them.
- All novelty/literature conclusions (`novelty/` records) — the audit is of
  the mathematics, not of priority.
- The owner walkthrough (`publication/WALKTHROUGH.md`), the change logs
  (`CHANGELOG.md`, `FINAL_CHANGELOG.md`), the return package
  (`GPT_RETURN_PACKAGE.md`), and the publication prep records — all contain
  framing or verdicts about the manuscript.
- The Lean formalization status (L7/L8) — not part of the manuscript and
  not the auditor's concern.

Nothing in the packet states or hints at any expected outcome, any prior
verdict, or the existence of earlier audits. The audit prompt presents the
auditor as a first-time referee and requires independent reconstruction of
the critical deductions, verbatim quotations with pinpoints, VERIFIED /
UNVERIFIED marking of external claims, severity-ranked findings, explicit
reconstruction failures, and a closing verdict of SOUND / SOUND WITH
REPAIRS / UNSOUND.

## Launch instructions

1. Open a **fresh** Claude conversation (no prior context about this
   manuscript in the conversation). Model/effort setting: **Sonnet 5.5,
   Extra**.
2. Attach `two-lines-final.pdf`, `SOURCES_ENR.md`, and `COMPUTE_FACTS.md`.
3. Paste the body of `AUDIT_PROMPT.md` (everything under its header) as the
   message.
4. Save the auditor's complete reply, unedited, as the audit record.
5. **Before consuming the verdict**, run `QUOTE_CHECK_PROTOCOL.md` on the
   reply and write the outcome to `AUDIT_DISPOSITION.md` in this directory.
   A protocol FAIL invalidates the audit; there is no automatic retry —
   escalate.
