# Verification — shallit-19-pierce-scan

**Labels backed:** EXACT COMPUTATION (the full C scan and the lcm
check) + INDEPENDENT CROSS-VALIDATION (the independent Python
re-simulation of the specified portions listed below). This record
is **not** labelled INDEPENDENTLY REPRODUCED: the Python
implementation did not re-run the full range n = 2..100,000.

Justification, label by label:

- **EXACT COMPUTATION: backed.** `pierce.c` computes each P(n) by
  exact integer modular arithmetic with complete memoization over
  all starting values 1 ≤ b ≤ n — no sampling, no approximation.
  `lcm_check.py` likewise uses exact (big-integer) arithmetic and
  direct chain simulation.
- **INDEPENDENT CROSS-VALIDATION: backed, for exactly these
  portions.** `verify.py` is a genuinely independent second
  implementation (naive per-chain simulation in Python; no
  memoization, no shared code with `pierce.c`). As recorded in
  `shallit19/NOTES.md` §4a, it re-checked, with **0 mismatches**:
  (i) every n in 2..2000 (1,999 values — a full-range check of that
  initial segment), (ii) all 26 record-setting values, and
  (iii) 60 randomly
  sampled values (seed 20261127 in the script). Portions (ii) and
  (iii) extend spot coverage across the full range up to 100,000,
  but they are not a full re-run: **for n > 2000, all values other
  than the record-setting and sampled ones rest on the C
  implementation alone — and for the record-setting values
  themselves, the cross-validation confirms the attained length at
  the stated starting value, not that no larger length occurs at
  that n or that no unlisted n exceeds them; maximality and
  record-completeness above n = 2000 rest on `pierce.c`.**
- **INDEPENDENTLY REPRODUCED: NOT claimed.** That label would
  require the independent implementation to reproduce the full
  table; it did not. (Caution for citers: `verify.py`'s default
  mode, `all`, *would* check every row if invoked that way, but no
  artifact — no log, and not NOTES.md — records such a run; the
  recorded runs are the three partial checks above. Any summary
  stating "independently re-verified in Python with 0 mismatches"
  without the scope in (i)–(iii) overstates the evidence.)
- **PROOF / LEAN-VERIFIED: NOT claimed.** This is a data record; it
  proves no bound and contains no Lean component. (Davies' 2026
  upper-bound paper is Lean-formalized, but that is his work, not
  this record's.)
- **HEURISTIC-NEGATIVE SCREEN: NOT claimed** — the computation is
  exact, not heuristic, and the result is a positive data table,
  not a negative screen.

## Validation evidence

- **CSV integrity (inspected directly for this draft):**
  `pierce_scan.csv` has exactly 99,999 data rows; the n column is
  contiguous over 2..100,000 with no gaps or duplicates; the first
  row is `2,1,1` and the last is `100000,18,69477`.
- **Maximum (inspected directly):** the maximum value 35 is
  attained at exactly two rows: `93596,35,59745` (first —
  P(93596) = 35 at starting value b = 59,745) and `97817,35,59000`;
  no row exceeds 35. 93,596 is therefore the first, not the unique,
  attainer of the maximum (and the last record-setting denominator;
  97,817 merely ties it). An independent naive simulation of the
  93,596 chain confirms
  P(93596, 59745) = 35 (this confirms the attaining chain's length;
  maximality over all b rests on the scan, cross-validated as
  above — n = 93,596 is a record value, so it is among the 26
  values `verify.py` re-checked in full).
- **Spot recomputations (naive Python, for this draft):** full
  Pmax recomputation agreed with the CSV at n = 2 (1, b = 1),
  n = 100 (6, b = 63), n = 1000 (9, b = 649), and n = 23,399
  (34, b = 14,735); the attaining chain at n = 100,000 also
  re-simulates to its CSV value (18 steps from b = 69,477).
- **Records:** `records.csv` contains 26 record rows, agreeing with
  `analyze.py`'s derivation from `pierce_scan.csv` and with the
  record list in `shallit19/NOTES.md` §4a.
- **lcm construction (recomputed for this draft):** direct chain
  simulation confirms P(lcm(1..k) − 1, k) = k for every k = 3..42,
  with the iteration stopping at k = 43 (a ≥ 2⁶³), matching
  `lcm_check.py`'s recorded behaviour and NOTES.md §4b. (NOTES.md
  quotes a ≈ 2.19×10¹⁷ at the top of the range.)

## Files

Source artifacts in the program archive (this draft is local; no
files were copied into the repo staging tree):

- `shallit19/NOTES.md` — working record (problem statement, bounds
  timeline, computation summary, verdict).
- `shallit19/pierce.c` — production C scan (memoized chain lengths).
- `shallit19/pierce_scan.csv` — the table: 99,999 rows
  (n, P(n), argmax_b) for n = 2..100,000.
- `shallit19/records.csv` — the 26 record-setting denominators.
- `shallit19/verify.py` — independent Python verifier (modes:
  full-segment / records / sample, as scoped above).
- `shallit19/lcm_check.py` — lcm construction check, k = 3..42.
- `shallit19/analyze.py` — records and growth-ratio analysis.

## Provenance

Bucephalus agent(s), 2026-11-27, directed by Tanmay Patil. Source
document: `shallit19/NOTES.md`.
