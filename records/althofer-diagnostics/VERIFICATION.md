# Verification — althofer-prizes-1-2-diagnostics

**Labels backed:** EXACT COMPUTATION (the bounded Prize 1 cycle
census, in the bounded form stated below) + INDEPENDENT
CROSS-VALIDATION (the three X = 5 cycles and the fixed-point
spot-checks, re-derived by a second implementation) +
HEURISTIC-NEGATIVE SCREEN (the Prize 2 orbit diagnostic). This
record is **not** labelled PROOF or LEAN-VERIFIED (nothing here is a
proof of either prize statement, and no Lean artifact exists), and
**not** INDEPENDENTLY REPRODUCED (the second implementation verified
the claimed cycle objects; it did not re-run the survey census or
the 50,000-step orbit).

## HEURISTIC-NEGATIVE SCREEN — Prize 2 (X = 9, n₀ = 1)

This label, and only this label, covers the Prize 2 component,
because the component is a finite diagnostic that proves nothing:

- Artifact: `prize2_result.json` — `{"X": 9, "n0": 1, "outcome":
  "cap_steps", "steps": 50000, "max_bits": 58994, "max_at_step":
  49999, "cycle": null, "elapsed_s": 1.7}`.
- Artifact: `prize2_log.txt` — checkpoints every 5,000 steps; final
  checkpoint step = 50,000, bits = 58,992, max_bits = 58,994 —
  consistent with `prize2_result.json` (the maximum was attained at
  step 49,999, one step before the end).
- The run stored every iterate and checked each new iterate against
  all previous ones (`orbit_engine.py`, prize2 mode), so "no cycle
  and no return to 1 within 50,000 steps" is an exact statement
  *about the finite run* — but the inference a reader might want
  (divergence) does not follow, which is exactly why the label is a
  heuristic screen rather than EXACT COMPUTATION for any prize-level
  claim. The derived figures check out arithmetically: mean growth
  58,994 / 50,000 ≈ 1.180 bits/step; 58,994 bits × log₁₀(2) ≈ 17,760
  decimal digits; heuristic drift log₂(9/4) ≈ 1.170 bits/step.
- "Negative" in the label refers to the absence of the
  certificate-shaped outcome (an exact recurring state on the orbit
  of 1, which would have disproved Prize 2's statement). No such
  state occurred.

## EXACT COMPUTATION — the bounded Prize 1 cycle census

- Artifact: `survey_summary.json` / `survey_log.txt` — per-X outcome
  tallies for odd X = 5..99 over 250 odd starts each (n₀ ≤ 499),
  caps 3,000 steps / 300 digits per orbit (`orbit_engine.py`, survey
  mode). Tallies sum to 250 per X (e.g. X = 5: 19 `one` + 21 `cycle`
  + 151 `cap_steps` + 59 `cap_size` = 250). Outcome totals over all
  12,000 trajectories: `one` = 65, `cycle` = 21 (all at X = 5),
  `cap_steps` = 151 (all at X = 5), `cap_size` = 11,763. The
  cap-hit trajectories (151 + 11,763 = 11,914) are undecided, not
  cycle-free.
- Artifact: `survey_cycles.json` — the cycles found: exactly two
  entries, both at X = 5: [13, 33, 83] and [17, 43, 27]. No cycle
  entry exists for any X ≠ 5, matching the tallies (`cycle` = 0 for
  every X ≠ 5) — where `cycle` is the classifier's outcome class,
  which by construction excludes every trajectory that reaches 1
  (its arrival-at-1 test precedes its repeated-iterate test —
  `orbit_engine.py`, `orbit()`), including the fixed point {1} at
  X = 7, 15, 31, 63 and entries into {1, 3} at X = 5; see the
  disclosure in NOTE.md §2.2.
- Exactness scope, stated precisely: all arithmetic is exact integer
  arithmetic, and cycle detection within each orbit is exact
  (seen-set over all iterates). The census claim is therefore exact
  **in bounded form**: "no cycle was reached from any surveyed start
  within the stated caps, for X ∉ {5, 7, 15, 31, 63}" — at the
  Mersenne values 7, 15, 31, 63 the fixed point {1} *is* a cycle
  reached from n₀ = 1 (and entered by every trajectory that reaches
  1), bucketed `one` by the classifier. It is not a claim that no
  cycles exist for other X in any absolute sense — a cycle reachable
  only past the caps would be missed by construction.
- The trivial cycle {1, 3} at X = 5 is **not** stored in
  `survey_cycles.json` (which holds the two nontrivial cycles); it
  is recorded in `verify_log.txt` and in the working record's
  `REPORT.md`. NOTE.md §2.2 lists all three, with this provenance.

## INDEPENDENT CROSS-VALIDATION — the cycle objects and fixed-point checks

- Artifact: `verify_cycles.py` — implementation #2, an independent
  code path (repeated halving in a while loop) versus
  `orbit_engine.py`'s lowbit division. It recomputes every claimed
  cycle transition from scratch and asserts closure.
- Artifact: `verify_log.txt` — all three X = 5 cycles verified step
  by step with the v₂ values printed in NOTE.md §2.2 (each line
  "[OK]", each cycle "CLOSED and verified"); fixed-point spot-checks
  T_X(1) = 1 exactly at X = 7, 15, 31, 63 (v₂ = 3, 4, 5, 6) and
  T_X(1) ≠ 1 at X = 5, 9, 11, 13.
- Scope limit: this cross-validation covers the *positive* objects
  (the three cycles, the spot-checks). The census's *negative* part
  (no cycles reached for X ∉ {5, 7, 15, 31, 63}, per the §2.2
  fixed-point disclosure) and the Prize 2 orbit were run by
  implementation #1 only; no second-implementation re-run of either
  exists in the artifacts, and none is claimed.

## The fixed-point observation — label treatment

"1 is a fixed point of T_X iff X = 2^j − 1" is an elementary
mathematical fact with a complete one-line proof, reproduced in
NOTE.md §2.3 from the working record. It is deliberately **not**
given the PROOF label in this record's status line: the label set is
reserved here for the record's computational components, the fact is
textbook-class with no novelty, and attaching a headline PROOF label
to it would misrepresent the record's weight. The computational
spot-checks backing its instances are covered by INDEPENDENT
CROSS-VALIDATION above.

## Consistency checks performed across artifacts

- `REPORT.md` vs `prize2_result.json` / `prize2_log.txt`: steps
  (50,000), max bits (58,994), max-at step (49,999), no cycle — all
  agree.
- `REPORT.md` vs `survey_summary.json`: X = 5 tallies (19 reached 1,
  21 reached a cycle), X = 7 and X = 9 (7 reached 1 each) — agree.
- `REPORT.md` vs `survey_cycles.json` + `verify_log.txt`: the three
  X = 5 cycles and all v₂ values — agree (with the storage split
  noted above: two cycles in the JSON, the third in the verify log).
- `TERMS.md` vs `REPORT.md`: prize statements and amounts (€25 /
  €50) — agree, both transcribed from the same primary source
  (althofer.de/collatz-prizes.html, last updated November 26, 2026).
- No discrepancies were found in this record's artifacts. One
  presentational point in `REPORT.md` — listing all three cycles as
  survey output while `survey_cycles.json` stores two — is resolved
  in NOTE.md by stating where each object is recorded.

## Files in the working record relied on

- `REPORT.md` — primary narrative source (prize terms summary, both
  diagnostics, decisiveness analysis, bottom line).
- `TERMS.md` — verbatim prize terms and interpretation notes.
- `orbit_engine.py`, `verify_cycles.py` — the two implementations
  (read for method and independence).
- `prize2_result.json`, `prize2_log.txt` — Prize 2 run artifacts.
- `survey_summary.json`, `survey_log.txt`, `survey_cycles.json` —
  survey artifacts.
- `verify_log.txt` — independent verifier output.

Scope note: the separate `althofer/` folder in the program archive
(a different prize's solver/infrastructure material) was **not** used
as a source for any claim in this record; NOTE.md contains at most
the scope statement in §1. No material from any other Althöfer prize
appears in this record.

## Provenance

Bucephalus agent(s), directed by Tanmay Patil. Working record:
`althofer-prizes/REPORT.md`, 2026-11-27.
