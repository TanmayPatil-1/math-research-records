# Erdős #396, step R1.H2.R1.H2 (k = 17 witness) — background search report

Background-search lane under GPT's LIMITED authorization (≤ 2 CPU-hours, bounded,
checkpointed, verifiable output). Local research only — no PRs, no desk/lease contact,
nothing modified outside `work-396/` and this report.
Run window: 2026-11-28 19:54–21:06 UTC (validation + two search segments).

## Result: no witness found — 48,800,000 candidates tested this run, 0 witnesses

The step remains open: no n with `descFactorial n 18 ∣ centralBinom n` was found.
This is a clean negative over the explicitly stated spaces below, extending the probe's
coverage roughly 26-fold. Combined with the earlier probe, **50,600,000 distinct
candidates** have now been excluded at the two scales searched.

## Sanity / validation (re-run before searching, per protocol)

`search.cpp` was rebuilt fresh (`g++ -O2`, binary `search_bg`) and re-validated:

- `validate`: n=2480 (k=2) PASS, n=8178 (k=3) PASS, n=45153 (k=4) PASS,
  Dehorty n=20021368432952099 at k=16 PASS, same n at k=17 FAIL obstructed by exactly
  one prime — p=39679, v_p(falling factorial)=1, carries=0. **All five outcomes match
  probe-396.md exactly.**
- `xtest` (fast checker vs exact checker, 300 random candidates near 10¹³):
  agreement 300/300, matching the probe.

No discrepancy was found, so the search proceeded on the validated checker.
A standalone exact verifier (`work-396/verify1.cpp`, clean-invocation `check()` on a
single n) was built in advance for the witness protocol; it was not needed.

## Search spaces and outcomes

Checker: exact Kummer-carry condition per prime, fast path with the probe's principled
pruning (residual prime r with r² > 2n, r > 34 ⇒ carries_r(n) = 0 ⇒ instant kill;
incremental valuation-vs-carry aborts). Both segments ran two single-threaded processes
in parallel on the VM, wrapped in hard `timeout`s.

| Segment | Window | Range (contiguous) | Tested | Witnesses |
|---|---|---|---|---|
| 1 (A2) | Dehorty scale | [20021368433752099, 20021368442952098] | 9,200,000 | 0 |
| 1 (B2) | 10¹⁵ scale | [1000000001000000, 1000000017399999] | 16,400,000 | 0 |
| 2 (A3) | Dehorty scale | [20021368442952099, 20021368452552098] | 9,600,000 | 0 |
| 2 (B3) | 10¹⁵ scale | [1000000017400000, 1000000031000000) — window exhausted (`DONE`) | 13,600,000 | 0 |
| **This run** | | | **48,800,000** | **0** |

Notes on exactness: segment 1 was ended at ~35 min by an environment-level SIGTERM
sweep that hit all background sessions simultaneously (not by the run's own timeout);
its final positions are the last stderr progress lines, which are exact multiples of
200,000 tested. Segment 2 therefore restarted each window at last-progress n+1,
re-testing a disclosed tail of <200,000 candidates per window — the counts above are
the recorded, verifiable figures and the coverage intervals are contiguous with no gaps.

## Combined coverage (probe + this run)

| Window | Contiguous range with no k=17 witness | Distinct candidates |
|---|---|---|
| Dehorty scale | n ∈ [20021368432952099, 20021368452552099) | 19,600,000 |
| 10¹⁵ scale | n ∈ [1000000000000000, 1000000031000000) | 31,000,000 |
| **Combined** | | **50,600,000** |

(Counting the probe's overlapping 150k slow-checker pass, total tests performed across
probe + this run ≥ 50,750,000.)

## Budget compliance

- CPU: ~1.56 CPU-hours total (validation ~0.002; segment 1 ~0.81; segment 2 ~0.75) —
  under the 2 CPU-hour cap.
- Wall: ~71 minutes of search-segment time — under the ~90-minute cap.
- Rates observed: ~4,300–4,600 candidates/s (Dehorty-scale window), ~7,700–8,100/s
  (10¹⁵ window), the two processes sharing the VM's ~1.5 CPUs.
- Checkpointing: progress appended to `work-396/background-run.md` at ~9-minute
  intervals throughout, plus per-200k progress lines in `run{A,B}{,3}.err`; the run is
  resumable from n=20021368452552099 (window A) and n=1000000031000000 (window B).

## Assessment

The negative is consistent with the probe's interpretation: a(16) ≈ 2.0×10¹⁶ was found
by Dehorty's exhaustive governor sieve, and a(17) is plausibly much larger than any
window reachable by brute-force scanning at ~10⁴ candidates/s. These two contiguous
exclusions (19.6M past Dehorty's witness; 31M at 10¹⁵) are the durable artifact. A
competitive further search would need Dehorty-style sieve machinery (structural
candidate generation), not wider brute-force windows.
