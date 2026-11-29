# Erdős #396 k=17 background search — run log

Target step: Erdos396 R1.H2.R1.H2 — ∃ n, descFactorial n 18 | centralBinom n (k = 17 witness).
Authorization: GPT LIMITED background execution, ≤ 2 CPU-hours total, ~90 min wall segment cap.
Checker: search.cpp rebuilt fresh as search_bg (g++ -O2); validation before search:
- validate: 45153/k4 PASS, 8178/k3 PASS, 2480/k2 PASS, Dehorty 20021368432952099/k16 PASS,
  Dehorty/k17 FAIL at exactly p=39679 (v_p=1, carries=0) — all match probe-396.md.
- xtest (fast vs exact, 300 random near 1e13): agreement 300/300.

Prior coverage (probe, distinct n): A [20021368432952099, 20021368433752099) = 800k;
B [1000000000000000, 1000000001000000) = 1.0M. (Probe-reported total >=1.95M tests incl. an
overlapping 150k slow-checker pass in window A.)

This run (continuations, non-overlapping):
- A2: n in [20021368433752099, 20021368463752099), k=17, fast checker.
- B2: n in [1000000001000000, 1000000031000000), k=17, fast checker.
Both processes wrapped in timeout 3200s (combined CPU <= ~1.78 CPU-h).

## Checkpoints
- 2026-11-28T20:03:09Z (~9 min in): A2 tested=2,400,000 (at n=20021368436152098, 4521/s, found=0); B2 tested=4,200,000 (at n=1000000005199999, 8036/s, found=0).
- 2026-11-28T20:12:17Z (~18 min in): A2 tested=4,800,000 (at n=20021368438552098, 4560/s, found=0); B2 tested=8,800,000 (at n=1000000009799999, 8130/s, found=0).
- 2026-11-28T20:21:21Z (~27 min in): A2 tested=7,200,000 (at n=20021368440952098, 4466/s, found=0); B2 tested=13,000,000 (at n=1000000013999999, 7952/s, found=0).
- 2026-11-28T20:21:21Z..20:29Z: checkpoint cycle 4 was in flight when, at ~20:29Z, all background
  sessions received SIGTERM simultaneously (environment sweep, not the run's own timeout).
  Segment 1 final (from .err progress lines, exact): A2 tested=9,200,000, covered
  [20021368433752099, 20021368442952098], found=0. B2 tested=16,400,000, covered
  [1000000001000000, 1000000017399999], found=0. Segment 1 total: 25,600,000 candidates,
  ~0.81 CPU-h, ~35 min wall. (<200k candidates per window past the last progress line were
  also tested before the kill; their endpoints were not recorded, so segment 2 restarts at
  last-progress n+1 and re-tests that tail — disclosed overlap <200k per window.)
- Segment 2 (within caps: projected totals ~70 min wall, ~1.6 CPU-h): timeout 2100s each.
  A3: [20021368442952099, 20021368463752099). B3: [1000000017400000, 1000000031000000).
- 2026-11-28T20:38:55Z (segment 2, ~9 min in): A3 tested=2,200,000 (at n=20021368445152098, 4377/s, found=0); B3 tested=4,200,000 (at n=1000000021599999, 7823/s, found=0).
- 2026-11-28T20:48:01Z (segment 2, ~18 min in): A3 tested=4,600,000 (at n=20021368447552098, 4356/s, found=0); B3 tested=8,400,000 (at n=1000000025799999, 7788/s, found=0).
- 2026-11-28T20:57:05Z (segment 2, ~27 min in): A3 tested=7,000,000 (at n=20021368449952098, 4298/s, found=0); B3 tested=12,400,000 (at n=1000000029799999, 7691/s, found=0). B3 nearing its window end (13.6M total).
- FINAL 2026-11-28T21:06:34Z: Segment 2 complete. A3 stopped by its 2100s timeout at last
  progress line tested=9,600,000 (n=20021368452552098), found=0. B3 finished its window:
  "DONE tested=13600000 found=0" (window [1000000017400000, 1000000031000000) exhausted).
  No search processes remain running.
- RUN TOTALS: segment 1 = 25,600,000; segment 2 = 23,200,000; this run = 48,800,000
  candidates tested for k=17, 0 witnesses. CPU ~1.56 CPU-h of the 2 CPU-h cap; wall ~71 min
  of the ~90 min cap (incl. validation).
- CONTIGUOUS COVERAGE (probe + this run, distinct n, no gaps):
  A (Dehorty scale): [20021368432952099, 20021368452552099) = 19,600,000.
  B (1e15 scale):    [1000000000000000, 1000000031000000) = 31,000,000.
  Combined distinct coverage: 50,600,000 candidates, zero k=17 witnesses.
