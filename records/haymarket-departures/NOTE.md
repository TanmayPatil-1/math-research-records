# Haymarket departure selection under a modeled elevator detour

**Verification status — LEAN-VERIFIED (specified statements) and EXACT COMPUTATION (finite cases).**

**Data provided by MassDOT.** [Sources and terms](NOTICE.md) · [Test the comparison](README.md) · [Reproduction instructions](VERIFICATION.md)

## What the two bulletins establish

Two saved public alert files have header times **23:59:31 on December 28** and **00:07:01 on December 29, 2026**, Boston time. The files differ. Alert **1052129** is identical in both. It reports a maintenance closure of elevator 905, a start on December 21 at 08:21:02 and no stated end. Its wheelchair selectors name Green-D, Green-E and Orange. The English text describes the sequence 904 → 903 → 907 → 906 through the platform toward Oak Grove for a transfer **to Green**.

This study looks at the reverse direction, from Green to Orange. The reverse path and its 230-second minimum come from the [directed pathway graph](https://github.com/TanmayPatil-1/math-research-records/blob/0f57ed14959e168b514a54f61f02e65d72036903/records/haymarket-transfer/NOTE.md). The alert does not give those reverse instructions. Applying the reported closure earlier in the day is a scenario. Neither bulletin establishes uninterrupted availability or closure, traveler behavior or a routing application's decisions.

## A reproducible choice

Use the December 28 service date and trips marked wheelchair-accessible. Take Green-D and Green-E arrivals at 70203 or 70204 and Orange departures at 70024, the platform toward Forest Hills. Require normal drop-off and pickup. Other Green branches fall outside the notice's route selectors. All selected calls have `timepoint=0`. Every Orange departure in the window has a unique clock time.

For each arrival, consider departures up to 30 minutes later, including the endpoint. Restrict both calls to the time of the first saved bulletin or earlier for the main analysis. The 30-minute horizon and the bulletin cutoff are analysis choices. The window contains **552** eligible incoming trips and **219** Orange departures. The second window below covers the whole service date, including GTFS clocks after 24:00.

[Transfer records](evidence/transfers.csv) 1611 and 1614 both give a 134-second general minimum, a 167-second wheelchair minimum and a suggested buffer of 90 seconds. The general minimum already includes the buffer for the 44-second walking time. The comparisons use the experimental wheelchair field and add the same chosen buffer to both wheelchair rules, leaving the general minimum unchanged. Neither comparison assumes a universal policy for planners.

For a buffer of `b` whole seconds, select the first train whose gap is **at least** 167 + b under the listed rule, or at least 230 + b under the detour rule. Both automatically meet the general minimum. The detour charges zero seconds for walking, gates and waiting. Meeting that lower bound cannot guarantee a transfer.

| Window | Buffer | Arrivals with a listed option | Same train | Later train | No replacement in window |
|---|---:|---:|---:|---:|---:|
| Through first bulletin | 0 s | 549 | 440 | 109 | 0 |
| Through first bulletin | 90 s | 548 | 435 | 113 | 0 |
| Whole service date | 0 s | 570 | 458 | 112 | 0 |
| Whole service date | 90 s | 570 | 454 | 115 | 1 |

The rows test different rules or time windows and must be read separately. An arrival with no listed option is outside its row's denominator. In the top row, 26 departures shift by four minutes, 45 by five and 38 by six. The 109 shifted arrivals originally selected **90 distinct departures**. The one case without a replacement in the last row is Green-D trip 80072600 at 24:38. Its 24:43 departure passes the 257-second cutoff but fails the 320-second cutoff. No later train qualifies in that window.

## Why a single second matters

Every relevant clock lies on a whole minute. With a buffer of `b` seconds a gap is newly rejected just when

```text
167 + b ≤ gap < 230 + b.
```

Writing `b = 60q + r` with `0 ≤ r < 60`, the possible whole-minute gaps are `q + 3` minutes when `r ≤ 13` and `q + 4` minutes when `r ≥ 11`. Both occur as mathematical possibilities exactly at remainders 11, 12 and 13. The narrow overlap explains the spikes in the [complete buffer sweep](bands.csv). It arises from the timetable's minute resolution, with no implication that real-world arrival times have second-level precision.

| Added seconds | Rejected gaps | Later departure | No replacement |
|---|---|---:|---:|
| 0–10 | 3 min | 109 | 0 |
| 11–13 | 3 or 4 min | 216 | 1 |
| 14–70 | 4 min | 107 | 1 |
| 71–73 | 4 or 5 min | 220 | 1 |
| 74–120 | 5 min | 113 | 0 |

Green-E trip 80072049 arrives at 07:06. Orange trip 79951568 leaves at 07:10, a 240-second gap. Adding 10 seconds to 230 keeps that departure. Adding 11 pushes it out and selects trip 79951569 at 07:14. The listed rule accepts the 07:10 departure in both cases. This tests both the inclusive comparison and the danger of discarding seconds before selecting a train.

## Verification boundary

[Transfer.lean](proof/Transfer.lean) proves four statements. For any set of candidate gaps with an earliest listed choice, `changesIff` says the choice changes exactly when a gap lies in the rejection interval, including when no replacement remains. Theorems `allMinutes` and `twoLengths` prove the whole-minute formula and overlap for **all** nonnegative integer buffers. Theorem `onePerArrival` excludes two rejected departures when separated by at least 63 seconds. The smallest observed separation between the 219 scheduled departures is 240 seconds.

The formal result concerns arithmetic and selection under the stated rules. CSV extraction, alert interpretation, schedule counts and browser behavior are separate executable checks. The study gives test cases for software. It does not report observed delays or defects in an agency feed.

Tanmay Patil directed this work. OpenAI Codex produced the code, tests, analysis, proofs and writing.
