# Which train clears the cutoff at Haymarket?

**One second can change the first qualifying departure by four minutes.** A Green-E train at 07:06 connects to an Orange train at 07:10 under a 240-second rule. At 241 seconds the first qualifying train leaves at 07:14. This is a useful boundary case for a router that rounds transfer times to minutes.

[Download the offline comparison, data and proofs](https://github.com/TanmayPatil-1/math-research-records/raw/refs/heads/main/downloads/Departures.zip) · [Read the study](NOTE.md) · [See the changed departures](changes.csv) · [Verify the result](VERIFICATION.md)

[![The offline timetable comparison shows a Green-E arrival at 06:53 and two Orange departures at 06:56 and 07:01.](preview.png)](Departures.html)

## Try the two examples

Unzip the download and open **[Departures.html](Departures.html)**. No installation or connection is required.

1. **06:53 arrival.** The listed wheelchair transfer time is 167 seconds. With elevator 905 closed in the model the minimum time in elevators is 230 seconds. The 06:56 departure qualifies only under the first rule. The second picks 07:01. Select **90 s** to add the suggested buffer to both rules. They now agree on 07:01.
2. **07:06 arrival.** Select **Load 07:06 with 10 s**. The 07:10 train meets the detour cutoff exactly. Select **11 s** to move the cutoff one second past that departure. The listed rule still chooses 07:10.

The [companion graph proof](https://github.com/TanmayPatil-1/math-research-records/tree/0f57ed14959e168b514a54f61f02e65d72036903/records/haymarket-transfer) establishes the elevator minimum under the stated network model. The [timing proof](proof/Transfer.lean) here explains when a buffer can change the set of rejected whole-minute gaps.

## What changed across the schedule

In the window up to the first archived alert bulletin on December 28, 2026, the unbuffered rule gave 549 arrivals at least one option. **109 moved to a later departure** when the model used the detour time. The median shift among those 109 was five minutes. The [sensitivity table](summary.csv) checks a 90-second buffer and includes service after midnight as separate comparisons.

This is a retrospective test for developers. All relevant scheduled times are estimates. It cannot tell us how many riders missed trains, what a deployed app displayed, or whether the elevator was continuously unavailable.

**Data provided by MassDOT.** [Source and terms](NOTICE.md). Tanmay Patil directed this work. OpenAI Codex produced the code, tests, analysis, proofs and writing.
