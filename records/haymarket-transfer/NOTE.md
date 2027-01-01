# Haymarket transfers under elevator closures

**Verification status — LEAN-VERIFIED (specified statements) and EXACT COMPUTATION (finite cases).**

**Data provided by MassDOT.** This study uses the [21 December 2026 schedule](https://cdn.mbtace.com/archive/20261221.zip). The [source extract](source/haymarket.json) gives the input rows with the header counted as record 1. See [terms and credits](NOTICE.md).

## A three-minute connection

On Monday, 28 December, Green-E trip `80072030` was scheduled to arrive at Haymarket platform `70203` at 06:53. Orange trip `79951565` was scheduled to leave platform `70024` at 06:56. These are records 139269 and 84751 of `stop_times.txt`. The service calendars cover that Monday, neither service has an exception that day, both trips have `wheelchair_accessible=1`, and the calls permit the relevant drop-off and pickup. Both times have `timepoint=0`, meaning they are estimates.

The 180-second gap exceeds the listed 167-second wheelchair minimum by 13 seconds. With only 905 closed, the cheapest remaining path in the model takes **230 seconds in elevators alone**. The 50-second shortfall is measured against the gap. The 63-second shortfall below is measured against the listed transfer time. A planner that also adds the separate 90-second suggested buffer would already reject this example.

| Transfer record | From | To | Listed wheelchair minimum | With only 905 closed | Excess over listing |
|---:|---|---|---:|---:|---:|
| 1100 | 70024 Orange | 70203 Green | 212 s | 230 s | 18 s |
| 1101 | 70024 Orange | 70204 Green | 212 s | 230 s | 18 s |
| 1611 | 70203 Green | 70024 Orange | 167 s | 230 s | 63 s |
| 1614 | 70204 Green | 70024 Orange | 167 s | 230 s | 63 s |

These are station transfer records of type 2 with `wheelchair_transfer=1` and no trip IDs. The example compares `min_wheelchair_time` with the scheduled gap. It does not presume that every planner uses that field alone.

## Cost rules

1. Retain pathway modes 1, 5, 6 and 7. Take the whole component containing `70024`, ignoring direction **only** to find its boundary. The resulting 46 vertices carry 134 walkway, 16 elevator and 4 gate links. Preserve all 154 directions for routing. Every source link is one-way.
2. An elevator closure removes every link marked with its facility ID. Two links sharing a facility ID need not connect. Walks may repeat vertices, use intermediate platforms and traverse any retained gate in its stated direction.
3. Count only the published elevator ride times. The two traversal-time fields agree for these rides. Charge zero for walking, gates and waiting. No outdoor links or additional allowances are supplied. This gives a lower bound whenever each link costs at least its modeled charge. It cannot establish that a passenger can make a transfer.

## Exact rule for all four directions

| Condition | Cheapest elevator time | Closure sets per transfer |
|---|---:|---:|
| 905 and 906 open | 110 s | 16 |
| 905 closed and 903, 904, 906, 907 open | 230 s | 2 |
| Any other combination | No path in this graph | 46 |

Elevator 908 can be in either state without changing these answers. The 64 combinations are exhaustive, with no probabilities assigned.

From Orange toward either Green platform the short path uses 905 → 906. The detour uses 904 → 903 → 907 → 906. In the other direction the rides occur in reverse order. Every surviving detour when 905 is out passes through `70025`, the Orange platform for trains toward Oak Grove, **inside Haymarket**. A router that only keeps the two endpoints as usable platforms would lose this route.

## What Lean proves

[Atlas.lean](proof/Atlas.lean) defines directed links and closures. In [Snapshot.lean](proof/Snapshot.lean) indices 0, 1, 2, 3 denote `70024`, `70025`, `70203`, `70204`. [Haymarket.lean](proof/Haymarket.lean) checks witness walks and a lower bound. The labels on successive vertices give inequalities that telescope along any walk, including walks with loops. Removing more links preserves the lower bound.

[Outages.lean](proof/Outages.lean) proves `classify` for every closure function. For a finite minimum it proves existence and optimality. For no path it checks a separating partition of the vertices. The same technique proves `platformEssential` by excluding vertex 1 with 905 closed. The theorem `exampleGap` checks the three-minute comparison. The theorem `fourShortfalls` carries the four lower bounds through arbitrary nonnegative integer surcharges per link, conditional on a walk existing.

Lean proves statements about the encoded graph and constants. The [reproduction checks](VERIFICATION.md) connect those inputs to the schedule using Python. Neither step validates the physical layout, actual travel times, live equipment availability or a particular trip planner.

Tanmay Patil directed this work. OpenAI Codex produced the code, tests, analysis, proofs and writing.
