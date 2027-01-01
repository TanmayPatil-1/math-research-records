# A missing stair count can change the first train shown

At the north entrance to **S Neuenhagen (b Berlin)**, a five-second link in the published timetable is explicitly a staircase. Its step count is blank. [OpenTripPlanner at 12772017](https://github.com/opentripplanner/OpenTripPlanner/commit/127720170ecc3486057053b4146a1c3be82bbdc0) charges the wheelchair cost for an inaccessible link but skips the separate stair multiplier. The route with stairs wins even though a walkway route exists.

[Open the offline viewer](view.html) to move the start time one second at a time and compare 81 hypothetical origins. The [method](METHOD.md), [review note](ISSUE.md), [primary requests](inputs/variables.json) and [recorded results](evidence/cases.csv) accompany the Python replay.

## The timetable consequence

A local GraphQL request asks for the first S5 to Fredersdorf, starting no earlier than **10:01:20 CET on Monday, 28 December 2026**. The origin is the exact published coordinate of entrance `000300817002`. Both versions use the same VBB schedule and street extract, with wheelchair routing enabled.

| First itinerary | Original | Stair mode control |
| --- | ---: | ---: |
| Station access | Stairs, walkway | Three walkways |
| Access duration | 30 s | 161 s |
| Distance | 42 m | 224 m |
| Access leg cost | 302 | 324 |
| Latest start shown | 10:02:24 | 10:20:13 |
| S5 departure | 10:02:54 | 10:22:54 |
| Fredersdorf arrival | 10:06:48 | 10:26:48 |
| Scheduled trip | `314853916` | `314853876` |

The control applies the existing stair reluctance when GTFS supplies `pathway_mode=2`, even without a count. On that version the original path would cost 25,052 including the street connectors. The walkway alternative costs 324. This is a finite preference. Some searches still use stairs.

In reverse, both requests return trip `314854046` at 10:07:54. The modeled exit shifts from 10:12:18 to 10:14:29, a **131-second difference**. Ordinary walking, the entrance marked as a ramp and direct platform controls retain their original results. Requesting the entrance by stop ID gives `LOCATION_NOT_FOUND` on both versions.

## Where the finding holds

* **Time sensitivity.** The [entire 20-minute sweep](evidence/intervals.csv) covers 1,200 one-second starts from 09:50:00 to 10:09:59. The first train changed in 131 cases, from 10:00:14 through 10:02:24 inclusive.
* **Daytime controls.** Starts deliberately set one minute before [48 departures each way](evidence/daytime.csv) produce a 20-minute shift in every outward case. Every reverse case keeps the train and adds 131 seconds on exit.
* **Location sensitivity.** At 10:01:20 on a [nine-by-nine grid](evidence/locations.csv) spaced about two metres apart, only the central point changed the first train. Of 81 points, 47 returned a route and 34 returned `NO_STOPS_IN_RANGE`. Some are off the small street network. Access duration changed at three points and cost at four.
* **Closer to the gate.** A separate [21-by-21 grid](sensitivity/points.csv) spaced about ten centimetres apart returned a route at all 441 points. Twelve points including the exact gate shifted the 10:02:54 train to 10:22:54. Two southwestern points with extra mapped street stairs shifted the 10:22:54 train to 10:42:54. Some unchanged points lie closer to the gate than changed points. There is no inferred radius.
* **Feed evidence.** The parent station, gate, platforms and journeys have affirmative accessibility fields. The gate description itself mentions stairs. A feed flag cannot verify conditions at the entrance. Six stair links here lack counts, which the validator flags as warnings.

The replay includes all 266 active S5 trips for this date, with 126 Neuenhagen calls. The graph retains this station’s pathways and a small local street extract. Other lines and much of the surrounding network are absent. The results are controlled routing outputs. No actual passenger movement, missed train, equipment status or site accessibility was observed.

## Wider station checks

The comparison asks whether a wheelchair route costs **strictly less** than the best route with GTFS stair and escalator links removed. The removal is a diagnostic filter. The tested change preserves finite costs. The table uses the application’s 1.0 m/s wheelchair speed.

| Source | Directed entrance and platform pairs | Reachable | Alternative exists | Stairs strictly cheaper | Stations with that result |
| --- | ---: | ---: | ---: | ---: | ---: |
| Berlin-Brandenburg | 39,572 | 39,572 | 37,716 | 244 | 17 |
| Bucharest | 960 | 934 | 540 | 36 | 9 |

The stair mode control matched the best filtered cost in every strict comparison above. Without a filtered route, 1,856 Berlin-Brandenburg directions and 394 Bucharest directions still use stairs. In the lower-level 1.33 m/s request the Berlin-Brandenburg figure stays at 244. Bucharest changes to 44 directions at 11 stations.

Of the [244 strict Berlin-Brandenburg comparisons](evidence/preferred.csv), 12 have affirmative station, gate and platform fields. Only Neuenhagen among the [four matching platforms](evidence/access.csv) has affirmative vehicle access flags on active calls that day. The Bucharest snapshot provides no affirmative stop or vehicle flags. Its results remain station and schedule checks. Reproducing them requires a separately held archive.

## Check the evidence

From this directory with Python 3.12, run the offline check.

```sh
python3 -IB replay.py
python3 -IB nearby.py
```

The first command checks source pins, the local map, a signed-count fixture, both station profiles, first-train arithmetic and 4,191 recorded responses. It reports which wider source checks were skipped. The second checks 1,764 additional replies from the finer grid. The [full instructions](METHOD.md) cover rebuilding the graph, repeating all HTTP requests, supplying the regional archives and comparing a separate two-file implementation.

[Issue #7914](https://github.com/opentripplanner/OpenTripPlanner/issues/7914) concerned negative counts. Reverting just that predicate gives the same 1,389 ordinary-feed responses here. An omitted count is a separate case. This packet contains an experimental control and an unsubmitted engineering note.

**Powered by VBB: [www.vbb.de](https://www.vbb.de/)** · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Street data © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright) · [ODbL 1.0](https://opendatacommons.org/licenses/odbl/1-0/). See [sources and terms](NOTICE.md). This study is unsuitable for travel advice.
