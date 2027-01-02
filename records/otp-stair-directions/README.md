# A 161-metre “pathway” hides three stairways

OpenTripPlanner returned a single walking instruction at S Neuenhagen near Berlin. The station schedule says the path includes **three stair segments measuring 11 m, 11 m and 7 m**. The proposed change marks each staircase in the directions. In this test the walk still takes 117 seconds and catches the same 10:22:54 train.

![Two horizontal strips compare the original 161 m pathway instruction with a walk of 30 m, stairs of 11 m, a walk of 51 m, stairs of 11 m, a walk of 16 m, stairs of 7 m and a final 35 m walk.](StationWalk.svg)

[Download StairDirections](https://github.com/TanmayPatil-1/math-research-records/raw/refs/heads/main/downloads/StairDirections.zip), extract the folder and open **Viewer.html**. Everything needed for the viewer is inside. Pick **Wheelchair search** to see a street stair and a separate station stair, or **Walkways only** for an unchanged route.

## What changed

The [earlier cost patch](patches/mode.patch) teaches the router to recognize a GTFS stair even when its optional step count is blank. Both builds in this comparison include that patch. A cost penalty can still leave a staircase on a route.

We also replayed the 161 m example on the unmodified upstream revision. Both returned itineraries matched the build with the cost patch alone.

The new [directions patch](patches/stair-feature.patch) adds `StairsUse` to the API instructions for those stairways. It keeps short walkways separate, preserves sign text and reports the direction as unknown when the signed step count is missing. A client must display or announce that feature for a passenger to notice it. This viewer illustrates the API response.

| Test | Result |
| --- | --- |
| [S5 trip planner](comparison/README.md) | Of 2,109 test requests, 186 gained stair information, including two wheelchair requests. The returned paths, costs, times, trains and errors stayed the same. |
| [Three transit feeds](isolated/ISOLATED.md) | All 5,552 isolated stair directions gained a feature in each profile. The 129,834 comparison links retained their outputs. All 460 stair signs were preserved. |
| [Regression controls](evidence/step-counts.csv) | The earlier code failed five new tests and passed the ordinary walkway control. All six passed after the change. |
| [Application with both stair patches](evidence/reactor.csv) | 10,349 tests passed and 20 were skipped. |
| [Application with all six changes](evidence/combined.csv) | 10,362 tests passed and 20 were skipped. Neither application run reported a failure or error. |

The passenger test used **one station area**, a cropped S5 schedule and synthetic requests. Counting both itineraries gave 396 stair features across 372 walking legs. Those are repeated uses of six directed links. The three-feed check tests links individually and cannot estimate how many real journeys are affected.

## Check the work

For a one-request review, compare the [request](comparison/example/request.json), [earlier steps](comparison/example/before.json) and [revised steps](comparison/example/after.json). In the first itinerary’s walking leg, look for the three `StairsUse` entries.

From the extracted `StairDirections` folder, use Python 3.12 with the standard library.

```sh
python3 -IB verify.py --negative --case enter-000300817015-walk
```

The [reproduction guide](NOTE.md) covers the recorded replies, 11,012 deliberately corrupted inputs, source reconstruction, Java builds and the optional three-feed comparison. [Changed requests](comparison/evidence/changes.csv) and the [measurement summary](comparison/evidence/summary.json) are available separately.

For the pinned OpenTripPlanner checkout, [both.patch](patches/both.patch) applies the routing prerequisite and the directions change together. Rebuild the graph after the routing change. See [patch choices](NOTE.md#choose-the-patch) for the combined TransitDesk build.

## Limits and credit

This is a proposal for review. No change was submitted to or deployed by OpenTripPlanner. A missing stair feature cannot establish a step-free route. The measurements describe the supplied data and routing model. Do not use these examples for travel planning.

Tanmay Patil directed the work. OpenAI Codex produced the software, experiments, analysis and writing. Independent human review is pending. [Sources and reuse](NOTICE.md)

**Powered by VBB: [www.vbb.de](https://www.vbb.de/)** · © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright) · Data provided by the Massachusetts Department of Transportation (MassDOT). Contains information licensed under the Open Government Licence – City of Edmonton.
