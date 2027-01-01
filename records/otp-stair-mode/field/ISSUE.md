# GTFS stairs without a count skip wheelchair stair reluctance

*Local draft for review. Nothing has been filed.*

In [dev-2.x at 12772017](https://github.com/opentripplanner/OpenTripPlanner/commit/127720170ecc3486057053b4146a1c3be82bbdc0), two otherwise identical five-second GTFS stair links can have wheelchair costs of **250** and **25,000**. The difference is whether `stair_count` is supplied. The [GTFS field definition](https://github.com/MobilityData/gtfs/blob/68a4380eff479acf29f8feaa48eb002706f1868c/gtfs/spec/en/reference.md#L752-L780) recommends a count for stairs. The required mode already identifies the staircase.

## Reproduce with one station

Connect an entrance to a platform by two directed paths. Use positive `traversal_time` values, no slope and a default wheelchair request.

| Choice | GTFS pathway sequence | Current station cost |
| --- | --- | ---: |
| Short | Mode 2 for 5 s, blank count, then mode 1 for 25 s | 300 |
| Long | Mode 1 for 61 s, 29 s and 71 s | 322 |

The short choice wins. In an isolated test, supplying `19` or `-19` increases the stair link’s cost to 25,000, with the same five seconds of travel time. With either cost, the long choice would win. The [test tables](inputs/controls.zip) isolate count and sign independently. The two complete competing paths come from [Neuenhagen](inputs/s5.zip).

The [graph builder](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/graph_builder/module/AddTransitEntitiesToGraph.java#L174-L225) carries the accessibility flag and signed count into each ordinary pathway edge. [PathwayEdge](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/model/edge/PathwayEdge.java#L99-L133) uses the [nonzero count predicate](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/model/edge/PathwayEdge.java#L200-L202) to decide whether to apply [stair reluctance](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/model/edge/StreetEdgeReluctanceCalculator.java#L47-L74). A missing count becomes zero. The inaccessible multiplier of 25 still applies. The stair multiplier of 100 drops out.

## Why it matters

At 10:01:20 CET on 28 December 2026 the [gate-chair request](inputs/variables.json), run locally with the [standard GraphQL query](request.graphql), returns an S5 leaving at 10:02:54. Treating explicitly marked stairs consistently selects a 161-second walkway approach and the 10:22:54 service. In reverse, the same train reaches the station and the exit takes 131 seconds longer. The current step mapper exposes no `StairsUse` feature for the GTFS stair at the exact gate.

This is a narrow controlled experiment with a cropped street graph, a single line and the precise GTFS entrance coordinate. At roughly two-metre spacing one of 81 points changes the first train. On a separate grid spaced at about ten centimetres, 14 of 441 points change the first train across two different departures. Every field in the comparison comes from a recorded local response or the feed. Physical access and passenger outcomes are unknown.

## Suggested scope

1. Pass an explicit stair-mode flag to both forward and reverse pathway edges. Honor the configured wheelchair stair multiplier for a positive-duration stair even when the count is unknown. Keep the signed count for existing fallback estimates. Infer neither count nor direction from accessibility.
2. Retain finite costs and verify the no-alternative case. Keep ordinary walk costs, existing signed-count behavior and unrelated low-cost connectors unchanged. Check a user factor of one, a walkway, the two signs, explicit time without length and the distance fallback.
3. Review serialized graph compatibility, graph inspection and transfer generation before release. A no-time, no-length stair with coincident endpoints still gets the low-cost fallback of 1. Any minimum duration or step instruction rule needs a separate decision.

[Issue #7914](https://github.com/opentripplanner/OpenTripPlanner/issues/7914) and [PR #8027](https://github.com/opentripplanner/OpenTripPlanner/pull/8027) addressed negative counts. Reverting just the predicate to `> 0` leaves all 1,389 responses on the selected unlabelled S5 input unchanged. The [local control](control.py) demonstrates the mode-based cost change. It is a test implementation. See [reproduction and related work](METHOD.md) for limits.

**Powered by VBB: [www.vbb.de](https://www.vbb.de/)** · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), selected schedule and computed results. Street data © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright) · [ODbL](https://opendatacommons.org/licenses/odbl/1-0/). [Terms and changes](NOTICE.md).
