# Stop discovery and wheelchair street stairs

## What changed upstream

The [wheelchair preferences change, #8146](https://github.com/opentripplanner/OpenTripPlanner/commit/f007d69c9c0b63e61a2a84546626fa80eb2cce9f), merged on 3 December 2026, supplies separate street defaults. [#8258](https://github.com/opentripplanner/OpenTripPlanner/commit/2fcc0b8eac9d015b9aefabd1be4af8e1e10373f8), merged on 18 December, introduces a fixed stair time multiplier of 1,000. Its [stated purpose](https://github.com/opentripplanner/OpenTripPlanner/pull/8258) is to discourage wheelchair routing over stairs beside an unavailable elevator. The [implementation](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/model/edge/StreetEdge.java#L55-L67) is temporary and applies to wheelchair street stairs even without an elevator outage. This fixture has no elevator or outage feed.

A configuration detail matters for review. [WheelchairConfig](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/standalone/config/routerequest/WheelchairConfig.java#L122-L130) describes `stairsTimeFactor` in terms of travel time. [The request mapper](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/streetadapter/StreetSearchRequestMapper.java#L119-L125) passes it to the walk request. On a [street stair](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/model/edge/StreetEdge.java#L230-L249) this divides the speed by the configured factor. [Wheelchair traversal](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/model/edge/StreetEdge.java#L1074-L1101) then multiplies time by 1,000 divided by that same factor. Algebraically the setting cancels from time. Cost still uses the adjusted speed.

The [2.10.0 calculation](https://github.com/opentripplanner/OpenTripPlanner/blob/521cd5d8acaae628878f43bf5946f4942c118548/street/src/main/java/org/opentripplanner/street/model/edge/StreetEdge.java#L1032-L1044) predates this multiplier. The stock comparison spans many other code changes, including wheelchair speed. The controlled tests below vary one input at a time on revision `12772017`. They do not bisect every difference between releases.

## How a stop falls outside the search

1. [AccessEgressPreferences](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/routing/api/request/preference/AccessEgressPreferences.java#L30-L35) supplies 45 minutes by default. [AccessEgressFetcher](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/routing/algorithm/raptoradapter/router/AccessEgressFetcher.java#L164-L187) reads the mode’s duration limit. [AccessEgressRouter](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/routing/algorithm/raptoradapter/router/street/AccessEgressRouter.java#L40-L74) combines direct stop matches and street results. The same destination stop ID is used throughout.
2. [StreetNearbyStopFinder](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/place/nearbystopfinder/StreetNearbyStopFinder.java#L221-L246) searches by minimum weight with a [time limit](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/astar/src/main/java/org/opentripplanner/astar/strategy/DurationSkipEdgeStrategy.java#L20-L27). An outgoing edge is skipped when the **current** state’s [elapsed seconds rounded up](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/search/state/State.java#L213-L219) exceed the limit. Equality permits traversal.
3. [A* visits the vertex](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/astar/src/main/java/org/opentripplanner/astar/AStar.java#L142-L170) before deciding which outgoing edges to skip. The [visitor](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/place/nearbystopfinder/NearbyStopFinderVisitor.java#L57-L70) can record the platform even if the final link crosses the time limit.
4. An [empty access set](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/routing/algorithm/raptoradapter/router/TransitRouter.java#L385-L403) produces `NO_STOPS_IN_RANGE` before the transit timetable search. The [API](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/apis/gtfs/GraphQLUtils.java#L32-L60) maps the affected field to `FROM`. This explains why extending only the transit search window did not recover those origins.

## What was varied

[The runner](live.py) builds one stock graph and serves ten configurations sequentially on loopback. All requests use the StairMode `field/request.graphql` operation with two extra read-only fields, `routingErrors.inputField` and `legGeometry { length points }`. The first includes the side of the failure and the second supplies an encoded polyline. The baseline checker removes those additions and compares **every returned itinerary and error** to the original development responses at all 81 points.

Grid names append signed north and east indices. Each ranges from −4 to +4. The spacing is 0.00002° latitude and 0.00003° longitude. The center is 52.520860, 13.699894. Each run requests the first three results from 10:01:20 CET on 28 December 2026, using a 40-minute departure window unless explicitly varied. These are overlapping software tests on one service day.

| [Saved response](evidence/replies.json.gz) group | Sole change from the stock wheelchair request | Requests |
| --- | --- | ---: |
| `default` | None | 81 |
| `window` | GraphQL `searchWindow` becomes `PT90M` | 81 |
| `walk` | GraphQL wheelchair preference becomes false | 81 |
| `factor` | `routingDefaults.wheelchairAccessibility.stairsTimeFactor` becomes 1.0 | 81 |
| `ninety` | `routingDefaults.accessEgress.maxDuration` becomes `PT90M` | 81 |
| `wide` | The same access limit becomes `PT6H` | 81 |
| `s2684`, `s2685`, `s2752`, `s2753`, `s4027`, `s4028` | The same access limit in seconds | 6 × 4 |

Only the access limit changes between paired boundary runs. The four locations are the center, one and two steps west, and two steps south and one west. We selected the controls after inspecting exploratory replies. The six-hour setting deliberately exceeds all observed approaches. The [configuration source](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/standalone/config/routerequest/RouteRequestConfig.java#L517-L543) describes a performance limit with no optimality guarantee close to it.

In `points.csv`, the suffixes `_s`, `_cost`, `_trip` and `_links` refer to the first itinerary’s walk seconds, walk generalized cost, train ID and ordered station links. An empty walk duration means no journey for that run. `origin_error` is empty on success and records the default development error otherwise. `_stairs` counts street stair features before station entry. `window90` extends the transit window. `budget90` extends the access search. `factor1` changes the wheelchair stair time setting.

## Independent checks on the recorded walks

[model.py](model.py) checks 380 returned first walks in 510 responses. Each uses one rail leg after the walk. A station path must match both the distance from the entrance instruction onward and the geometry suffix, down to five-place [encoded coordinates](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/geometry/PolylineEncoder.java#L179-L185). Each has exactly one match among the simple directed paths. This infers the GTFS link IDs. The API does not expose them. The stair feature count in the CSV is restricted to instructions **before** the entrance. A step may combine multiple edges, so its full distance can overstate the street stair length.

For each wide result the checker subtracts the station time from the approach duration and holds the resulting street time and entrance fixed. The 64 directed GTFS links have positive explicit times, no slopes, and no stair counts. Their [times and weights](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/model/edge/PathwayEdge.java#L99-L128) are positive, so removing cycles only improves both. For this stock wheelchair model, each walkway costs twice its seconds. Each station stair costs 50 times its seconds. A missing count leaves only the inaccessibility multiplier of 25 on top of reluctance 2.

For each candidate path, add the fixed street time to the station seconds **before the last link**. Retain candidates at or below the limit, then minimize station cost. This reconstructs reachability and, when reached, the selected station links, total seconds and access cost difference from the wide run. It matches 81 requests at the default limit, 81 with a 90-minute access limit and 24 boundary requests. The [grid file](evidence/points.csv) records `approach_s` and `earliest_final_link_s` for that entrance. The latter is conditional on the fixed street approach. The calculation does not search for other street approaches, test other entrances or infer physical barriers.

### Two one-second transitions at the same location

For `grid--2-1`, the inferred street approach to entrance `000300817005` takes 2,661 seconds in the model. Both station routes end on platform `de:12064:900320007:1:50`.

| Station links | Station time | Station cost | Before final link | Whole walk |
| --- | ---: | ---: | ---: | ---: |
| `138982 → 139053 → 138988` | 19 + 5 + 25 = 49 s | 38 + 250 + 50 = 338 | 2,685 s | 2,710 s |
| `138979 → 265347 → 138994` | 63 + 29 + 71 = 163 s | 126 + 58 + 142 = 326 | 2,753 s | 2,824 s |

[The paired checks](evidence/cutoffs.csv) return no stop at 2,684 seconds and admit the shorter station route at 2,685. That route still wins at 2,752. At 2,753 the lower-cost alternative wins. The whole access cost falls from 79,357 to 79,345. The first train remains `314853914`. The first route includes the GTFS staircase `139053`. Both street approaches include a separate stair.

### A direct street calculation

The [rounded street controls](evidence/projections.csv) concern only the two points immediately west of the center. Project the origin and gate onto the straight OSM stair way `26333724` using [local longitude scaling](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/linking/VertexLinker.java#L555-L586). The [spherical distances](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/geometry/SphericalDistanceLibrary.java#L164-L184) truncate to [2,011 and 4,023 millimetres](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/model/edge/StreetEdge.java#L770-L793). This reproduces the reported first-step distances, access durations and costs. No OSM way ID is asserted to come directly from GraphQL.

At `grid-+0-2`, the 4.023 m segment takes 4,023 modeled seconds. The GTFS stair adds 5 seconds, so the next link needs a budget of at least 4,028 seconds. Its 25 seconds bring the walk to 4,053 seconds. A [walk safety factor of 1.2](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/osm/tagmapping/OsmTagMapper.java#L69-L73), default speed of 1 m/s, configured factor of 5 and [reluctances](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/model/edge/StreetEdgeReluctanceCalculator.java#L47-L68) give a street cost of 4.023 × 1.2 × 5 × 2 × 25 × 100 = 120,690. Adding the center’s 302 gives 120,992.

Changing only the factor from 5 to 1 leaves all 34 failures and changes eight successful access costs. One reported duration increases by a second. For `grid-+0-1` the two floating-point evaluations give 2,011,000 and 2,011,000.0000000002 milliseconds before [rounding upward](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/model/edge/StreetEdge.java#L851-L869). That one-millisecond difference rounds up again in seconds. The reported walks take 2,041 and 2,042 seconds and cost 60,632 and 12,368. The numerical replay preserves the order of operations.

## Fresh run

Use the separate StairMode extraction and a clean, disposable checkout at [12772017](https://github.com/opentripplanner/OpenTripPlanner/commit/127720170ecc3486057053b4146a1c3be82bbdc0). The command below uses its stock classpath helper. If the original Maven classpath is already available, skip the compilation. Maven may need network access to resolve dependencies. The experiment itself uses only local files and loopback.

```sh
# Set STAIRS to the extracted StairMode folder, OTP to stock sources, JAVA_HOME to JDK 25.
set -eu
WORK=$(mktemp -d)
test "$(git -C "$OTP" rev-parse 'HEAD^{tree}')" = 91be9bb3d38139f6497eddfff994cd0d1ef34fb6
(cd "$OTP" && mvn -B -ntp -Dplugin.frontend.skip=true -Dps -Dcs -pl application -am \
  -Dtest=DefaultTransferSearchTest -Dsurefire.failIfNoSpecifiedTests=false test)
python3 -IB "$STAIRS/tests/classpath.py" "$OTP" "$WORK/cp-before"
python3 -IB replay.py --stairs "$STAIRS" --jdk "$JAVA_HOME" \
  --classpath-file "$WORK/cp-before" --scratch "$WORK"
```

[replay.py](replay.py) first verifies its manifest, eight [pinned fixture inputs](evidence/pins.json) and all derived tables. A fresh run additionally checks 25 selected source files in the Maven checkout. This check cannot authenticate arbitrary binaries. Use a trusted fresh compilation. One graph is built in a temporary folder. OTP uses one active processor and up to 768 MiB of heap. Each server exits before the next starts. The graph, configuration files and logs remain temporary. The procedure stops on an input mismatch, failed process, response error outside the expected cases or different evidence. It makes no further requests once the fixed set of 510 has been collected and compares complete parsed replies including geometry.

The recorded run used Corretto 25.0.5.1, Linux and Python 3.12. Its classpath came from the unmodified development tree. The replay checks the release comparison from the existing archive. It does not rerun the 2.10.0 binary. Use the separate kit’s `release/VERIFICATION.md` for that procedure.

## Sources and credits

The [pinned inputs](evidence/pins.json) come from the StairMode kit’s `field/` and `release/` folders. These results are derivatives of its S5 timetable projection and reduced street map. Its `field/NOTICE.md`, `field/inputs/sources.json` and `field/licenses/` contain the source inventory, original credits and full notices. The S5 is operated by S-Bahn Berlin GmbH. This is a local engineering experiment. Independent human review is pending.

**Powered by VBB: [www.vbb.de](https://www.vbb.de/)** · Verkehrsverbund Berlin-Brandenburg, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Map © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright), [ODbL 1.0](https://opendatacommons.org/licenses/odbl/1-0/).

Tanmay Patil directed the work. OpenAI Codex produced the software, tests, analysis and writing.
