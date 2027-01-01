# Verify the released behavior

Use the sibling directories `field/` and `release/`. Run from `release/` with Python 3.11 or later and its standard library. Each command also accepts `--field DIRECTORY`. No downloads are performed.

```sh
sha256sum -c SHA256SUMS
python3 -IB replay.py verify
```

The checker pins the six field files it reads. It re-creates the cases from [12 controls](../field/inputs/variables.json) and [S5 stop times](../field/inputs/s5.zip). Their sorted compact JSON map with a final newline has the same SHA-256 as the variables from [the field generator](../field/engine.py). It compares [release](evidence/release.json.gz) with [unmodified development](../field/evidence/original.json.gz). Both archives map a case name to the parsed `data.planConnection` object. No test patch or pathway relabeling is involved.

## Rebuild the release

Set `JDK25` to a local JDK 25 and `OTP_JAR` to the [Maven Central 2.10.0 shaded JAR](https://repo.maven.apache.org/maven2/org/opentripplanner/otp-shaded/2.10.0/otp-shaded-2.10.0.jar). The script requires SHA-256 `5a5d1efd30b19295418ac49ad048c5f5cac341af63dd41d5e2ae5ad9e7b37885`. We used Corretto 25.0.5.1 on Linux. Each command requires a new output directory.

```sh
python3 -IB replay.py run --java "$JDK25/bin/java" --jar "$OTP_JAR" --out quick
python3 -IB replay.py run --java "$JDK25/bin/java" --jar "$OTP_JAR" --out full --full
```

The quick run builds a graph with the original files, then checks four cases, each with and without geometry. The full run checks all 1,389 ordinary requests and four geometry requests per build. It repeats the build after deleting only the `transfers` setting. OTP runs on loopback with a 640 MiB Java heap and one active processor. Result files and logs remain under the specified directory. Use the [field replay](../field/README.md) for a fresh development baseline.

**Configuration caveat.** The [development mapper](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/standalone/config/buildconfig/TransferProfilesConfigMapper.java#L60-L75) labels `transfers` as available since 2.10. The [released mapper](https://github.com/opentripplanner/OpenTripPlanner/blob/521cd5d8acaae628878f43bf5946f4942c118548/application/src/main/java/org/opentripplanner/standalone/config/buildconfig/RegularTransferConfig.java#L19-L91) reads older keys. The binary warned about the unexpected `transfers` block. Both release builds generated zero direct transfers and returned identical results. These journeys involve a single train. The test cannot establish equivalence for interchanges.

## Trace one request

1. Inspect `gate-chair` in the [variables](../field/inputs/variables.json). It uses 52.520860, 13.699894 and destination `1:de:12064:900320006:1:50`. The [query](../field/request.graphql) enables wheelchair routing, requests three results and uses a 40-minute departure window. Both builds returned two itineraries.
2. Read the first release result with the command below. Check the walk, its entrance feature and both instructions. The rail leg starts from `1:de:12064:900320007:1:50`. The wheelchair approach costs 302. The same request with wheelchair routing off costs 62 for those 30 seconds.
3. In the [geometry replies](evidence/geometry.json.gz) the query adds only `legGeometry { length points }` to each leg. Removing it recovers the ordinary reply. OTP [floors the coordinates at five decimals](https://github.com/opentripplanner/OpenTripPlanner/blob/521cd5d8acaae628878f43bf5946f4942c118548/street/src/main/java/org/opentripplanner/street/geometry/PolylineEncoder.java#L179-L185). The decoded walk visits the gate twice at this precision, then `000300817007`, then the platform.
4. Read `pathways.txt` rows 19 and 22, counting the header. The checker enumerates every directed walk through the 64 positive-time links that fits both totals. Only `139053 → 138988` fits. The reverse uses `138990 → 139059`. The pathway IDs are inferred from the fixture. The API omits them.

```sh
python3 -IB - <<'PYTHON'
import gzip
import json

with gzip.open("evidence/release.json.gz") as stream:
    reply = json.load(stream)["gate-chair"]
print(json.dumps(reply["edges"][0]["node"], indent=2))
PYTHON
```

## Why the results look this way

**Station costs.** The [release importer](https://github.com/opentripplanner/OpenTripPlanner/blob/521cd5d8acaae628878f43bf5946f4942c118548/application/src/main/java/org/opentripplanner/gtfs/mapping/PathwayMapper.java#L60-L67) sets the count only when supplied. The [builder](https://github.com/opentripplanner/OpenTripPlanner/blob/521cd5d8acaae628878f43bf5946f4942c118548/application/src/main/java/org/opentripplanner/transit/model/site/PathwayBuilder.java#L19-L25) defaults it to zero. [Stair mode](https://github.com/opentripplanner/OpenTripPlanner/blob/521cd5d8acaae628878f43bf5946f4942c118548/application/src/main/java/org/opentripplanner/transit/model/site/Pathway.java#L91-L93) marks the link inaccessible. The [graph builder](https://github.com/opentripplanner/OpenTripPlanner/blob/521cd5d8acaae628878f43bf5946f4942c118548/application/src/main/java/org/opentripplanner/graph_builder/module/AddTransitEntitiesToGraph.java#L193-L202) passes that flag, time and count to the pathway edge. [Release](https://github.com/opentripplanner/OpenTripPlanner/blob/521cd5d8acaae628878f43bf5946f4942c118548/street/src/main/java/org/opentripplanner/street/model/edge/PathwayEdge.java#L186-L188) tests for a positive count. [Development](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/model/edge/PathwayEdge.java#L200-L202) accepts either sign ([#8027](https://github.com/opentripplanner/OpenTripPlanner/pull/8027)). Both tests fail at zero.

The [wheelchair calculation](https://github.com/opentripplanner/OpenTripPlanner/blob/521cd5d8acaae628878f43bf5946f4942c118548/street/src/main/java/org/opentripplanner/street/model/edge/StreetEdgeReluctanceCalculator.java#L47-L67) retains the [inaccessibility factor of 25](https://github.com/opentripplanner/OpenTripPlanner/blob/521cd5d8acaae628878f43bf5946f4942c118548/application/src/main/java/org/opentripplanner/routing/api/request/preference/WheelchairPreferences.java#L22-L31) and omits the additional stair factor of 100. The two station links cost `5 × 25 × 2 + 25 × 2 = 300`. The 161-second, 224 m walkway alternative `265342 → 265347 → 138994` would cost `(61 + 29 + 71) × 2 = 322`. The returned approach includes two more cost units. The [supplied traversal time](https://github.com/opentripplanner/OpenTripPlanner/blob/521cd5d8acaae628878f43bf5946f4942c118548/street/src/main/java/org/opentripplanner/street/model/edge/PathwayEdge.java#L98-L128) remains five seconds on the stair.

**Instructions.** Both mappers identify street stairs separately from GTFS links. The [release mapper](https://github.com/opentripplanner/OpenTripPlanner/blob/521cd5d8acaae628878f43bf5946f4942c118548/application/src/main/java/org/opentripplanner/routing/algorithm/mapping/StatesToWalkStepsMapper.java#L209-L265) starts a new instruction for the generic pathway. The [development mapper](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/path/step/StatesToStreetStepsMapper.java#L250-L345) folds a short `CONTINUE` under [30 m](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/path/step/StatesToStreetStepsMapper.java#L50-L54) into the current instruction. This accounts for the 7 m on the entrance step.

**Nearby streets.** At `grid-+0-1`, about two metres west, both first walks include a 2.01 m street stair before the entrance. The release shows 35 s and development 2,041 s. The [release street calculation](https://github.com/opentripplanner/OpenTripPlanner/blob/521cd5d8acaae628878f43bf5946f4942c118548/street/src/main/java/org/opentripplanner/street/model/edge/StreetEdge.java#L1032-L1044) uses the [walk defaults](https://github.com/opentripplanner/OpenTripPlanner/blob/521cd5d8acaae628878f43bf5946f4942c118548/application/src/main/java/org/opentripplanner/routing/api/request/preference/WalkPreferences.java#L35-L41) of 1.35 m/s and a stair time factor of 3. Development [maps wheelchair speed](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/streetadapter/StreetSearchRequestMapper.java#L119-L125) to [1 m/s](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/routing/api/request/preference/WheelchairPreferences.java#L32-L50) and [uses a factor of 1,000](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/model/edge/StreetEdge.java#L55-L67) for [time on street stairs](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/model/edge/StreetEdge.java#L1075-L1081). This explains the scale of that example. Other street and snapping differences are possible. Comparing whole builds cannot isolate every cause.

Across the 12 controls, 1,200 departure seconds from 09:50:00 through 10:09:59, 96 requests one minute before scheduled trips from 06:00 to before 22:00 and 81 grid points, 56 replies match exactly. Another 1,252 differ only in `steps`. The other 81 are 80 grid requests and `north-chair`, which keeps the same trains with 172 s versus 183 s of access. Groups overlap in location and time. The 10:02:54 train is first in both builds through a request time of 10:02:24. A request one second later moves to the 10:22:54 service.

## Sources and credits

**Powered by VBB: [www.vbb.de](https://www.vbb.de/)** · Verkehrsverbund Berlin-Brandenburg [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). S-Bahn Berlin GmbH operates the selected services. The results use the field kit’s re-serialized 266-trip schedule projection and reduced local map. Map © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright), [ODbL 1.0](../field/licenses/ODbL-1.0.txt). See the [source inventory](../field/inputs/sources.json), [map database](../field/inputs/roads.json) and [notices](../field/NOTICE.md). The responses are derived results. The external OTP binary identifies [release 521cd5d8](https://github.com/opentripplanner/OpenTripPlanner/tree/521cd5d8acaae628878f43bf5946f4942c118548). The field baseline is [12772017](https://github.com/opentripplanner/OpenTripPlanner/tree/127720170ecc3486057053b4146a1c3be82bbdc0).

Tanmay Patil directed the work. OpenAI Codex generated this supplemental replay, analysis and writing. Independent human review is pending. No owner, project or agency endorsement is implied.
