# How to check the result

## Three graph builds

The comparison uses OpenTripPlanner [127720170ecc3486057053b4146a1c3be82bbdc0](https://github.com/opentripplanner/OpenTripPlanner/commit/127720170ecc3486057053b4146a1c3be82bbdc0).

| Column prefix | Level annotations on board and alight edges | Hop count used for timing |
| --- | --- | --- |
| `before` | Regular-stop lookup only | Original regular-stop lookup |
| `after` | Fill absent levels from the pathway endpoints | Original regular-stop lookup |
| `experimental` | Same recovered annotations as `after` | Recompute from both mapped endpoints |

Only `after` is proposed. The experimental timing variant tests a possible side effect. The [GTFS reference](https://github.com/MobilityData/gtfs/blob/68a4380eff479acf29f8feaa48eb002706f1868c/gtfs/spec/en/reference.md#L752-L780) defines the index as a relative vertical position. It makes `traversal_time` optional and recommended for elevators, and `stair_count` optional and recommended for stairs. It supplies no travel-time calibration for a unit of index difference.

[Graph construction](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/graph_builder/module/AddTransitEntitiesToGraph.java#L264-L379) uses an absolute difference for distinct known indices and defaults to one otherwise. [ElevatorHopEdge](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/model/edge/ElevatorHopEdge.java#L211-L216) prefers a positive time. The [defaults](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/api/request/ElevatorRequest.java#L26-L29) give an untimed hop the integer part of 20 seconds times the count. Boarding adds 90 modeled seconds. A lift’s weight equals twice this total elapsed time in seconds plus 15 boarding units and one alighting unit. Weight controls path choice. Elapsed time is a separate output.

The [instruction resolver](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/path/step/VerticalTransportationResolver.java#L27-L41) compares endpoint indices. Equal or missing endpoints give unknown direction. Both datasets have indices on every elevator endpoint. For unnamed levels OTP uses the numeric index. Sofia's four distinct indices are spaced eight units apart. Their spacing is insufficient evidence of a count of physical floors or of a ride duration.

## When one stairway wins

There are two ways to construct a request in this test. A bare [street request](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/api/request/WalkRequest.java#L33-L37) uses 1.33 m/s. Applying [StreetSearchRequestMapper](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/streetadapter/StreetSearchRequestMapper.java#L59-L67) to a wheelchair-enabled route request sets the speed to [1.0 m/s](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/routing/api/request/preference/WheelchairPreferences.java#L31-L58). [Upstream #8146](https://github.com/opentripplanner/OpenTripPlanner/pull/8146) added this mapping. Both Java runs search explicitly chosen vertices.

In either case, [PathwayEdge](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/model/edge/PathwayEdge.java#L99-L133) uses an explicit time or the positive distance divided by the chosen speed, truncating to milliseconds per edge. [Pathway](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/transit/model/site/Pathway.java) supplies straight-line distance when needed. Python independently uses the haversine formula with a 6,371,010 m radius and seven-decimal coordinates. A zero-duration connector adds one weight unit. No tested slope exceeds 0.083.

[Wheelchair reluctance](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/model/edge/StreetEdgeReluctanceCalculator.java#L47-L74) starts at twice elapsed seconds. Mode 2 is considered inaccessible and incurs a factor of 25. The extra [100-fold stair factor](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/api/request/WheelchairRequest.java#L19-L30) requires a nonzero [stair count](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/model/edge/PathwayEdge.java#L200-L202). [Escalator traversal](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/model/edge/EscalatorTraversal.java#L40-L54) is blocked.

For Sofia's generic landings `SU_N8` and `SU_N9`, both endpoint orders give the following local comparison.

| Link | Elapsed seconds | Weight |
| --- | ---: | ---: |
| Original and proposed elevator | 90 + 20 = 110 | 2 × 110 + 16 = 236 |
| Parallel stairs at 1.0 m/s | 12.448 | 2 × 25 × 12.448 = 622.4 |
| Parallel stairs at 1.33 m/s | 9.359 | 2 × 25 × 9.359 = 467.95 |
| Experimental elevator | 90 + 20 × 8 = 250 | 2 × 250 + 16 = 516 |

At the mapped 1.0 m/s, both elevator costs beat the stairs. Two additional Python checks put the switch between 1.20 m/s and 1.25 m/s. They yield stair weights of 518.65 and 497.9, respectively. At 1.33 m/s the experimental path has less modeled elapsed time despite a higher weight than the original path. A dedicated test in the companion review uses a 12 m staircase and an untimed elevator with an index gap of eight. At 1.33 m/s the sparse case gives a stair weight of 451.1. Adding a count of 24 steps raises it to 45,110, retaining the lift. A shorter 5 m staircase with an omitted count costs 187.95 units. It beats both elevators at that speed. At 1.0 m/s the 12 m stairs cost 600 and the 5 m stairs cost 250. The latter beat only the experimental elevator. These controls use independent synthetic geometry.

### A separate existing choice of stairs

On the original graph, `OM_E1` to `M308` and its reverse already use a stairway when an elevator route exists. At 1.0 m/s the native search takes 135.547 seconds at weight 485.758. The filtered alternative takes 238.075 seconds at weight 509.15. At 1.33 m/s the native search gets 129.208 seconds and weight 424.024. With modes 2 and 4 explicitly excluded, the modeled route takes 233.590 seconds and has weight 500.180. This pair is separate from the new switch in the timing experiment.

A **Python-only sensitivity check** holds the original elevator costs fixed and applies the existing stair multiplier to mode-2 links even with no count. At either speed it changes exactly those two Sofia choices and none of the 432 Edmonton choices. This penalty is finite. It cannot ensure avoidance when there is no other path. The proposed elevator patch makes no change to stairs.

## Graph and schedule checks

The independent search uses Dijkstra’s algorithm on directed records, preserving parallel links and adding OTP's low-cost parent connections for boarding areas. It evaluates every linked entrance against every linked platform of the same station, in both directions. A platform directly above a linked boarding area also counts as linked. The `none` filter uses native wheelchair behavior. `stepFree` additionally excludes pathway modes 2 and 4. This name describes the filter only. Neither setting proves a station is accessible. For instance, Sofia has different pathway modes between the same endpoints.

There are 432 directions in 30 Edmonton stations and 566 in 50 Sofia stations. The Java runs also test 16 additional directed Sofia landing pairs per filter because some elevators join nonterminal nodes. Results are checked for endpoint continuity, every direction, every time contribution, the ordered IDs and minimum weighted cost. Positive costs allow counting tied paths. Four unfiltered Edmonton queries tie on weight. The saved Java rows agree with Python’s lexicographic choice. All 258 reachable filtered Edmonton queries have a unique minimum. The station harness fixes the request clock at `2026-12-31T10:00:00Z`, before Sofia’s declared service interval. No street network, timetable, live status, observed riders or fare validation enters either station search. That clock is only a common origin for elapsed time.

The companion Java harness additionally passes the production step objects through OTP’s GraphQL feature resolver. Its extra local root field supplies the steps, bypassing the HTTP service. For each request setting across all three builds, the independent replay verifies 2,028 Edmonton elevator features, including their position, direction and both named levels. Each build contributes 112 isolated lifts and 564 uses on returned routes. This in-process check only tests the elevator fields.

The service projection separately checks GTFS service days 2027-01-01 and 2027-01-04. A service day can extend past midnight. Both snapshots define service through `calendar_dates.txt` without a base calendar or frequencies. The projection retains active rail trips (route type 0 Edmonton, 1 Sofia), their full stop sequences and relevant columns. When given the originals, the script checks for additional active calls on other route types at the tested platforms. Record numbers include the header as 1.

For entrance to platform, the platform must have a scheduled departure allowing ordinary pickup and a subsequent stop. For the reverse, it must have a scheduled arrival allowing ordinary drop-off and a preceding stop. The `served` counts require an appropriate call on each sampled day. They measure timetable context only. No arrival is matched to a train. At Clareview, 79771 was an arrival terminus on both days, while 79772 originated trains. At Belvedere both platforms supported both roles. Sofia’s checked trips provided no affirmative wheelchair flag. A missing or unknown flag gives no evidence of inaccessibility.

### Why Edmonton kept the same paths

The following structural check uses the direct 1.33 m/s setting. With modes 2 and 4 excluded, nine of the eleven lifts whose experimental cost changes are bridges. Removing either direction together with its reverse disconnects their endpoints. A simple path between fixed endpoints must either always use each such bridge or always avoid it.

The two remaining lifts share one endpoint at MacEwan. Together they form a cut. A simple path crossing the cut incurs the same increment on either lift. A detour through both lifts costs at least 472 units, while the two walkways through E196 cost 150.372. Such a detour cannot win. The replay verifies these conditions, retaining the cross-station `Mut-04` link. As a separate Python check, 1,012 of 43,890 ordered distinct pairs among all linked locations connect under this mask. The experiment changes 96 elapsed times and no selected paths. This larger check is independent of the 432 Java entrance–platform queries.

## Finding and pinning the feeds

The January 1 [Mobility Database directory](https://files.mobilitydatabase.org/feeds_v2.csv) contained 4,801 GTFS listings. A targeted screen retained active, officially flagged sources with authentication type 0 and both `Levels` and `Pathway Connections` features. It excluded the earlier MBTA case. These feature tags can omit real pathway files. The screen does not measure prevalence. A preliminary check also looked at the unofficial listing mdb-3634. It contained only mode-6 records and falls outside the table.

For each selected public archive, a bounded 65,536-byte suffix request inspected the ZIP directory. Additional requests read individual members, checking archive identity between responses and verifying length and CRC. A blank date in the screen means it was absent or unchecked. The screen counted untimed mode-5 rows with a generic node, two resolved level indices and an absolute difference other than zero or one. `generic_pairs` requires both ends to be generic. Eight Sofia and eleven Edmonton records matched. The station tests then inspected all elevators in both feeds, including ten Sofia links without a generic endpoint. The other eleven listings supply negative or incomplete evidence. One, Delhi Accessibility, had only auxiliary tables. The Santiago listing's declared interval had just ended. Directory status alone cannot establish service.

The two full selected archives were read with a 32 MB limit. The Sofia publisher download matched the mirror byte-for-byte. Both full ZIPs passed the integrity check. Version-specific mirror URLs returned the expected suffix and generation at inspection. Retention is uncertain. The hashes below and the member digests in [sources.json](data/sources.json) identify the observations.

| Source | Declared service interval | Full ZIP SHA-256 |
| --- | --- | --- |
| [Edmonton](https://files.mobilitydatabase.org/mdb-714/latest.zip?generation=1796434412119256) | 2026-11-26 to 2027-02-06 | `7705458bfcce8392a87acc71005721205cb5f148ce2bc1593d2ebd8b73cdeb0a` |
| [Sofia](https://files.mobilitydatabase.org/mdb-2848/latest.zip?generation=1798770797354368) | 2027-01-01 to 2028-01-01 | `25a43f359841dd75b47b0f6e4e6ba9a4f8a4143f71539cb3b2271b5ec87f9c73` |

## Full-feed validation and optional reruns

The [MobilityData Validator CLI 9.0.1](https://github.com/MobilityData/gtfs-validator/releases/tag/v9.0.1) completed both full archives without system errors. Edmonton had one validation error, a local short phone number in `agency.txt` record 2. Sofia had no validation errors. Both returned warnings. The script checked all recorded missing-recommended-field warnings against pathway rows, including 27 Edmonton and 18 Sofia elevator times, and six Edmonton and 266 Sofia stair counts. Sofia’s aggregate trip-coverage warning warrants caution. The checked platform calls were verified directly from service dates, trips and stop times. Other notices include duplicate trips in Edmonton and unsorted stop times in Sofia. Call counts refer to scheduled rows. See [the normalized results](evidence/validation.json).

To reproduce validation with JDK 25 and the pinned JAR (SHA-256 `59616efa88ea0abe83feb00bc961f925e7ac6ea5629bf5e0ca8a1cc6cc4e2ccb`), place the outputs outside this directory. These commands expect authorized local inputs.

```sh
java -XX:ActiveProcessorCount=1 -Xmx1100m -jar /path/to/validator.jar \
  -svu -c CA -d 2027-01-01 -i /path/to/edmonton.zip -o /tmp/edmonton-report
java -XX:ActiveProcessorCount=1 -Xmx1100m -jar /path/to/validator.jar \
  -svu -c BG -d 2027-01-01 -i /path/to/sofia.zip -o /tmp/sofia-report
python3 -IB replay.py --edmonton /path/to/edmonton.zip --sofia /path/to/sofia.zip \
  --edmonton-report /tmp/edmonton-report --sofia-report /tmp/sofia-report
```

The optional `--catalogue feeds_v2.csv` reproduces the metadata projection from the exact original CSV. Repeat `--screen mdb-205 FILE.zip` with any listed ID to check its source table hashes and recompute the counts. Without those input files the replay checks the captured selection and recorded counts only. The optional `--upstream DIRECTORY` checks the companion Java packet hashes, Edmonton-only trace selection and all three synthetic controls. The optional `--sofia-traces DIRECTORY` with `--sofia` compares local Sofia-only Java output files named `{before,after,experimental}_{routes,hops}.csv`. To generate these files, use the companion review’s Java replay with `--source /path/to/otp-source --experimental --mapped --local-station /path/to/sofia.zip --station-results /path/to/new-directory`. The runner writes the direct results in that directory and the 1.0 m/s results in its `mapped/` subdirectory. It assigns the case ID `stationLocal`. No Sofia trace files are distributed here.
