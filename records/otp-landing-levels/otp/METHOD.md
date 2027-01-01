# Reproduce the elevator level review

## A quick check in the application module

Use a clean, disposable OpenTripPlanner working tree at [127720170ecc3486057053b4146a1c3be82bbdc0](https://github.com/opentripplanner/OpenTripPlanner/commit/127720170ecc3486057053b4146a1c3be82bbdc0), JDK 25 and Maven 3.9. Set `PACKET` to the absolute path of this folder. From the repository root, apply just the new tests first.

```sh
git apply --check "$PACKET/patches/upstream.patch"
git apply --include='*/AddTransitEntitiesToGraphTest.java' "$PACKET/patches/upstream.patch"
mvn -B -ntp -pl application -am -Dplugin.frontend.skip=true \
  -PprettierSkip,checkstyleSkip -Dsurefire.failIfNoSpecifiedTests=false \
  -Dtest=AddTransitEntitiesToGraphTest test
```

Expect five tests, two failures and no errors. The new cases should fail specifically on an empty `findHorizontalEdgeLevelInfo`. The lower endpoint expects `Platform` at −1. The unnamed upper endpoint expects `2.5` at 2.5. A dependency failure is a different result.

```sh
git apply --include='*/AddTransitEntitiesToGraph.java' "$PACKET/patches/upstream.patch"
mvn -B -ntp -pl application -am -Dplugin.frontend.skip=true \
  -PprettierSkip,checkstyleSkip -Dsurefire.failIfNoSpecifiedTests=false \
  -Dtest=AddTransitEntitiesToGraphTest test
```

All five should pass. The test builds bidirectional generic-node elevators with and without an explicit duration. It inspects each landing's incoming and outgoing edges, both hop edges, their time override and the untimed one-level fallback. The [normalized report](evidence/focus.json) preserves each assertion failure.

## Rebuild from a pinned source

From the packet directory, run the command appropriate to your inputs. The reproducibility runner was tested on Linux with Python 3.12, Git, JDK 25 and Maven 3.9.11. It requires no Python packages. Use `JAVA_HOME` and put Maven on `PATH`.

```sh
python3 -IB replay.py
python3 -IB replay.py --source "$OTP_CHECKOUT" --mapped --adjacent
python3 -IB replay.py --source "$OTP_TAR_GZ" --offline --experimental --mapped
```

* The first command stays offline. It hashes the packet, applies each diff in two parts to fresh copies of both original Java files, checks every resulting Git blob, reverses each diff, validates source table hashes and regenerates the summaries from the saved traces. It checks archived build records without executing Maven.
* `--source` accepts either an existing Git repository containing the exact commit or the [recorded GitHub archive](https://codeload.github.com/opentripplanner/OpenTripPlanner/tar.gz/127720170ecc3486057053b4146a1c3be82bbdc0). The runner archives the pinned commit independent of any working-tree changes. For a tarball it also checks the archive SHA-256. Both paths require the recorded commit marker and [full tree digest](data/upstream.json). An upstream archive regenerated with different compression can have different bytes. In that case use the Git repository option.
* The runner extracts to a temporary directory, initializes a local snapshot for Maven’s Git metadata plugin and applies only the test file. It requires the exact recorded assertion failures, runs station searches on that production baseline, applies the production file, repeats the tests and searches, and compares the complete trace bytes. The snapshot has a local commit ID. The tree hash identifies the original source. A checkout provided as input stays untouched. `--scratch DIR` selects an existing parent for temporary files.
* `--offline` adds Maven's `-o` flag. The dependencies and plugins must already be cached. Otherwise Maven resolves them normally. `--adjacent` includes Checkstyle and the 99 selected suites. Their [selector and run records](evidence/build.json) and [suite totals](evidence/adjacent.csv) are retained. The street, transit elevator-status and application modules contributed 327, 8 and 369 tests respectively. The selection includes GTFS mapping, site models, street steps and edges, OSM elevator tests and test classes matching `*Elevator*Test`.
* `--mapped` also runs the application request profile. Without this option the live run uses the direct street request. The offline check always verifies both archived profiles.
* `--experimental` repeats the sequence in a separate temporary copy with the [timing alternative](EXPERIMENT.md). That patch has its own test for the changed multiplier. The test-only build of either variant must reproduce the same unmodified station output.

The focused runs used Corretto 25.0.5.1 on Linux and three Surefire forks capped at 384 MiB each. Normal OTP settings can use more memory. A separate styles run used Node 24.22.3. To check just the changed files in an already patched tree, use the following command.

```sh
mvn -B -ntp -pl application -am -Dplugin.frontend.skip=true \
  -PprettierCheck '-DspotlessFiles=.*AddTransitEntitiesToGraph(Test)?\.java' validate
```

To repeat the wider test run on the proposed patch, use the following command.

```sh
python3 -IB replay.py --source "$OTP_CHECKOUT" --single-fork-reactor
```

The upstream POM sets three Surefire processes. A first exploratory run of the timing alternative with 384 MiB per process exhausted heap in ArchUnit. The wider verification of the proposed fix therefore used a separate temporary copy, changing only that POM setting from three forks to one. The local Maven and test JVMs were capped at 1,152 MiB and 1,792 MiB. The runner selects one fork in its scratch copy, uses your JVM memory defaults and restores the POM after testing. Neither public patch changes the POM.

This run includes the 17 Maven projects selected by `-pl application -am test`, with the upstream default exclusion of the integration tag. It does not cover every repository module or hosted CI. The [1,456 suite records](evidence/reactor.csv) contain 10,361 reported tests, of which 20 were skipped and 10,341 passed. Every one of the 99 selected suite records occurs in that total. The public bundle excludes raw Surefire XML, which contains machine-specific paths and environment details.

The local run checked [public descriptors](evidence/public-api.txt) using `javap -public -s` against each compiled class. No new serialized fields were introduced. Existing graphs need a rebuild to gain the annotations.

## What the Java code tests

[StationReplay.java](proof/StationReplay.java) and [GraphQLReplay.java](proof/GraphQLReplay.java) compile against the classpath reported by the actual application Surefire run. The recorded classpath had 362 entries including 14 local class directories. The runner requires the locally compiled street and application classes and rejects an OTP shaded release bundle.

1. The OneBusAway GTFS reader loads the station projection or a full synthetic mini-feed. OTP’s `GTFSToTransitDataImportMapper` maps it. The probe checks that every pathway survived before calling `AddTransitEntitiesToGraph.addToGraph` and indexing the graph.
2. For every directed elevator hop it locates the matching source pathway and the attached board and alight edges. It traverses those three actual edges. It checks the explicit duration, time increment, endpoint identities and directed edge order. It compares each walking instruction to the level records stored on the board and alight edges.
3. The station search uses a wheelchair-enabled `WALK` request at 2026-12-31 10:00 UTC. No OSM streets, live equipment feed, timetable trip or access walk outside the station is involved. The probe reads OTP’s concrete state chain to retain unrounded milliseconds and the selected edge order. It checks every routed elevator instruction against the corresponding direct traversal.
4. OTP’s `StreetLegMapper` builds the actual `WalkStep` objects. A small site resolver delegates stop and entrance lookups to the imported data. `SchemaFactory.createSchema()` supplies OTP’s GTFS GraphQL schema. The harness adds a local `replaySteps` query field to expose those walk steps, then resolves the existing `step.feature` union in batches. It checks `__typename`, `from { level name }`, `to { level name }` and `verticalDirection`. This tests the schema and field resolvers in process. The added root exists only inside the harness. It does not exercise HTTP or the public journey-planning query.

### Two ways to build the wheelchair request

* **Application mapper, 1.0 m/s.** A `RouteRequest` identifies the imported endpoints by ID, selects wheelchair travel and fixes the time. OTP’s [StreetSearchRequestMapper](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/streetadapter/StreetSearchRequestMapper.java#L46-L84) replaces walk preferences with [wheelchair defaults](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/routing/api/request/preference/WheelchairPreferences.java#L16-L58). The harness then selects `WALK` and supplies the exact station vertices. This is a test of the mapper and the station graph. It bypasses geocoding, street linking and multimodal trip planning.
* **Direct street request, 1.33 m/s.** Calling `StreetSearchRequest.of().withWheelchairEnabled(true)` directly retains the [default walk speed](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/api/request/WalkRequest.java#L31-L37). This lower-level test reproduces the earlier probe settings. These values can differ under user or deployment overrides.

The runner checks speed, wheelchair flag, start time and the relevant reluctances in both profiles. Comparisons of the patches hold the request profile fixed. Both sets of walking steps go through the same GraphQL field resolvers. An API output check does not convert a low-level street request into an application request.

The [profile comparison](evidence/profiles.csv) holds the build and query fixed and varies the request constructor. In each build, elapsed time and weight change for 362 of the 432 Edmonton requests under `none` and 206 of 432 under `stepFree`. All six MBTA durations also change. Only synthetic stair fixtures change the selected links between profiles.

All real elevator rows retain their supplied data. The [GTFS level specification](https://gtfs.org/documentation/schedule/reference/#levelstxt) describes relative position. The [OTP direction resolver](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/path/step/VerticalTransportationResolver.java#L26-L40) compares the two endpoint indices. An absent or equal index leaves direction unknown. The fallback for an absent level name remains the numeric index. A separate [cost experiment](EXPERIMENT.md) measures the consequences of using these indices in the hop calculation.

## Inputs and selection

[Source hashes](data/sources.json) identify the original members. [prepare.py](proof/prepare.py) regenerates the precise controls and query lists. Scopes differ by dataset.

| Case | Input selection | Searches per build |
| --- | --- | ---: |
| `stationMBTA` | All 9,535 pathways, 10,320 stops, level table. Two directions at one entrance and four platform connections under two facility conditions. | 6 |
| `stationVBB` | All 1,552 directed elevators with endpoints, 314 parent stations and the level table. Four fixed directions on the elevator-only graph. | 4 |
| `stationEdmonton` | All 6,848 stops, 295 pathways and the level table. Every entrance and platform used as a pathway endpoint that share a parent station, in both directions. | 432 × 2 |
| `stationVBBTest` | Same VBB projection with only the duration of pathway `219490` removed. This is a counterfactual. | 4 |
| Nine mini-feed variants | Base, one-way, timed, equal, missing, fractional, regular pair, mixed entrance/platform and unnamed level. | 9 × 12 |
| `boardingArea` | One boarding area and one generic node. | 2 |
| Three stair controls | Sparse index, counted steps and short staircase, four directions per filter. | 3 × 8 |

The `none` filter is OTP's wheelchair search with no extra edge exclusions. A mode-2 link can still receive a finite cost. `stepFree` explicitly excludes GTFS mode 2 and 4 links. `outage905` also excludes both MBTA pathways associated with facility 905. This is a simulated closure. A facility can cover multiple links, including four for 972. These labels describe test filters, with no assurance of real accessibility.

The [MBTA index](evidence/mbta_index.csv) and [VBB index](evidence/vbb_index.csv) use source CSV record ordinals counting the header as one. Duplicate direction keys on the packaged feeds fail the replay. Non-lift links are identified by directed endpoints, mode group and modelled length. Elevator links are mapped through their separate onboard vertices. The 432 Edmonton requests refer to directions through a station. They do not imply that each platform offers both boarding and alighting on a specific date.

## Audit the outputs

The stage names are `before` for unmodified production code, `after` for the proposed fix and `experimental` for the timing experiment. See [application-mapped results](evidence/mapped/) and [direct street results](evidence/).

| Record | Meaning |
| --- | --- |
| `*_hops.csv` | One row per directed elevator traversal. `levels` is the OTP hop multiplier, while `board` and `alight` are landing indices. A zero explicit duration means no positive override. |
| `*_routes.csv` | One row per request, with the ordered GTFS pathway and station IDs. An empty duration accompanies no route. |
| `*_costs.csv` | Actual final search weight and the ordered elevator directions. Join on case, origin, destination and filter. |
| `*_api.csv` | The in-process GraphQL fields for each elevator use, including the zero-based elevator position within a route. Empty levels represent nulls. |
| `elevators.csv`, `queries.csv`, `changes.csv` | Reconstructed counts and the timing experiment's changed routes. Each changed row includes original and proposed values. |

[verify.py](proof/verify.py) rebuilds the directed station multigraph from raw records and computes shortest weighted paths with Dijkstra's algorithm. It verifies all link directions, endpoint continuity, route times, optimal costs and disconnected searches. It compares the exact proposed and original links even when several minimum-cost routes are possible. The live byte comparison is stricter than minimum-cost equivalence. A different tie break can fail that comparison.

For the packaged inputs, the wheelchair model rejects escalators and uses the configured masks. It applies a supplied positive duration first. Otherwise it uses walking distance at the selected 1.0 or 1.33 m/s, with a spherical coordinate fallback and then 0.4 m per counted stair where required. Zero-time walking links have cost one. A nonzero time has a base cost of twice the duration in seconds, multiplied by 25 for the wheelchair-inaccessible stair modes in this sample and by 100 for nonzero stair counts. The included slopes stay within 0.083. Elevator times use the supplied duration or 20 seconds per hop level, truncated to integer seconds, with 90 seconds added for boarding. Elevator cost is twice total seconds plus 16. The checker verifies every observed multiplier against the recorded level values and stop types before using it. This limited model does not attempt to replace the general router.

To test the checker itself, run `python3 -IB proof/test_verifier.py`. It verifies clean inputs first, then requires rejection of 13 deliberately inconsistent copies. The cases include a lost GraphQL step, wrong label, false disconnection and a more expensive stair choice. It also checks the six staircase and speed combinations in both directions. The original traces stay untouched.

## Optional synthetic feed validation

```sh
python3 -IB replay.py --validator "$VALIDATOR_JAR"
```

The runner checks the SHA-256 recorded in [validator.json](evidence/validator.json), then runs the [MobilityData GTFS Validator 9.0.1 CLI](https://github.com/MobilityData/gtfs-validator/releases/download/v9.0.1/gtfs-validator-9.0.1-cli.jar) on the five complete top-level synthetic ZIPs. It uses US rules on 2027-01-01 with version updates disabled. Four feeds omit recommended fields intentionally. `elevator-explicit.zip` has no notices. The partial agency projections and generated edge cases are outside this validation claim.

## Optional local station replay

To investigate other data that may be used locally, supply a GTFS ZIP and a new result directory outside the packet.

```sh
python3 -IB replay.py --source "$OTP_CHECKOUT" --experimental --mapped \
  --local-station "$GTFS_ZIP" --station-results "$NEW_RESULTS"
```

This projects `stops.txt`, `levels.txt` and `pathways.txt` from the ZIP root. It queries all entrance/platform pairs sharing a parent, plus both directions between elevator endpoints. The requests are deduplicated and repeated under `none` and `stepFree`. If an endpoint cannot be represented in the graph, the harness reports a failure. It assumes single-feed identifiers without commas, quotes, pipes, plus signs, line breaks or the reserved prefix `parent:`.

Local CSVs use `stationLocal`. The top-level CSVs cover direct street requests. With `--mapped`, the `mapped/` subfolder also contains application-mapped results. The routes include weight and elevator directions directly. OTP's generated boarding-area links are labelled `parent:<area-id>`. Where the trace cannot distinguish several direct links with the same endpoints, mode group and distance, it lists their sorted IDs joined by `+`. This denotes alternatives. Neither the resulting local CSVs nor local source data are part of this review. Check usage terms before sharing them.

## Upstream context

The source and associated issues were checked on 1 January 2027. Searches of read-only GitHub issue and pull-request records covered `findStopLevel`, `getRegularStop`, `StopLevel`, `AddTransitEntitiesToGraph`, `level_id`, `level_index`, `traversal_time`, pathway elevators and open elevator work. No matching correction surfaced. This search cannot establish that no other work exists.

Related work includes [missing levels](https://github.com/opentripplanner/OpenTripPlanner/issues/3362), [name fallback](https://github.com/opentripplanner/OpenTripPlanner/pull/3364), [GraphQL step features](https://github.com/opentripplanner/OpenTripPlanner/pull/6897), [duplicate elevator labels](https://github.com/opentripplanner/OpenTripPlanner/pull/7048), [SIRI-FM outages](https://github.com/opentripplanner/OpenTripPlanner/pull/8258) and [pathway escalators](https://github.com/opentripplanner/OpenTripPlanner/pull/8322). The proposed change addresses missing GTFS landing metadata only.

The [contribution guide](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/CONTRIBUTING.md) requires contributors to understand and explain AI-assisted work. The [PR template](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/.github/pull_request_template.md) recommends attending a developer meeting to arrange review. The draft and evidence remain local. See [credits and source terms](NOTICE.md).
