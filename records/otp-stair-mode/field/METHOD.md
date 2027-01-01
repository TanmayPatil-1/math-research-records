# Reproduce the staircase cost experiment

## Start offline

Run these commands from the packet directory with Python 3.12 on Linux. The replay uses only the standard library. All file names are relative to this directory.

```sh
sha256sum -c SHA256SUMS
python3 -IB replay.py
python3 -IB test_replay.py -v
```

The second command rechecks every listed file, regenerates the fictional controls and OSM PBF in memory, verifies the [viewer data](view_data.py), rebuilds the two local station graphs, and compares 1,428 archived Java searches to independent shortest paths. It checks the [S5 schedule](inputs/s5.zip), all 4,191 recorded HTTP results and the derived summaries. It checks the consistency of the wider [regional summary rows](evidence/preferred.csv) against the four [platform counts](evidence/access.csv). Recreating the full regional and Bucharest graphs requires additional source inputs. No Java process is started by the default command. The optional [11 regression tests](test_replay.py) check both directions, signed counts, the nominal zero-time edge cost, a wrong mode, disconnected links, a valid but nonminimal station path, boarding boundaries, a skipped eligible train, incorrect service day, missing vehicle affirmation and the fine-grid examples.

## Fresh OpenTripPlanner replay

The experiment targets [dev-2.x at 127720170ecc3486057053b4146a1c3be82bbdc0](https://github.com/opentripplanner/OpenTripPlanner/commit/127720170ecc3486057053b4146a1c3be82bbdc0). The local tests used JDK 25.0.5.1, Maven 3.9.11 and Python 3.12.14. Start with a trusted, dedicated checkout at the pinned commit. Set `OTP` to its absolute path and `JAVA_HOME` to the JDK. Build the application and its dependencies, including the existing graph builder unit test. Maven may resolve dependencies. Add `-o` if the artifacts are already cached.

```sh
(
  cd "$OTP" &&
  mvn -B -ntp -pl application -am -Dplugin.frontend.skip=true \
    -PprettierSkip,checkstyleSkip -Dsurefire.failIfNoSpecifiedTests=false \
    -Dtest=AddTransitEntitiesToGraphTest test
)
scratch=$(mktemp -d)
python3 -IB replay.py --source "$OTP" --jdk "$JAVA_HOME" \
  --native all --work "$scratch/replay"
```

The runner reads the absolute Java classpath from the application test’s Surefire XML. An equivalent developer classpath can be supplied as a single line in `--classpath-file PATH`. It must contain local `application/target/classes` and `street/target/classes`. This option was used here with a Maven build of the same production sources. Its local source snapshot had a temporary Git commit for build metadata. The [source inventory](inputs/sources.json) pins the public revision, download digest, ten relevant source files and both generated controls. The digest checks cover these source files. Use an independently verified checkout and build for the remaining classpath.

[The runner](replay.py) writes under a new `--work` directory. It rechecks the selected sources and compiles temporary copies of the graph builder and pathway edge plus [PathwayProbe.java](PathwayProbe.java) ahead of the other application classes. It rebuilds each graph in a fresh directory. The entire run uses a single active JVM processor and up to 768 MiB Java heap per process. The graph and HTTP steps run sequentially. A native run takes several minutes. Only the HTTP stage opens a loopback endpoint on an ephemeral port. [The code](engine.py) shuts down each local server in a finally block. No outside API is queried.

* `--native stations` repeats Java searches for the included station tables and optional local archives.
* `--native http` builds and reloads each S5 graph, submits the standard [planConnection query](request.graphql) to `/otp/gtfs/v1` and compares every returned field to the archive. No schema additions or new GraphQL fields are used.
* `--native all` does both. The small public case is complete without the optional archives.
* `--source "$OTP"` alone checks pinned sources and generated control hashes without starting Java.

### Compare an independent change

A separate trusted source tree can be compared directly to the archived stair mode control. It needs only the two modified runtime files at their standard module paths. Supply the pristine build separately through `--source`.

```sh
python3 -IB replay.py --source "$OTP" --jdk "$JAVA_HOME" \
  --candidate "$MODIFIED_TREE" --native all --work "$scratch/candidate"
```

For the bundled cases this checks 476 station searches and 1,401 complete API responses, including the separate diagnostic requests. The runner writes `candidate.json` only after all selected checks pass. The report records the two source hashes and output hashes. Returning the unmodified Java sources here fails the comparison on the first S5 station table. The comparison ignores graph-inspector metadata and only checks search traces and returned API fields. It compiles no other candidate files, build metadata or test sources. Validate any serialization-version bump, public API signatures and project tests in the candidate’s own build.

## Additional source inputs

Use independently obtained, authorized copies matching [the inventory](inputs/sources.json). The listed latest URLs may change. Keep outputs under the terms of each data source. None of the scripts downloads data.

```sh
python3 -IB replay.py --vbb "$VBB_ZIP" --tpbi "$BUCHAREST_ZIP"
python3 -IB replay.py --vbb "$VBB_ZIP" --tpbi "$BUCHAREST_ZIP" \
  --source "$OTP" --jdk "$JAVA_HOME" --native stations --work "$scratch/regional"
```

Each additional input is optional. The first command repeats the independent station model on both source archives. The second compares the model with fresh Java routes. The full source test streams the large VBB stop-time and shape tables. For station results alone, `--regional-tables ZIP` accepts a ZIP with the pinned `stops.txt`, `pathways.txt` and `levels.txt` members, skipping the schedule projection and active-trip count. Supply `--osm ORIGINAL_XML` to recreate the reduced map from the exact historical map response. The conversion from the included JSON to PBF is checked in every run.

The [MobilityData GTFS Validator CLI 9.0.1](https://github.com/MobilityData/gtfs-validator/releases/download/v9.0.1/gtfs-validator-9.0.1-cli.jar) was run on the S5 projection and the full Bucharest archive. Check the JAR hash against [validation.json](evidence/validation.json) and use separate report folders. The report verifier checks validator version, date, country, archive identity and the complete notice count per code. It cross-references every missing-recommended-field pathway sample with the source CSV record. It does not inspect an external validator binary.

```sh
sha256sum "$VALIDATOR"
java -XX:ActiveProcessorCount=1 -Xmx1100m -jar "$VALIDATOR" -svu \
  -c DE -d 2027-01-01 -i inputs/s5.zip -o "$scratch/s5-report"
java -XX:ActiveProcessorCount=1 -Xmx1100m -jar "$VALIDATOR" -svu \
  -c RO -d 2027-01-01 -i "$BUCHAREST_ZIP" -o "$scratch/bucharest-report"
python3 -IB replay.py --s5-report "$scratch/s5-report" \
  --tpbi "$BUCHAREST_ZIP" --tpbi-report "$scratch/bucharest-report"
```

Neither archive produced a validation error or system error. The validator warned about six missing recommended stair counts in the projection and 320 in Bucharest. The S5 warnings include extended route type 109, repeated route names and inactive weekly calendar rows. The Bucharest warnings include incomplete coverage, speed, shape and missing timepoint issues. Its five extra files were reported as unknown. Validation checks feed structure and internal consistency. It cannot verify conditions on the ground.

## Three isolated source versions

[control.py](control.py) produces three temporary source sets. All other runtime classes are the same.

| Key | Change | Purpose |
| --- | --- | --- |
| `original` | Unmodified upstream | Reproduce the current behavior |
| `positive` | Just `stairCount != 0` becomes `stairCount > 0` | Isolate the old signed-count decision |
| `mode` | Carry an explicit `PathwayMode.STAIRS` flag on both directions and include it in the wheelchair stair multiplier | Measure the effect of treating a known stair consistently |

The `positive` version isolates a historical predicate on this checkout. It does not emulate an older release. The `mode` control adds a private boolean and factory overload in a test copy. Original low-cost connectors keep their old behavior. At the edge level, the control preserves counts, slopes, distances, durations, ordinary walking costs, signposts, instruction logic and transfer settings. A different selected route can change the returned instructions. The public inspection predicate is left untouched in this experimental control. **Rebuild every graph.** Adding a serialized field requires compatibility review. This code is for comparisons and must stay separate from any deployment.

### A numerical check

The [builder](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/graph_builder/module/AddTransitEntitiesToGraph.java#L174-L225) separates elevators and escalators. A [GTFS stair](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/transit/model/site/Pathway.java#L80-L102) is marked inaccessible for wheelchair costing. [PathwayEdge.traverse](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/model/edge/PathwayEdge.java#L99-L136) uses explicit traversal seconds first. Its fallbacks are supplied or coordinate-derived length divided by speed, then 0.4 m per absolute counted step. A zero-time edge gets a nominal weight of 1. The [wheelchair defaults](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/routing/api/request/preference/WheelchairPreferences.java#L18-L58) supply a base reluctance of 2, inaccessible-link multiplier of 25 and stair multiplier of 100. These affect generalized cost. Explicit seconds are preserved.

| Directed links | Components | Station time | Original cost | Mode cost |
| --- | --- | ---: | ---: | ---: |
| `139053 → 138988` | Stairs 5 s, walkway 25 s | 30 s | 5 × 2 × 25 + 25 × 2 = 300 | 5 × 2 × 25 × 100 + 25 × 2 = 25,050 |
| `265342 → 265347 → 138994` | Walkways 61 s, 29 s, 71 s | 161 s | 322 | 322 |

The reverse directions are `138990 → 139059` and `138992 → 265346 → 265341`. At the precise gate coordinate GraphQL access costs are 2 greater than their matching station-only weights. No seconds are added. These observed offsets include street linking.

For a normalized stair multiplier `f` the first route costs `250f + 50`. The second wins strictly when `f > 1.088`. OTP [normalizes small factors](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/core/utils/src/main/java/org/opentripplanner/utils/lang/Units.java#L29-L64) to tenths, resolving decimal ties to even. Mode inputs 1.0 and 1.05 retain the staircase. Inputs 1.06 and 1.1 select the walkway alternative. The original omits that factor on the link for all four inputs. These sensitivity controls are direct Java station requests.

### Independent station probes

[PathwayProbe.java](PathwayProbe.java) loads only station tables through the OneBusAway GTFS reader, maps them with `GTFSToTransitDataImportMapper`, checks that all pathways survived, builds the actual graph and runs `StreetSearchBuilder` between explicit vertices. The station event time is fixed at 09:01:20 UTC on 28 December 2026. No timetable, OSM street, equipment availability or public API is needed in that step.

* The mapped profile uses the application [StreetSearchRequestMapper](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/streetadapter/StreetSearchRequestMapper.java#L46-L84) and the wheelchair default 1.0 m/s, with 1.35 m/s for ordinary walking. Two placeholder coordinates allow `RouteRequest` validation. Both spatial envelopes are cleared for this vertex-to-vertex search.
* The direct profile uses `StreetSearchRequest.of()` with wheelchair enabled and retains 1.33 m/s. Each run checks the relevant speed and walk reluctance and compares versions within a single profile. All Neuenhagen station links have explicit times.
* The `native` policy uses the chosen request with its default finite costs. The separate `omit` comparison adds a hard skip only for GTFS modes 2 and 4. Escalators are already excluded by the wheelchair search. The filter is a diagnostic. It says nothing about grades, lift outages or conditions outside the model. Small bundled graphs also use `walk` and the four factor overrides.
* The [Python model](stations.py) builds a directed multigraph, negates a reverse stair count, reconstructs boarding-area parent links and uses a separate Dijkstra search. It checks every Java hop, summed time, cost to six decimal places and minimum weight. With tied minima any legal equal-cost chain is valid on the optional wider graphs. The local bundled traces are compared byte for byte.
* Only GTFS modes 1, 2, 4 and 5 occur in the tested inputs. For these selected graphs, absolute pathway slopes are within the default limit. Elevator weight is twice elapsed seconds plus 16. Elapsed time includes 90 seconds of boarding reserve and the supplied seconds or 20 seconds on an untimed unit-level lift. The code rejects any other untimed gap. This is a snapshot-specific check.

[The station archive](evidence/station-routes.zip) holds 18 S5 directions and 16 synthetic directions × 7 policies × 3 versions × 2 profiles. The fictional input contains two partial tables. It is never presented as a valid transit feed. Both signs of 19 steps, blank count, a five-second walkway, time only, distance only, count only and coincident untimed endpoints are exercised. A timed stair costs 25,000 with either sign in the original. In the historical predicate control, the negative direction costs only 250. A negative-count-only control with coincident points changes from zero milliseconds and weight 1 in the historical predicate to 5,714 ms and 28,570 in the direct original. The blank-count, zero-distance and zero-time control still has weight 1 in **all** versions.

The regional source contains 128,462 pathways. All 4,458 mode-2 rows omit a count. Select entrances and platforms that occur as pathway endpoints and have the same parent. Query both directions of every combination in each of 877 groups. The larger graph includes all pathways. There are 79,144 searches per version and profile, covering 39,572 directed pairs under two policies. The regional run uses original and mode only. Two exact cost ties between routes with and without stairs are excluded from the strict count. For a strict case with multiple best chains, the [public projection](evidence/preferred.csv) omits times and link IDs for that side. Four cases have a tied baseline and 20 have tied alternatives. The [aggregate](evidence/stations.json) also reports observed changes of link sequence, which can include unavoidable stairs and tie-breaking differences. That figure is a different measure from strict preference.

Bucharest includes all entrance and platform combinations within a parent, even one unlinked entrance. All 801 pathways are loaded. All three source versions query 960 directions in 59 groups under two policies and two profiles. Of these, 934 have a route and 540 have a route without modes 2 and 4. The 320 stair links have no length, count or traversal-time column. Coordinate-derived lengths make the result sensitive to walking speed. Both dates checked, 1 and 4 January 2027, have 1,630 active metro trips and ordinary pickup or drop-off in the tested direction for every strict case. Only eight strict directions in each profile have an explicit corresponding time. The stop table has 4,582 rows and omits the boarding column. All 66,640 trip accessibility fields are blank. No positive station-and-vehicle claim follows.

## Timetable and HTTP checks

[project.py](project.py) applies Monday service and exception dates, selects all active S5 trips in the VBB snapshot for 28 December 2026 and retains complete call sequences. The projection includes three route IDs, 266 trips, 6,111 stop-time records and the corresponding shapes, agency and calendar records. It retains 64 platforms, 31 parent stations, nine entrances, six generic nodes, 19 referenced levels and the 64 directed pathways at Neuenhagen. No matching transfer rows survived the selection. The source has no scheduled frequencies. [The service checks](schedules.py) require ordinary pickup at the origin, ordinary drop-off at the destination, increasing stop order, matching trip times and affirmative accessibility flags. The regional source screen counts active calls before testing the stronger directional condition at Neuenhagen.

Build the [selected GTFS](inputs/s5.zip) as `s5.gtfs.zip` with [the local street extract](inputs/roads.osm.pbf) and [configuration](inputs/build-config.json). The map covers only Neuenhagen. The baseline graph has 225 vertices and 444 edges. OTP reports 63 isolated stops, 63 vertices without edges, six car islands and three graph-connectivity notices. The destination uses a platform ID for this reason. Calendar filtering covers 27 December 2026 through 2 January 2027. The only study date is 28 December. The projection cannot answer questions about other lines, complete street catchments or real-world journey alternatives.

The [primary request set](inputs/variables.json) includes five origins and the reverse journey under each wheelchair setting. The exact entrance coordinate is `52.520860, 13.699894`. Its descriptor is “Nördlicher Zugang Treppe zum Bahnsteig”. The indirect path goes via `000300817003`, “Nördlicher Zugang Rampe zum Bahnsteig”. The reference platform is `de:12064:900320007:1:50`. The outward destination is `de:12064:900320006:1:50`. The reverse starts at Fredersdorf platform `de:12064:900320006:1:51`. The two `gate-id` controls fail with `LOCATION_NOT_FOUND` and are retained in the raw replies.

[engine.tests](engine.py) constructs 1,389 unlabelled-feed requests per source version, counting identical requests under separate test labels. The request uses `first: 3` with a 40-minute search window and an earliest-departure time expressed in CET. The recorded object is the complete `data.planConnection` value for the requested fields, keyed by case. The runner requires a successful HTTP response and rejects top-level GraphQL errors.

| Group | Cases per version | Scope |
| --- | ---: | --- |
| Primary | 12 | Gate coordinates, platform, gate ID, ramp gate, 0.00006° north, reverse |
| Time | 1,200 | One start per second from 09:50:00 to 10:09:59 |
| Day | 96 | Exactly 60 seconds before each checked departure from 06:00 to before 22:00 in each direction |
| Grid | 81 | Nine latitude offsets of 0.00002° and nine longitude offsets of 0.00003°, centered on the exact gate |

The [original](evidence/original.json.gz), [historical predicate control](evidence/positive.json.gz) and [mode control](evidence/mode.json.gz) use unchanged source values. The historical predicate control and original produced identical canonical replies. For each returned itinerary [itineraries.py](itineraries.py) reads all legs, validates timing against the selected schedule, checks service day and trip and platform flags, and verifies the sequence of requested modes. For the gate, reverse, time sweep and daytime probes, it independently selects the earliest eligible train given the tested access duration. At the gate, the latest feasible starts for 10:02:54 are 10:02:24 and 10:00:13. The difference interval starts at 10:00:14 because equality is accepted. The 131-second effect concerns a deliberately sampled headway. It provides no estimate of passenger exposure.

Two diagnostic builds rerun the 12 primary cases. Only `signposted_as` changes, to `trace-` plus the source pathway ID. All source rows are one-way. [The original diagnostic response](evidence/original-trace.json.gz) and [the mode diagnostic response](evidence/mode-trace.json.gz) must match their ordinary counterpart on all requested fields except steps. At the gate and in reverse the trace labels must agree with the exact directed station route. This establishes link identity independently of street-name formatting. The recorded count is 3 × 1,389 + 2 × 12 = 4,191 HTTP requests.

The [ordinary gate result](evidence/cases.csv) contains no `StairsUse` feature on the GTFS stair. [StatesToStreetStepsMapper](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/path/step/StatesToStreetStepsMapper.java#L204-L224) classifies that feature on a `StreetEdge`. The GTFS link is a `PathwayEdge`. A nearby point can hit an OSM `StreetEdge` staircase. Large access times in [the grid](evidence/locations.csv) reflect a separate [street timing rule](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/model/edge/StreetEdge.java#L1075-L1081) with an effective stairs time factor of 1,000. These values are model outputs.

The [viewer](view.html) works directly from a local file. Its JSON contains the verified intervals and selected grid fields. A separate offline Chromium check compared all 1,200 time settings with the raw leg times, all 81 grid values with the evidence, arrow keys and boundary controls, and viewport widths from 288 to 1,450 pixels. It made no network requests. The viewer is scoped to this exact source revision and map.

## Additional fine-grid check

[nearby.py](nearby.py) is separate from the primary experiment. It covers an approximately 2.22 m north–south by 2.03 m east–west rectangle centered on the entrance. The 21 × 21 points use offsets of 0.000001° latitude and 0.0000015° longitude in integer steps from −10 to +10. The departure remains 10:01:20 CET. The [table](sensitivity/points.csv) reports offset indices, exact query coordinates, estimated straight-line distances calculated on a sphere, first-train fields and link sequences from the sign trace. It includes 441 points and [the archive](sensitivity/replies.json.gz) contains 441 × 4 complete responses across original and mode, each with a separate sign trace. The center is repeated for calibration. Each center response is required to match the corresponding primary gate result.

```sh
python3 -IB nearby.py
python3 -IB nearby.py --native --source "$OTP" --jdk "$JAVA_HOME" --work "$scratch/nearby"
```

Use the optional `--classpath-file` as above. With `--candidate "$MODIFIED_TREE"` the native step checks the 882 mode replies only. The second command rebuilds graphs from the same source variants and repeats the requests on loopback. The code temporarily substitutes only the request iterator. All query fields and build inputs are unchanged.

| Query offset | Original access | Mode access | Original train | Mode train |
| --- | ---: | ---: | ---: | ---: |
| Exact coordinate | 30 s | 161 s | 10:02:54 | 10:22:54 |
| 0.1015 m east | 130 s | 261 s | 10:22:54 | 10:22:54 |
| 0.1112 m north | 30 s | 161 s | 10:02:54 | 10:22:54 |
| 0.4562 m, offsets +4 and −1 | 30 s | 161 s | 10:02:54 | 10:22:54 |
| 1.4253 m, offsets −9 and −10 | 1,169 s | 1,300 s | 10:22:54 | 10:42:54 |

All 441 starts returned routes. At the 170 using entrance `000300817002`, the stair route changed to the three walkways, with 131 s and 22 access-cost units added. At the 271 using `000300817005`, the tested first-itinerary fields were unchanged. Twelve starts selected the 10:02:54 departure only on the original. Eleven of these were away from the exact coordinate. Two additional points already used an OSM stair outside the station and shifted the next departure. The remaining 427 starts kept their train. These are sensitivity checks of coordinate snapping, OSM street costs and GTFS routing together. They provide no threshold in physical space and no passenger exposure estimate. The map and feed coordinates do not imply survey accuracy.

## Related upstream work

The [search inventory](evidence/upstream.json) records eight public issue and pull-request searches on 1 January 2027, the returned numbers and response digests. The terms were `stair_count`, `PathwayEdge`, `wheelchair stairs` and `pathways stairs`. The limited review found no exact duplicate. Other descriptions, branches or later changes can cover the same problem.

* [#7914](https://github.com/opentripplanner/OpenTripPlanner/issues/7914), [#7965](https://github.com/opentripplanner/OpenTripPlanner/pull/7965) and [#8027](https://github.com/opentripplanner/OpenTripPlanner/pull/8027) concern a negative count. The merged fix of 22 September 2026 handles both signs. Both old and current predicates evaluate false for zero.
* [#4163](https://github.com/opentripplanner/OpenTripPlanner/pull/4163) established cost-based wheelchair accessibility. [#8146](https://github.com/opentripplanner/OpenTripPlanner/pull/8146) introduced separate wheelchair speeds and preferences. Both motivate comparing costs and holding the request profile fixed.
* [#6897](https://github.com/opentripplanner/OpenTripPlanner/pull/6897) concerns vertical step features, [#7913](https://github.com/opentripplanner/OpenTripPlanner/issues/7913) concerns signposted walk instructions, and [#8214](https://github.com/opentripplanner/OpenTripPlanner/pull/8214) concerns graph inspection. The experimental control isolates routing cost. It does not change these interfaces.
* [#8322](https://github.com/opentripplanner/OpenTripPlanner/pull/8322) handles pathway escalators separately. [#7502](https://github.com/opentripplanner/OpenTripPlanner/issues/7502) concerns OSM plaza geometry. [#8153](https://github.com/opentripplanner/OpenTripPlanner/issues/8153) concerns transfer generation and preferences. These are distinct from this station access case.

See [NOTICE.md](NOTICE.md) for attribution, reuse terms and the status of the local experiments.
