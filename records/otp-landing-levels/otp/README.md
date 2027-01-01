# Restore GTFS elevator landing names and directions in OpenTripPlanner

At MBTA pathway `kencl-032`, the GTFS levels identify a move from **Platform** to **Lobby**. OpenTripPlanner builds a usable elevator, but the walking instruction loses both names and reports `UNKNOWN`. The [proposed change](patches/upstream.patch) returns **Platform → Lobby, UP** at the GTFS GraphQL field. Traversal remains 132 seconds with the tested defaults, including 90 seconds of boarding reserve.

This local review targets [OpenTripPlanner dev-2.x at 12772017](https://github.com/opentripplanner/OpenTripPlanner/commit/127720170ecc3486057053b4146a1c3be82bbdc0). It contains a two-file source diff, a [draft pull request](PULL_REQUEST.md), [reproduction instructions](METHOD.md) and [field evidence](evidence/). No issue or pull request has been submitted.

## Results on unmodified source data

A movement is a directed elevator pathway. A physical device can contribute several movements. The VBB station graph is limited to elevator links.

| Source | Movements | Known directions before | UP after | DOWN after | Still unknown | Travel times changed |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| MBTA | 498 | 0 | 249 | 249 | 0 | 0 |
| VBB | 1,552 | 0 | 776 | 776 | 0 | 0 |
| Edmonton Transit Service | 112 | 0 | 49 | 49 | 14 | 0 |
| **Total** | **2,162** | **0** | **1,074** | **1,074** | **14** | **0** |

All 14 remaining movements have equal level indices. Across these [three datasets](evidence/field.csv), available boarding and alighting fields increased from 62 to 4,324. The sample includes 54 untimed Edmonton movements. This fixes missing wayfinding data without changing the existing time estimate.

The three field datasets contributed 874 search requests per profile, including both directions and repeated searches under different filters. Of those, 682 returned a path. In both profiles the patch changed the sequence of elevator directions in 350 results. Of 584 elevator uses on returned paths, 540 gained a direction. It preserved reachability, links, vertices, elapsed milliseconds and routing cost in every request.

The [application request mapper](evidence/mapped/field.csv) uses the wheelchair default of 1.0 m/s. The [direct street request](evidence/field.csv) retains a walk speed of 1.33 m/s. [Switching profiles](evidence/profiles.csv) changes 568 Edmonton durations and six MBTA durations. The selected links in all three field datasets remain the same. The comparisons above always hold the profile fixed.

These are station-only tests. They make no claim about scheduled journeys, rider use, physical accessibility, equipment status or saved travel time.

## Review the change

[AddTransitEntitiesToGraph](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/graph_builder/module/AddTransitEntitiesToGraph.java#L264-L315) currently resolves landing levels through the regular-stop index. Generic pathway nodes, entrances and boarding areas are stored separately. The patch keeps the original hop calculation, then fills in any missing landing metadata from the mapped pathway endpoints. Existing numerical name fallback, explicit durations and public method signatures are preserved.

Two tests reproduce the empty labels before the change. All five tests in the affected class and [704 tests in 99 selected suites](evidence/adjacent.csv) passed after the change. The [wider application build](evidence/reactor.csv) reported **10,341 passed, 20 skipped, zero failures or errors**. The 704 tests are included in that total. This run used one Surefire fork in a temporary copy and the default test exclusions. Checkstyle reported zero violations across the 17-project build and Spotless accepted both changed files.

The Java replay uses the actual GTFS reader, import mapper, graph builder, street search and walking-step mapper. Its in-process query adds one test field to OTP’s GTFS GraphQL schema. The existing `step.feature` resolver and `ElevatorUse` fields then return the level numbers, names and vertical directions. See the application-mapped fields [before](evidence/mapped/before_api.csv) and [after](evidence/mapped/after_api.csv). No HTTP server is involved.

## Verify locally

With Python 3.12 and Git, run the offline check from this folder.

```sh
python3 -IB replay.py
```

This checks the manifest, both reversible diffs, raw table hashes, normalized test records, and a separate Python shortest-path calculation against the recorded Java output. Including synthetic and counterfactual controls, each of three builds has 3,741 directed elevator traversals and 1,012 search requests per profile. Only the three field datasets count toward the table above.

To rerun the Java code, use JDK 25, Maven 3.9 and the [pinned source archive](https://codeload.github.com/opentripplanner/OpenTripPlanner/tar.gz/127720170ecc3486057053b4146a1c3be82bbdc0). A Git checkout containing the [same commit](data/upstream.json) also works. The build runs in a temporary copy.

```sh
python3 -IB replay.py --source "$OTP_TAR_GZ" --mapped --adjacent
```

See [METHOD.md](METHOD.md) for full options, including cached offline builds, the optional validator and locally held datasets.

## Why route costs stay unchanged

GTFS level indices express relative order. A large gap does not establish a physical floor count. The [separate timing experiment](EXPERIMENT.md) demonstrates why this matters. In a synthetic station with a five-metre staircase, using the gap as a travel-time multiplier makes OTP’s application-mapped wheelchair search switch from a lift to stairs. A second control shows how walking speed affects that choice. The timing experiment is excluded from the proposed patch.

## Attribution

Data provided by the Massachusetts Department of Transportation (MassDOT). **Powered by VBB: [www.vbb.de](https://www.vbb.de/)**. Contains information licensed under the Open Government Licence – City of Edmonton. See [source terms and credits](NOTICE.md).

Tanmay Patil directed the work. OpenAI Codex produced the software, tests and writing. Independent human review is pending.
