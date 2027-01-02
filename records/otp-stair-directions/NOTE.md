# Verifying the stair instructions

**EXACT COMPUTATION (finite cases)** · These checks establish the recorded behavior for fixed inputs and two production builds. They do not establish general correctness or physical accessibility.

[Summary](README.md) · [Passenger responses](comparison/README.md) · [Isolated station links](isolated/ISOLATED.md) · [Credits and reuse](NOTICE.md)

## Quick replay

Extract [StairDirections.zip](https://github.com/TanmayPatil-1/math-research-records/raw/refs/heads/main/downloads/StairDirections.zip) and change into its `StairDirections` directory. Python 3.12 with the standard library is sufficient. The script checks digests, reconstructs the source changes and compares the build summaries. It extracts the two pinned reference kits to a temporary directory. It checks the response maps, the interactive comparison, the diagram and the station paths. The optional negative controls make changes in memory.

```sh
python3 -IB verify.py --negative --case enter-000300817015-walk
```

For a separate comparison across three feeds, set `LANDING` to the absolute path of the extracted [LandingLevels kit](https://raw.githubusercontent.com/TanmayPatil-1/math-research-records/23302956344a492f1f05a04c85185228cabe9a1c/downloads/LandingLevels.zip). The same folder is included in [TransitDesk](https://raw.githubusercontent.com/TanmayPatil-1/math-research-records/436a0605e9ba1dae71a7a1db88d1d2ba8f081369/downloads/TransitDesk.zip). The [link study](isolated/ISOLATED.md) specifies the selection and formulas.

```sh
python3 -IB verify.py --landing "$LANDING" --case grid--2-1
```

Each command uses saved observations and local checks. A digest match establishes byte agreement. The fresh procedures below execute the Java code again.

## Choose the patch

| Starting point | What to apply |
| --- | --- |
| [Pinned upstream source](https://github.com/opentripplanner/OpenTripPlanner/commit/127720170ecc3486057053b4146a1c3be82bbdc0), stair work only | [both.patch](patches/both.patch) |
| Same base with the [routing prerequisite](patches/mode.patch) already applied | [stair-feature.patch](patches/stair-feature.patch) |
| Same base with the three TransitChecks routing changes, with or without the two guide patches | [stair-feature.patch](patches/stair-feature.patch) |
| Clean pinned source, all four routing and directions changes and both guide patches | [all.patch](patches/all.patch) |

Use one row. The prerequisite passes GTFS `pathway_mode=2` to `PathwayEdge` even without a step count. This changes the serialized graph format from 302 to 303 on the pinned revision. Rebuild graphs from their inputs. Any rebase needs a check of the current serialization ID. The incremental directions patch adds no stored edge fields.

The two new production changes live in `StatesToStreetStepsMapper` and `VerticalTransportationResolver`.

1. A stair edge from a station pathway receives its own step. A sign keeps its text and `FOLLOW_SIGNS`. Without a sign, the step uses `CONTINUE`. A short continuation, an intervening connector or a simplification of a short turn sequence could previously obscure the length. The mapper protects the station stair from these merges.
2. For a directed station edge, a positive step count means up and a negative one means down. The reverse builder already reverses the sign. A zero or missing count produces `UNKNOWN`. The change leaves floor names absent. The existing street stair resolver still handles street edges.

The [source checker](checks/sources.py) reconstructs the original and revised bytes using full Git blob IDs, line offsets and hunk context. It compares the seven outputs of the two stair diffs with `both.patch`. For the combined build it also applies the pinned routing, help and manual changes in memory and compares the resulting 20 files with `all.patch`. The source inputs and test summaries for the prerequisite are in [StairMode.zip](inputs/StairMode.zip). The other prerequisites are in [TransitChecks.zip](inputs/TransitChecks.zip).

## One request to inspect

The [exact POST body](comparison/example/request.json) contains the [GraphQL selection](comparison/example/request.graphql) and the variables for gate 015. The [earlier response](comparison/example/before.json) and [revised response](comparison/example/after.json) preserve the two itineraries under `data.planConnection`. The files contain that object only, formatted for comparison. Inspect `edges[0].node.legs[0].steps`. The earlier array starts with an entrance and a 161 m pathway. The revised array separates the three stairs and gives each a `verticalDirection` of `UNKNOWN`.

```sh
python3 -IB comparison/one.py
```

This checks the four files against the saved API replies and the original query builder. On the pinned upstream source without any patch, both itineraries matched the earlier response for this specific request. With a built classpath, the same program can build a single graph, query the local `/otp/gtfs/v1` endpoint once and compare both returned itineraries. Use the build variables below. The script closes the local server on completion.

## Passenger comparison

Both builds share the same stair costs. We varied the directions code on two copies of a cropped network, one with its ordinary signs and one with labels for tracing individual links. A fresh graph was built for each of the four runs. The [request inventory](comparison/README.md#what-was-compared) contains overlapping controls, nearby starts, times and entrance coordinates. Counts describe test requests, not people.

The [passenger checker](comparison/compare.py) compares all requested fields outside the step list, including encoded geometry. It checks every labelled pathway against its directed endpoints and length, joins those links into a chain and matches the chain to the ordinary walk geometry. It checks the positions of stair instructions, their distances and the unchanged street steps. A matching trip or total distance alone would miss several errors.

* In `enter-000300817015-walk` the 161 m instruction becomes four walkways separated by three stair segments. The API preserves 117 seconds, cost 236 and trip `314853876`.
* In `grid--2-1` a wheelchair search already reports street stairs. The new detail is a separate 7 m station stair between 26 m and 35 m walkways. Its reverse counterpart also changes. These are the two changed wheelchair request keys.
* In `gate-chair` the prerequisite already selects three walkways. This control has no station stair to mark. At the same gate, `gate-walk` previously attached 7 m of stairs to the entrance instruction.

There were 186 changed requests per sign variant. The remaining 1,923 include 70 errors and 1,853 successes with unchanged replies. Across the first and second itineraries, the 396 new features represent 372 walking legs. The two sign variants repeat the same test. Do not add their counts as separate passenger effects.

### Deliberate errors

[negative.py](comparison/negative.py) checks each unaltered walk first, then changes one property at a time and requires rejection. The tests add 7,404 spurious flags, remove 792 flags, invent 792 directions, alter 792 lengths, move 792 positions, remove 396 signs and move 40 offsets while preserving the overall distance. Four more cases change walk duration, generalized cost, trip data and geometry. The files remain unchanged.

### Viewer check

The [viewer data](checks/viewer.py) include both returned itineraries for all 186 changes and the `gate-chair` control. The [diagram](StationWalk.svg) is generated from the first displayed request. Its [generator](checks/figure.py) verifies the segment order and labels. For an optional browser test, use an installed Playwright for Python and local Chromium. The test clicks through 374 itineraries, compares the displayed values, checks five examples at 12 screen widths and checks that no network requests were made.

```sh
python3 -IB checks/browser.py --chromium /usr/bin/chromium
```

## Rebuild with Java

Use a local Git checkout containing the pinned OTP revision. Set `OTP` to its absolute path and `JAVA_HOME` to JDK 25. We ran on Linux with Corretto 25, Maven 3.9.11, Python 3.12 and two effective Java processors. Maven may download dependencies on the first build. The local test trees were imported from the source archive into a Git repository with a different commit banner and the exact upstream tree below. Worktrees in the following commands give each build a clean report directory.

```sh
set -eu
K=$PWD
WORK=$(mktemp -d)
REV=127720170ecc3486057053b4146a1c3be82bbdc0
test "$(git -C "$OTP" rev-parse "$REV^{tree}")" = 91be9bb3d38139f6497eddfff994cd0d1ef34fb6
export PATH="$JAVA_HOME/bin:$PATH" TZ=UTC LANG=C.UTF-8
export JAVA_TOOL_OPTIONS="-XX:ActiveProcessorCount=2"
export MAVEN_OPTS="-Xmx2100m -Dfile.encoding=UTF-8 -Duser.timezone=UTC"
python3 -IB -m zipfile -e inputs/StairMode.zip "$WORK"
python3 -IB -m zipfile -e inputs/TransitChecks.zip "$WORK"
STAIRS="$WORK/StairMode"
TRANSIT="$WORK/TransitChecks"
for variant in regression focus base mode both all
do
  git -C "$OTP" worktree add --detach "$WORK/$variant" "$REV"
done
for variant in regression focus mode
do
  git -C "$WORK/$variant" apply "$K/patches/mode.patch"
done
git -C "$WORK/regression" apply --include='street/src/test/java/*' "$K/patches/stair-feature.patch"
git -C "$WORK/focus" apply "$K/patches/stair-feature.patch"
git -C "$WORK/both" apply "$K/patches/both.patch"
git -C "$WORK/all" apply "$K/patches/all.patch"
for variant in base mode both all
do
  python3 -IB checks/sources.py --stairs "$STAIRS" --transit "$TRANSIT" \
    --variant "$variant" --checkout "$WORK/$variant"
done
run_tests() {
  mvn -B -ntp -Dplugin.frontend.skip=true -Dps -Dcs "$@" test
}
```

### Regression and focused controls

Only the first build should fail. The [suite summary](evidence/test-only.csv) requires five assertion failures and one pass. The [step-count checker](checks/step_counts.py) reads their specific failure messages. A compilation error cannot reproduce those observations.

```sh
if (cd "$WORK/regression" && run_tests -pl street -am \
  -Dtest=PathwayStepsTest -Dsurefire.failIfNoSpecifiedTests=false)
then
  echo "Expected five failing assertions" >&2
  exit 1
fi
python3 -IB checks/junit.py "$WORK/regression" --compare evidence/test-only.csv
(cd "$WORK/focus" && run_tests -pl application -am \
  -Dtest=DefaultTransferSearchTest,StairPathwayTest,PathwayEdgeTest,StatesToStreetStepsMapperTest,VerticalTransportationResolverTest,PathwayStepsTest,AddTransitEntitiesToGraphTest,StreetLegMapperTest \
  -Dsurefire.failIfNoSpecifiedTests=false)
python3 -IB checks/junit.py "$WORK/focus" --compare evidence/related.csv
python3 -IB checks/step_counts.py \
  "$WORK/regression/street/target/surefire-reports" \
  "$WORK/focus/street/target/surefire-reports" evidence/step-counts.csv
```

### Complete application test sets

The application and its Maven prerequisites comprise 17 selected projects. The test command skips the frontend and style gates. For the combined run, we limited Maven itself to 1,360 MB of heap. Test JVMs kept the project's settings. Usual Maven test exclusions still apply. The [JUnit reader](checks/junit.py) checks each suite's XML counts against its test cases, then compares module and suite names and totals with the archived CSV. It omits machine details and timings.

| Source selection | Pass | Skip | Failure | Error |
| --- | ---: | ---: | ---: | ---: |
| Cost prerequisite, recorded in StairMode | 10,343 | 20 | 0 | 0 |
| [Both stair changes](evidence/reactor.csv) | 10,349 | 20 | 0 | 0 |
| [All six changes](evidence/combined.csv) | 10,362 | 20 | 0 | 0 |

Each comparison adds precisely the six `PathwayStepsTest` cases to the corresponding earlier build. The focused [100-test run](evidence/related.csv) overlaps these suites.

```sh
for variant in mode both all
do
  (cd "$WORK/$variant" && run_tests -pl application -am)
  python3 -IB checks/classpath.py "$WORK/$variant" "$WORK/cp-$variant"
done
python3 -IB checks/junit.py "$WORK/mode" --compare "$STAIRS/tests/reactor.csv"
python3 -IB checks/junit.py "$WORK/both" --compare evidence/reactor.csv
python3 -IB checks/junit.py "$WORK/all" --compare evidence/combined.csv
python3 -IB "$TRANSIT/checks/defaults.py" --jdk "$JAVA_HOME" --classpath-file "$WORK/cp-all"
```

### Check the original source

To repeat the extra one-request control on the unmodified upstream source, build a production classpath from the base tree. The original and cost-only versions returned identical `planConnection` objects for the gate 015 walking example. The complete S5 comparison uses the cost-only baseline, since the routing change can affect other journeys.

```sh
(cd "$WORK/base" && run_tests -pl application -am \
  -Dtest=DefaultTransferSearchTest -Dsurefire.failIfNoSpecifiedTests=false)
python3 -IB checks/classpath.py "$WORK/base" "$WORK/cp-base"
python3 -IB comparison/one.py --jdk "$JAVA_HOME" --classpath-file "$WORK/cp-base" --expect before
```

### Fresh planner and isolated directions

The [classpath helper](checks/classpath.py) drops test classes from the production classpath derived from Surefire's `DefaultTransferSearchTest` report. Keep the build trees and dependencies in place. The passenger replay starts four servers on loopback in sequence. The separate isolated probe uses two Java processes. Provide the `LANDING` path described above for that probe. Fresh comparisons use the routing-only and two-stair-change builds to isolate the directions change.

```sh
python3 -IB comparison/one.py --jdk "$JAVA_HOME" --classpath-file "$WORK/cp-mode" --expect before
python3 -IB comparison/one.py --jdk "$JAVA_HOME" --classpath-file "$WORK/cp-both" --expect after
python3 -IB comparison/compare.py --stairs "$STAIRS" --jdk "$JAVA_HOME" \
  --before-cp-file "$WORK/cp-mode" --after-cp-file "$WORK/cp-both"
python3 -IB isolated/isolated.py --landing "$LANDING" --jdk "$JAVA_HOME" \
  --before-cp-file "$WORK/cp-mode" --after-cp-file "$WORK/cp-both"
```

### Compare the integrated builds

To repeat the two experiments with the earlier TransitChecks changes also in place, build the five-change version in an extra clean worktree. Compare it with the `all` version from above. The checks require agreement with the same recorded outputs for the fields and fixtures used here.

```sh
git -C "$OTP" worktree add --detach "$WORK/desk" "$REV"
for name in integrated accessibility-guide slope-help
do
  git -C "$WORK/desk" apply "$TRANSIT/patches/$name.patch"
done
python3 -IB "$TRANSIT/checks/help_patch.py" --checkout "$WORK/desk" --with-routing
(cd "$WORK/desk" && run_tests -pl application -am)
python3 -IB checks/junit.py "$WORK/desk" --compare "$TRANSIT/evidence/complete-stack.csv"
python3 -IB checks/classpath.py "$WORK/desk" "$WORK/cp-desk"
python3 -IB comparison/compare.py --stairs "$STAIRS" --jdk "$JAVA_HOME" \
  --before-cp-file "$WORK/cp-desk" --after-cp-file "$WORK/cp-all"
python3 -IB isolated/isolated.py --landing "$LANDING" --jdk "$JAVA_HOME" \
  --before-cp-file "$WORK/cp-desk" --after-cp-file "$WORK/cp-all"
```

## Interpretation

These checks exercise a machine-readable instruction in one API. Rendering, speech, localization and navigation in a real client are separate questions. A vertical direction can remain unknown. A standard step list can still omit other barriers. Artificial sign text helps verify the link sequence and is never claimed as an operator’s instruction. The 240 stair links with a displayed distance of 0.00 m in the isolated study illustrate another limit of the data. They are included in that test. The S5 viewer shows the positive distances of its station fixture.

Tanmay Patil directed this work. OpenAI Codex produced the code, tests, analysis and writing. Independent human review is pending. [Sources, licenses and modifications](NOTICE.md)
