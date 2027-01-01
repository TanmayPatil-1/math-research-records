# Reproduce the stair result

## Why the route changes

The [published station input](field/inputs/s5.zip) identifies `139053` as a staircase by `pathway_mode=2`. Its count is blank. [GTFS](https://github.com/MobilityData/gtfs/blob/68a4380eff479acf29f8feaa48eb002706f1868c/gtfs/spec/en/reference.md#L752-L780) recommends a stair count. It does not require one for identifying the mode. The usual accessibility penalty applies already. The additional wheelchair stair multiplier depends on a nonzero count. The upstream [signed-count fix](https://github.com/opentripplanner/OpenTripPlanner/pull/8027) addresses negative counts and leaves zero outside the predicate.

Before the [local change](patches/mode.patch), this five-second link costs 250. The next walkway costs 50. The longer three-walkway path costs 322. Both approaches add two units for connectors in the passenger request. After the change, the stair link costs 25,000 under the same request. The **time of the link stays five seconds**. A different route wins because of cost. Its 161-second duration determines which train can be boarded.

The builder now conveys the stair mode to `PathwayEdge` in both directions. The edge recognizes that mode or a nonzero signed count. The public factory with the old signature retains its behavior. Walking and walking a bicycle retain their count-based costs. Time still uses explicit time, distance, then an actual count. No step is invented when all are absent, so a zero-duration edge with minimum weight can persist. The change affects `isStairs()`, including graph inspection. It does not supply a new instruction, ban stairs or guarantee a usable route.

**Graph compatibility.** A stored boolean changes the edge representation. The patch advances the graph serialization ID from 302 to 303 for this revision. Reserve the next unused ID if rebasing, coordinate any concurrent serialization changes and rebuild graphs. Never reuse pre-patch graphs in this comparison.

## Source correction

The [first archive](https://github.com/TanmayPatil-1/math-research-records/commit/2dfa703309a078513ca9a5b6a18d241deae82397) pinned an elevator experiment’s copy of `AddTransitEntitiesToGraph.java` in the optional field replay. Its source check would reject the unmodified revision. This edition corrects the [field pins](field/inputs/sources.json) and [control script](field/control.py). The patch, its original sources and the passenger results are unchanged. The [outer verifier](verify.py) now regenerates both experimental controls from those original sources and checks the hashes even without a checkout. To verify all ten upstream source files against your copy, run `python3 -IB field/replay.py --source "$OTP"` from this folder.

## Offline replay

From the extracted folder, run `python3 -IB verify.py` with Python 3.12 and the standard library. This reads bundled files only. It checks file hashes, [reconstructs the patch](tests/reconstruct.py) in memory, compares the two production classes with the [isolated control](tests/candidate.json), checks recorded suite counts and runs the following independent steps.

| Evidence | Command |
| --- | --- |
| Station alternatives, timetable, 4,191 saved primary responses and controls | `python3 -IB field/replay.py` |
| Two builds, two graph variants, 441 fine-grid points each | `python3 -IB field/nearby.py` |
| Eleven checks of the replay | `python3 -IB field/test_replay.py` |
| Stock 2.10.0 vs unmodified development, 1,389 pairs | `python3 -IB release/replay.py verify` |

The normal and traced graphs differ only in sign text carrying pathway IDs. The fresh build below sends 1,389 ordinary requests, 12 traced controls and 441 requests on each graph for a total of **2,283 per build**. The offline and release checks overlap with these requests. Do not add the totals as independent journeys. The [regional reproduction](field/METHOD.md) uses additional, separately held schedules. See the [release guide](release/VERIFICATION.md) to repeat the stock build.

## Build the actual patch

Tested on Linux with Corretto 25, Maven 3.9.11 and Python 3.12. Start in the packet root. Set `OTP` to an existing trusted OpenTripPlanner Git checkout with the [pinned revision](https://github.com/opentripplanner/OpenTripPlanner/commit/127720170ecc3486057053b4146a1c3be82bbdc0), `JAVA_HOME` to JDK 25, and use a fresh temporary directory. Maven may need network access for dependencies. The source tree digest is the upstream Git tree. A build from the exported tree can display a different local commit banner.

```sh
set -eu
KIT=$PWD
WORK=$(mktemp -d)
REV=127720170ecc3486057053b4146a1c3be82bbdc0
test "$(git -C "$OTP" rev-parse "$REV^{tree}")" = 91be9bb3d38139f6497eddfff994cd0d1ef34fb6
for arm in original patched regression
do
  git -C "$OTP" worktree add --detach "$WORK/src-$arm" "$REV"
done
git -C "$WORK/src-patched" apply --check "$KIT/patches/mode.patch"
git -C "$WORK/src-patched" apply "$KIT/patches/mode.patch"
git -C "$WORK/src-regression" apply --include='*Test.java' "$KIT/patches/mode.patch"
```

Run the regression control separately. Three assertion failures are expected. A dependency or compilation error cannot establish the result. The [recorded cases](tests/results.json) check the missing count with explicit time, distance only and no timing fields.

```sh
(cd "$WORK/src-regression" &&
  mvn -B -ntp -Dplugin.frontend.skip=true -Dps -Dcs -pl application -am test \
   -Dtest=StairPathwayTest,AddTransitEntitiesToGraphTest,PathwayEdgeTest \
   -Dsurefire.failIfNoSpecifiedTests=false) || echo "Inspect the reported failures"
python3 -IB tests/junit.py "$WORK/src-regression" --compare tests/test-only.csv
```

For the full run, build the unmodified and patched trees individually. The selected reactor includes the application and its Maven prerequisites, 17 projects. The run skips the frontend and style checks and uses the project's default test exclusions. [Patched results](tests/reactor.csv) include all four new regression tests. The [54 focused passes](tests/related.csv) were a separate run and overlap these tests. Suite membership and skips can vary by environment.

```sh
for arm in original patched
do
  (cd "$WORK/src-$arm" &&
    mvn -B -ntp -Dplugin.frontend.skip=true -Dps -Dcs -pl application -am test)
  python3 -IB tests/classpath.py "$WORK/src-$arm" "$WORK/cp-$arm"
done
python3 -IB tests/junit.py "$WORK/src-patched" --compare tests/reactor.csv
```

For a smaller run in fresh trees, add `-Dtest=StairPathwayTest,AddTransitEntitiesToGraphTest,PathwayEdgeTest,PathwayMapperTest,PathwayTest,PathwayEscalatorEdgeTest,DefaultTransferSearchTest -Dsurefire.failIfNoSpecifiedTests=false` to each build. Use `tests/related.csv` for the patched comparison. The classpath helper reads the local Surefire report for `DefaultTransferSearchTest` and excludes test class directories.

## Replay through both servers

The harness builds new local graphs and starts each server on a temporary loopback port. Keep all output directories outside the packet. The comparison reads complete JSON responses and normalizes object key order and whitespace. The regular builds reproduced all saved S5 responses in this check. The [original](tests/regular-original.json) and [patched](tests/regular-patched.json) receipts contain the response counts and digests. The optional trace files and diagnostics stay in your temporary directory.

```sh
for arm in original patched
do
  python3 -IB tests/native.py --jdk "$JAVA_HOME" \
    --classpath-file "$WORK/cp-$arm" --variant "$arm" --out "$WORK/$arm"
done
python3 -IB verify.py --fresh "$WORK"
```

## Credit and reuse

Tanmay Patil directed the work. OpenAI Codex prepared the modifications and verification. Independent review is pending. The [original files](patches/base.zip), [source changes](patches/mode.patch) and regression tests follow OpenTripPlanner's [notice](field/licenses/OpenTripPlanner.txt) and [LGPL version 3 or later](field/licenses/COPYING.LESSER), with [GPL terms](field/licenses/COPYING) and [additional notices](field/licenses/Apache-2.0). See the [file hashes](patches/sources.json) and [full data credits](field/NOTICE.md).

**Powered by VBB: [www.vbb.de](https://www.vbb.de/)** · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Map © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright), [ODbL 1.0](field/licenses/ODbL-1.0.txt).
