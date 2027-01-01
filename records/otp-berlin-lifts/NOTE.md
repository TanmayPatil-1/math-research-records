# Reproduce the Berlin lift-closure study

## Quick review

From the extracted folder, use Python 3.12 with the standard library, including LZMA.

```sh
python3 -IB verify.py
```

The outer manifest covers all payload files. The offline replay checks the filtered map and timetable inputs, recomputes every template list with an independent Python implementation given the recorded Java street searches, tests first-open selection, and checks closure effects against the passenger responses. It also checks the recorded test counts and the exact data in [Viewer.html](Viewer.html). Open that file locally in a current browser. It needs no server or account.

| Question | Where to look |
|---|---|
| Why did the original transfer disappear? | [Before](evidence/before/templates.csv) and [after](evidence/after/templates.csv), `wheelchair,6,16`. The new route uses mask 33, i.e. PA6 and PA1. |
| Which lift did the walk use? | [Ordered edges](evidence/after/crossing.tsv) and the [GraphQL check](checks/journeys.py) cross-reference the OSM coordinates. |
| Is there a service-day example? | [RE3 → S9](service/README.md), [trace and reproduction](service/VERIFICATION.md) |
| What does Lean prove? | [Assumptions and limits](REVIEW.md), [proof](proof/Coverage.lean), [kernel output](proof/checked.txt) |
| What changed upstream? | This is a [proposed local diff](patches/closures.patch) against [12772017](https://github.com/opentripplanner/OpenTripPlanner/commit/127720170ecc3486057053b4146a1c3be82bbdc0). |

## Fresh Java run

Tested on Linux with Amazon Corretto JDK 25, Maven 3.9.11 and Python 3.12. Start in the packet root. Set `OTP` to an existing Git checkout containing the pinned commit, `JAVA_HOME` to the complete JDK and `D` to a **new absolute directory outside the packet**. Maven needs its normal dependencies and build tools. Use `-o` with a populated local repository. The local builds here used the pinned source archive reimported into Git and checked the entire tree ID. Its generated banner commit differs from the upstream commit.

```bash
set -eu
P=$PWD
REV=127720170ecc3486057053b4146a1c3be82bbdc0
test "$(git -C "$OTP" rev-parse "$REV^{tree}")" = 91be9bb3d38139f6497eddfff994cd0d1ef34fb6
mkdir "$D"
export PATH="$JAVA_HOME/bin:$PATH" TZ=UTC
for tree in before red after; do
  git clone -q --local --no-checkout "$OTP" "$D/$tree"
  git -C "$D/$tree" checkout -q --detach "$REV"
done
git -C "$D/red" apply --include='*Test.java' "$P/patches/closures.patch"
git -C "$D/after" apply "$P/patches/closures.patch"
tests='org.opentripplanner.transit.transfer.**,org.opentripplanner.transfer.**,org.opentripplanner.updater.elevator.**,org.opentripplanner.transit.elevatorstatus.**,TransferProfilesConfigMapperTest,TransferConfigurationDocTest,RegularTransitTransferGeneratorTest,PatternConsideringNearbyStopFinderTest'
for tree in before after; do
  (cd "$D/$tree" && mvn -B -ntp -Dplugin.frontend.skip=true -Dps -Dcs \
    -pl application -am test "-Dtest=$tests" -Dsurefire.failIfNoSpecifiedTests=false)
  python3 -IB checks/classpath.py "$D/$tree" "$D/$tree.cp"
done
```

Run the test-only control separately. Failure is expected. A build problem by itself does not reproduce the result. Match the named failures in [results.json](evidence/tests/results.json).

```bash
(cd "$D/red" && mvn -B -ntp -Dplugin.frontend.skip=true -Dps -Dcs \
  -pl application -am test -Dtest=DefaultRegularTransferGeneratorAlternativesTest \
  -Dsurefire.failIfNoSpecifiedTests=false) || echo "Inspect the expected seven failures below"
python3 -IB checks/junit.py "$D/red" --compare evidence/tests/test-only.csv
```

That class has 20 original and nine added tests. The control failed seven of 29 and the patch passed all 29. The selected runs reported 506 and 515 executions. The selector also ran nested cases of `DefaultTransferSearchTest` separately. Its three reports share a filename. We report **497 and 506** from the final 49 suite XML files, avoiding nine repeated counts on each side.

For the broad run, repeat on a fresh patched tree with `mvn -B -ntp -Dplugin.frontend.skip=true -Dps -Dcs -pl application -am test`. Use `python3 -IB checks/junit.py TREE --compare evidence/tests/reactor.csv` to compare every suite. The 17 Maven projects yielded 1,456 final XML reports with 10,348 passed, 20 skipped and no failures or errors. The build uses upstream test exclusions and skips the frontend and style tasks. It does not represent the entire hosted CI matrix. The selected tests overlap the broad run.

## Fresh graph, matrix and API comparisons

```bash
common=(--java "$JAVA_HOME/bin/java" --before-cp "$(cat "$D/before.cp")" --after-cp "$(cat "$D/after.cp")")
python3 -IB checks/engine.py  "${common[@]}" --out "$D/street"
python3 -IB checks/outages.py "${common[@]}" --out "$D/api"
python3 -IB verify.py --matrix "$D/street" --outages "$D/api"
```

[Matrix.java](checks/Matrix.java) loads both serialized graphs in separate runs. For each profile, origin and facility mask it runs a fresh search, then checks every other platform against OTP’s own open-template lookup. [model.py](checks/model.py) independently enumerates closure subsets, reconstructs both builds’ ordered candidates and recomputes the [totals](evidence/counts.json). The fresh reference is internal to OTP. It is not an independent shortest-path oracle.

[The API runner](checks/outages.py) uses a loopback SIRI-FM feed, the [query](fixture/plan.graphql) and a two-trip timetable. It waits for two delivered polls and matching writer counts before querying both profiles in each of 11 states. The retained JSON contains request variables and complete response objects with normalized key ordering. The initial and restored results agree. The miniature returns `NO_TRANSIT_CONNECTION` when no route remains. The wider [service-day study](service/README.md) uses additional service and may return a different error or a much later detour. For a fresh service-day replay use [its instructions](service/VERIFICATION.md) with `BEFORE_FILE="$D/before.cp"` and `AFTER_FILE="$D/after.cp"`.

### Reading the files

- The two `matrix.csv.xz` files have columns `profile,from,to,mask,stored,fresh,sameEdges`. A path is `usedMask/seconds/c1/stairEdges/escalatorEdges/unnamedElevatorHops`. A dash denotes absence. `c1` is OTP’s cost criterion. `sameEdges` is one when both are absent or the ordered Java edge lists agree. In the patched run 72,352 cases have a matching route and 20,832 have no route on both sides.
- Bits 0–7 represent `F.PA1` through `F.PA6`, `F.A 9` and `F.A 10` in order. Mask 24 closes PA4 and PA5. A path is open when the bitwise intersection is empty. The actual first-open order is in `templates.csv`, starting at rank 0.
- The `crossing.tsv` files contain platform 6 → 16 only. Coordinates are degrees times ten million. A single lift ride can have several hop edges. The viewer uses endpoint coordinates for a plan view. It does not show all intermediate geometry.
- The optional [Lean replay](proof/replay.py) recompiles the proof in a temporary directory, checks the recorded axioms and invokes `leanchecker --fresh`. With Lean 4.34.1 installed, run `python3 -IB verify.py --lean`.

## Inputs and validator

[Project the sources](checks/project.py) with `python3 -IB checks/project.py --vbb "$VBB_ZIP"`. This checks each uncompressed GTFS file byte for byte against the pinned input. Add `--osm-dir DIR` for both retained original responses described in [the source note](NOTICE.md). Without them the included derivative regenerates the PBF exactly. The projections use Monday service and date exceptions. The small connection uses two adjacent calls on each of two trips. The platform fixture uses a three-call segment of one through trip per platform, preferring the example trips, an accessible vehicle flag and proximity to 09:00. These are deliberately clipped test schedules.

[Recorded validator results](evidence/validator.json) show no system or feed errors. The small and platform schedules have six and sixteen warnings respectively. They lack recommended files, retain exception-only services and use extended VBB route types 100 and 109. Long service gaps are reported as information. These warnings matter when interpreting a projection. For MobilityData GTFS Validator 9.0.1, set `VALIDATOR` to the pinned JAR and run the following commands.

```bash
for feed in connection platforms; do
  java -jar "$VALIDATOR" -svu -c DE -d 2026-12-28 \
    -i "$P/fixture/$feed.gtfs.zip" -o "$D/reports/$feed"
done
python3 -IB checks/feeds.py --reports "$D/reports"
```
