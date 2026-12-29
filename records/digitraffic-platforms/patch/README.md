# Preserve assigned platforms in GTFS Realtime updates

**Proposed source change · tested locally · modified 29 December 2026**

The [original FeedMessageService.java](https://github.com/tmfg/digitraffic-rail/blob/241312b28b89f7107ad73fe196d0404cc1e6fde1/AvoinDataUpdater/src/main/java/fi/livi/rata/avoindata/updater/service/gtfs/realtime/FeedMessageService.java#L247-L298) can discard the platform even after it has created an update with `stop_time_properties.assigned_stop_id`. These changes apply to [tmfg/digitraffic-rail at 241312b2](https://github.com/tmfg/digitraffic-rail/tree/241312b28b89f7107ad73fe196d0404cc1e6fde1). There is no claim of a merge or deployment.

[Production diff](production.patch) · [JUnit tests](regression.patch) · [Maven results](results.txt) · [Generated cases](PlatformMatrix.java) · [Comparison output](matrix.txt)

## Two failure modes

| Input using the existing train builder | Original output | Proposed output |
|---|---|---|
| A leaves one minute early with changed platform `A_2`. | Mirroring the departure as an arrival rebuilds the update from the default value of the omitted `stop_id`. The platform disappears and an empty direct ID is emitted. | `toBuilder()` retains the assignment. Both event delays are −60 seconds and the direct ID remains absent. |
| A departs two minutes late and both events at B have the same delay. B changes to `B_3`. | The delay comparison drops B entirely. | B remains in the data with `assigned_stop_id = B_3` and both delays at +120 seconds. |

There is an important third test. If B has only an arrival and the same delay as A, keeping its assignment must still allow a return to zero delay at C to be reported. B has no departure to use as the next comparison point. The proposed change preserves the previous timing reference when adding an update solely for its assignment. Two ordinary controls check the first departure and redundant delay suppression.

The change works on updates the generator already creates. It leaves eligibility, missing estimates, stop ID creation, trip lookup and the static timetable untouched. It does not establish that the platform assigned to a given train actually exists in the corresponding static feed.

## Reproduce the focused tests

Use Git, JDK 25, Maven and Node.js. This run used Amazon Corretto 25.0.5.1, Maven 3.9.11 and Node 24.22.3 on Linux. Run the following from **this patch directory** using a new working directory. Maven's initialization step runs the project's Node script for `lib/digitraffic-common-java` at `2646a08d4416000ded06a91b2b4656f333bbd346`. Allow access to the project's public dependencies on a first build. The focused test mocks the trip repository and needs no database.

```sh
PATCH_DIR="$PWD"
WORK="$(mktemp -d)"
git clone https://github.com/tmfg/digitraffic-rail.git "$WORK/rail"
cd "$WORK/rail"
git switch --detach 241312b28b89f7107ad73fe196d0404cc1e6fde1
git apply --check "$PATCH_DIR/regression.patch" "$PATCH_DIR/production.patch"
git apply "$PATCH_DIR/regression.patch"
mvn -pl AvoinDataUpdater -am -Ddependency-check.skip=true \
  -Dtest=FeedMessageServicePlatformTest -Dsurefire.failIfNoSpecifiedTests=false test
```

Expect **5 tests, 3 failures, 0 errors**. Check the names in [results.txt](results.txt). A dependency error or a missing test is not a reproduction. In the same shell, apply the change and run the test again.

```sh
git apply "$PATCH_DIR/production.patch"
mvn -pl AvoinDataUpdater -am -Ddependency-check.skip=true \
  -Dtest=FeedMessageServicePlatformTest -Dsurefire.failIfNoSpecifiedTests=false test
python3 -IB "$PATCH_DIR/matrix.py" "$PWD"
```

Expect **5 tests, 0 failures**. The Python script reads the test classpath from the local Maven Surefire XML. Run it on a trusted checkout with JDK 25 on the path. It compiles the original class from Git and the patched file separately and runs both against the same [matrix](PlatformMatrix.java). An isolated replay using cached dependencies reproduced the failure, the passing run and the [exact comparison output](matrix.txt).

## What the generated comparison measures

The harness constructs a three-stop trip A–B–C with 27 combinations of delays (−1, 0 or +2 minutes per stop), five middle-stop profiles (both times, arrival only, departure only, skipped or no estimates) and 27 combinations of ordinary, changed or unknown platform flags. It serializes each feed with the production class, parses the bytes, and checks the stop updates against the ordinary version of the same timing case. The expectation is that eligible assignments survive, ordinary rows keep their timing and sequences stay ordered. An unknown track follows the generator's existing `_0` convention.

| Measured cases | Original | Proposed |
|---|---:|---:|
| Cases evaluated | 3,645 | 3,645 |
| First assignment lost when early | 810 | 0 |
| Expected stop update omitted | 1,188 | 0 |
| Failed either check or another matrix assertion | 1,734 | 0 |
| Existing control timing changed within the matrix | 0 | 0 |

The categories overlap in 264 original cases. The 135 all-ordinary controls have the same digest over length-prefixed serialized stop updates before and after. This excludes the generated feed header timestamp. These are synthetic cases, with no estimate of real-world incident frequency. The harness relies on the original timing behavior as its baseline, so it cannot validate that behavior in general.

## Wider regression run

All five new tests and 23 existing feed-message tests passed. That group is included in a separate run of **95 tests across 12 GTFS service classes**, with zero failures, errors or skips. The complete upstream suite was outside scope.

The broader run requires a **fresh disposable MySQL 8.4.11 test database**. Follow the [pinned upstream CI database setup](https://github.com/tmfg/digitraffic-rail/blob/241312b28b89f7107ad73fe196d0404cc1e6fde1/.github/workflows/build.yml) in an isolated environment. It changes global server settings. Never use a shared database. With the patched checkout and test database ready, run the following.

```sh
TESTS='FeedMessageServicePlatformTest,FeedMessageServiceTrainUpdateTest,FeedMessageServiceVehicleLocationTest,GTFSDtoServiceTest,GTFSServiceTest,GTFSShapeServiceTest,GTFSWritingServiceDeleteOldZipsTest,GtfsCachingTest,InfraApiPlatformServiceTest,RealtimeFeedCleanupServiceTest,TrakediaRouteServiceTest,GtfsRunMetricsTest'
mvn -pl AvoinDataUpdater -am -Ddependency-check.skip=true \
  -Dtest="$TESTS" -Dsurefire.failIfNoSpecifiedTests=false test
```

## License and provenance

Original work © the digitraffic-rail contributors. Modified 29 December 2026 for this proposal. The distribution of the two diffs, the additional Java comparison and its runner is licensed under the [European Union Public Licence v. 1.2](LICENSE.txt) (EUPL-1.2). The diffs include their complete modifications in source form. [Upstream source and license](https://github.com/tmfg/digitraffic-rail/tree/241312b28b89f7107ad73fe196d0404cc1e6fde1).

Tanmay Patil directed the investigation. OpenAI Codex wrote the patch, tests, comparison and documentation and ran the checks. This is a third-party proposal.
