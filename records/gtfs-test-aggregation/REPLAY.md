# Replaying the test gap

## Verify the saved runs in seconds

From `records/gtfs-test-aggregation`, use Git and Python 3.12 or later with the standard library.

```sh
shasum -a 256 -c SHA256SUMS
python3 -IB verify.py
python3 -IB test_controls.py
```

The verifier checks the seven Git blobs in [master.csv](evidence/master.csv), applies the two changes to a temporary tree and checks the exact changed lines. For each of [runs.zip](evidence/runs.zip) and [replay.zip](evidence/replay.zip) it compares Gradle's component choices, executed tasks, statuses and method outcomes with 11 JUnit XML files, three aggregate HTML summaries and one failing class page. The direct XML determines the expected set. Repeated method names in other packages are counted with multiplicity. The final table must exactly match [methods.csv](evidence/methods.csv).

`test_controls.py` changes one item at a time in temporary records. It must reject 12 edits spanning statuses, component selection, the failure marker, test identity, aggregate counts and the guard log. No Gradle installation or network is needed for these record checks. They do not rebuild the validator.

The saved ZIPs are evidence excerpts. They include complete Gradle task and test logs with the workspace root generalized and JVM option banners removed. HTML indexes and the failure page are stored for assertions. Their other links and styles depend on the entire generated report. A new replay below keeps complete browsable reports under its output directory.

## Two tests, no project download

Use JDK 17 and [Gradle 8.14.3](https://services.gradle.org/distributions/gradle-8.14.3-bin.zip) on PATH. The distribution's SHA-256 is `bd71102213493060956ec229d946beee57158dbd89d0e62b91bca0fa2c5f3531`. The example uses only the included JUnit 4 and Hamcrest libraries. All commands below accept `--gradle /absolute/path/to/gradle`. Choose unused output directories.

```sh
python3 -IB mini.py --out tiny
python3 -IB check_guard.py --out guard
```

`mini.py` runs each arm in its own temporary checkout. In the first arm only the control is observed and the build returns 0 even though the other test would fail. Assigning a distinct group or removing the empty project causes both tests to run, one to fail and Gradle to return 1. The repaired build without the marker passes both. The driver succeeds only after all four outcomes and aggregate reports agree.

`check_guard.py` uses the [standalone guard](check-aggregation.gradle). The three projects above must flag the original substitution and accept both fixes. A build lacking the aggregation plugin and a build with no direct project requests must each stop with a specific explanation. See [recorded results](evidence/guard.json). [Before](evidence/guard-before.log) and [after](evidence/guard-after.log) logs on the real source show 19 and 18 direct requests, respectively. The original graph contains one extra request for the empty project.

[Original](evidence/plan-before.txt), [direct](evidence/plan-direct.txt) and [fixed](evidence/plan-after.txt) task plans contain the task and status lines from the three dry runs described in [the draft](PR.md). Gradle labels every task in a dry run SKIPPED. The presence of the task name is the signal. Actual execution counts come from the separate logged experiments.

## Full validator rebuild

The actual comparison used Corretto 17.0.21.1.2, Gradle 8.14.3 on Linux, Git, Python 3.12 and Xvfb. The GUI tests require a display. Download the [pinned GitHub archive](https://codeload.github.com/MobilityData/gtfs-validator/tar.gz/037da041e995dd27fff6851a74a964bd205cc610) as `source.tar.gz`. Its SHA-256 must be `83cfe03162f72423db2b11f526d3b98c4e10f32a57d0ae54cc3c838ca1948337`. Provide a fresh output path without spaces and installed dependencies on PATH.

```sh
xvfb-run -a python3 -IB replay.py --source source.tar.gz --out replay
python3 -IB verify.py --results replay/runs.zip
```

Omit `xvfb-run -a` on a desktop. The default uses Gradle offline. If a dependency cache is unavailable, add `--resolve` to the first command to allow normal public plugin and library resolution. Neither command signs, publishes or deploys anything. Replays take several minutes. We used one Gradle worker and two visible processors.

The script initializes local Git metadata for the version plugin, fixes the version and checks seven build files plus the complete original currency test. To prevent unrelated download failures, it first applies [a loopback HTTP test fixture](upstream/2294.patch) from [PR #2294](https://github.com/MobilityData/gtfs-validator/pull/2294) by davidgamez at `0c5ee8ac2ea9844eaf788ffa2eb67da02369f5b1`. The original `GtfsInputTest` URL success cases failed to connect in our environment. The fixture stays identical across arms.

1. Insert `org.junit.Assert.fail("LOCAL_AGGREGATE_SENTINEL");` in `CurrencyAmountSchemaTest.testValidCurrencyUSD`. Run `testAggregateTestReport --continue`. Expect exit 0.
2. Run `:processor:tests:test --continue`. Expect exit 1. Save direct JUnit XML. Use [selection.gradle](selection.gradle) to read the aggregate resolution graph.
3. Apply only [the one-line fix](patches/restore-processor-tests.patch). Rerun the aggregate with the selection task. Expect exit 1. The marker must appear in the generated HTML.
4. Restore the exact original Java bytes and apply the separate workflow edit. Rerun the aggregate and expect exit 0. No workflow is executed.

Each aggregate begins without a report at either candidate path. The script requires a fresh `build/reports/tests/test/aggregated-results/index.html`, checks the wrong path is absent and moves the full report out of the way. See `replay/logs/original-report`, `caught-report` and `final-report`.

## Limits

This isolates the pinned build configuration. Gradle's toolchain, plugin versions and logger format can change. Other projects with the same leaf names can use distinct identities and work correctly. A passing direct graph check does not prove end-to-end test coverage. The workflow patch addresses the observed path and the ordinary test-failure case. Configuration or compilation failures may prevent any report from being generated.
