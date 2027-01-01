# Include the processor schema tests in the aggregate Gradle run

_Proposed change for review. The experiment used a disposable checkout._

## Proposed change

Remove the unused root-level `include 'tests'` from `settings.gradle`. Keep `:processor:tests` and `:processor:notices:tests`.

At [037da04](https://github.com/MobilityData/gtfs-validator/commit/037da041e995dd27fff6851a74a964bd205cc610), the aggregate's direct dependency on `:processor:tests` resolves to `:tests`. Both have the same group, name and version. The top-level project has no source directory. As a result the aggregate omits all 62 schema tests in the processor module.

## How to reproduce

On the pinned source with JDK 17 and Gradle 8.14.3, compare the two task plans.

```sh
./gradlew testAggregateTestReport --dry-run
./gradlew :processor:tests:test --dry-run
```

Look for the exact task `:processor:tests:test`. In the original aggregate it is absent. After deleting that one include, it appears. The other `:processor:notices:tests:test` remains present.

The controlled experiment temporarily made `CurrencyAmountSchemaTest.testValidCurrencyUSD` fail. The original aggregate exited 0 on 1,293 tests. Direct execution of `:processor:tests:test` exited 1 with one failure among 62. With the one-line change the aggregate exited 1 with the same failing method among 1,355. Restoring the test made all 1,355 pass. The replay used a fresh extraction and compared the full method delta to the module's JUnit XML. Both runs used davidgamez's [#2294](https://github.com/MobilityData/gtfs-validator/pull/2294) test-only HTTP fixture to isolate two network-dependent tests. The local failure and fixture are excluded from the change.

## Separate workflow observation

A fresh failed aggregate with `--continue` generated `build/reports/tests/test/aggregated-results/index.html`. Both failure-upload steps target `unit-test` in place of `test`. A separate patch updates the paths and adds `--continue` to the Docker aggregate. This preserves the nonzero exit code for failed tests. I verified local report generation only.

Tanmay Patil directed this work. OpenAI Codex produced the code, tests, analysis, proofs and writing. Upstream code and tests remain the work of MobilityData and its contributors.
