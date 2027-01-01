# A green build missed 62 schema tests

**MobilityData’s GTFS Validator aggregate build reported success despite a deliberately failing currency test.** The test was changed only in a disposable copy. A [one-line fix](patches/restore-processor-tests.patch) made the same command catch it. After restoring the original test, all 1,355 tests passed.

[Findings](NOTE.md) · [Proposed change](PR.md) · [Inventory](FREEZE.md) · [See the 62 methods](evidence/methods.csv) · [Reproduce it](REPLAY.md) · [Check another Gradle build](check-aggregation.gradle)

## Why this matters

Transit data providers use the validator to find mistakes in bus and rail schedules. Its code generator produces checks for currencies, required fields, composite keys and other schema rules. A regression in that code can pass a green aggregate run if its tests never execute. This experiment establishes a gap in one build command. It does not identify a faulty fare, a shipped regression or a particular hosted CI run.

| Same pinned source and test fixture | Tests executed | Failures | Exit |
| --- | ---: | ---: | ---: |
| Original aggregate, forced failure in place | 1,293 | 0 | 0 |
| Run the missing module directly | 62 | 1 | 1 |
| Repaired aggregate, same forced failure | 1,355 | 1 | 1 |
| Repaired aggregate, original test restored | 1,355 | 0 | 0 |

Two clean local experiments agree on the exact 62 method names in 11 test classes. We compared the direct JUnit XML with the full method multiset before and after. Every old method stayed present. The aggregate HTML also shows the injected failure. The results include zero skipped tests in every executed set.

## What went wrong

[settings.gradle](upstream/settings.gradle) includes a top-level `:tests` project with no corresponding source directory. The root [build script](upstream/build.gradle) gives that project and `:processor:tests` the same group, artifact name and version. It asks the test report aggregator for both. Gradle 8.14.3 resolves the request for `:processor:tests` to the empty `:tests`. The other nested project, `:processor:notices:tests`, has its own [group and version](upstream/notice-tests.gradle) and runs correctly.

Removing the empty include leaves both nested projects in place. In a [two-test example](minimal/build.gradle) changing only the real project's group also restores the lost test. The observed component selections distinguish this from JUnit discovery or a test filter.

A separate [workflow patch](patches/retain-failure-report.patch) points both failure-artifact steps at the report that Gradle actually writes. It also lets the Docker workflow finish the aggregate report on a failed test. The failing build still exits 1. The path and failure output were checked locally. GitHub Actions and its artifact upload were not run.

## Check your own build

For a trusted Gradle 8.14.3 project using the root test aggregation plugin, save [this standalone init script](check-aggregation.gradle) outside the source tree. With dependencies cached, run from the project root.

```sh
./gradlew --offline --no-configuration-cache --init-script /absolute/path/check-aggregation.gradle :checkTestAggregation
```

The script compares each direct project selector with the resolved build and project path. It does not edit build files. In this case it reports `AGGREGATION MISMATCH : | :processor:tests selected : | :tests`. Review deliberate substitutions before treating a mismatch as a failure. A missing configuration, no direct project requests or an unresolved project causes a nonzero exit. A pass says nothing about test filters, unrequested modules, test discovery or the contents of the report. Running Gradle executes the target project's own build logic and can create normal build caches.

## Scope and attribution

Investigation dated December 31, 2026. Pinned [source](https://github.com/MobilityData/gtfs-validator/commit/037da041e995dd27fff6851a74a964bd205cc610). The [seven observed build and workflow files](evidence/master.csv) on master matched the pinned source. This is a point-in-time observation. The comparison uses davidgamez's [PR #2294](https://github.com/MobilityData/gtfs-validator/pull/2294) only to replace external requests in two unrelated unit tests. Neither proposed patch includes that fixture or the deliberate failure.

Tanmay Patil directed this work. OpenAI Codex produced the code, tests, analysis, proofs and writing. The upstream source, original tests and third-party fixture retain their authors' credit. See the [Apache 2.0 license](upstream/LICENSE). No upstream change is claimed.
