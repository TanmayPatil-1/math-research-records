# Which tests did the aggregate run?

**Verification status — EXACT COMPUTATION** for the pinned checkout, two local experiments, and the small Gradle example. [Overview](README.md) · [How to reproduce](REPLAY.md) · [Inventory](FREEZE.md)

On Gradle 8.14.3, an aggregate report can succeed while omitting a test module. In [this checkout](https://github.com/MobilityData/gtfs-validator/tree/037da041e995dd27fff6851a74a964bd205cc610), the top-level `:tests` and nested `:processor:tests` have the same dependency coordinates. The selected component for `:processor:tests` is the empty top-level project. Another identically named module with different coordinates still runs.

## A controlled failure

The experiment deliberately made `CurrencyAmountSchemaTest.testValidCurrencyUSD` fail in an isolated copy. Direct execution first confirms that the marker fails in the intended module. The one-line [patch](patches/restore-processor-tests.patch) removes only the unused top-level include. The original failing test body stays in place until the last run.

| Operation | Executed | Failed | Exit code |
| --- | ---: | ---: | ---: |
| Original aggregate with marker | 1,293 | 0 | 0 |
| Direct module with marker | 62 | 1 | 1 |
| Corrected aggregate with marker | 1,355 | 1 | 1 |
| Corrected aggregate with original test | 1,355 | 0 | 0 |

Subtracting totals alone would miss substitutions. The [verification program](verify.py) reconciles individual test identities against the [module list](evidence/methods.csv). It checks both experiments and rejects missing results, unrelated replacements and unexpected skips. The corrected aggregate contains the original methods plus precisely the 62 methods in 11 classes. There is no claim of a currency bug in the shipped validator.

## A control without the transit code

The [two-test build](minimal/build.gradle) isolates component selection. Removing the empty project restores the second test. Changing only the real module's group also restores it. The [standalone Gradle check](check-aggregation.gradle) inspects the requested and selected projects. It flags a mismatch in the original build and passes in the repaired build. Intentional dependency substitution can be valid, so a mismatch warrants inspection.

The optional [workflow patch](patches/retain-failure-report.patch) concerns artifact retention. These checks exercised local commands and report paths. No hosted workflow was modified or run for this experiment. The [combined validator record](../gtfs-check-coverage/NOTE.md) adds further tests and changes. Its 1,413-test count is separate from the 1,355 reported here.

The experiment used upstream code under [Apache 2.0](upstream/LICENSE) and davidgamez’s [test-only fixture](https://github.com/MobilityData/gtfs-validator/pull/2294) to remove unrelated network dependencies. See [source notes](NOTICE.md).
