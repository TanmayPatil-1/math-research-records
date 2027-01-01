# How to check the results

Run these commands inside `records/gtfs-check-coverage` in a clone or extracted copy of this repository. Use Python 3.12+ and a directory with space for any fresh builds. The saved evidence checks use the Python standard library. The HTML reader can be opened directly in a browser.

## Offline checks

```sh
sha256sum --quiet -c SHA256SUMS
python3 -IB verify.py
python3 -IB test_controls.py
python3 -IB viewer.py
```

On macOS use `shasum -a 256 -c SHA256SUMS`. The manifest catches file changes, but is not a signature. The verifier compares the original CLIs, direct loader observations, class catalogue, HTML rows, JSON, output streams and test identities recorded here. The 20 controls introduce errors in memory. They leave files untouched. The viewer check reconstructs the HTML and verifies that each of the first four pairs differs by exactly one CSV cell.

Local paths to the fixtures, output directories and binaries were replaced with paths under `/review/`. The archive `evidence/runs.zip` contains a file-mode output directory and both standard streams for each mode, grouped by build and fixture. For example, compare `baseline/typo_wrapped/report.json` and `candidate/typo_wrapped/report.json`. Run dates, elapsed time, memory records and output paths can differ. The CLI uses US, one processor and validation date 2026-12-31. The original and patched CLIs were built from source. Neither is the downloaded release binary.

`evidence/gradle.zip` holds build logs with local working paths normalized and Java environment banners removed. Its HTML file is the aggregate index for checking counters. The linked Gradle detail pages and style files are omitted. `evidence/junit.csv` gives the per-method result. The `tests_only` column is the run immediately before the final reporting fix. A dash denotes a method outside that focused run.

## Rebuild the three versions

Use Git, a Java 17 JDK, Gradle 8.14.3, and a display for GUI tests. We used Corretto 17.0.21.1.2 and Xvfb on Linux. The two build directories below must be new. The scripts default to Gradle offline mode. Supply a warmed dependency cache, or opt in to public build dependency resolution with `--resolve` on the two rebuild commands. Obtaining the pinned tarball is the only download shown below.

```sh
rev=037da041e995dd27fff6851a74a964bd205cc610
curl -fL "https://codeload.github.com/MobilityData/gtfs-validator/tar.gz/$rev" -o source.tar.gz
python3 -IB rebuild.py --source source.tar.gz --out refs --references
xvfb-run -a python3 -IB rebuild.py --source source.tar.gz --out final
mkdir jars
cp refs/baseline.jar refs/initial.jar final/candidate.jar jars/
python3 -IB probes.py --jars jars --out observed
```

The script checks the archive SHA-256 `83cfe03162f72423db2b11f526d3b98c4e10f32a57d0ae54cc3c838ca1948337` before extraction. On a desktop omit `xvfb-run -a`. If the Gradle executable is outside PATH, supply `--gradle /path/to/gradle-8.14.3/bin/gradle`.

1. Both build directories start at the same [MobilityData revision](https://github.com/MobilityData/gtfs-validator/tree/037da041e995dd27fff6851a74a964bd205cc610). The build uses the test-only [fixture](upstream/2294.patch) by davidgamez from [PR #2294](https://github.com/MobilityData/gtfs-validator/pull/2294) at `0c5ee8ac2ea9844eaf788ffa2eb67da02369f5b1`. It substitutes loopback HTTP for unrelated remote test requests. This is separate from the proposed changes. The baseline retains the original production code.
2. The initial build applies the 16 entries in [sequence.txt](sequence.txt) in order from [patches](patches). These include the aggregation fix, group regression, geometry handling, coverage report, per-load state, input applicability rules, CSV checks, license changes and tests. The two final patch files are intentionally outside this list.
3. The final build applies the same 16 entries, adds [the report tests](patches/partial-report-tests.patch) and expects exactly the mixed-row failure out of 11 focused tests. Then it applies [the report implementation](patches/partial-report.patch). The aggregate must include all 1,413 tests, zero skips, zero failures, the resolution check and Java formatting checks for core, main and processor.
4. `probes.py` checks the content digests in [builds.csv](evidence/builds.csv), runs [ObserveCoverage.java](ObserveCoverage.java) four times and asks the built validator for its mapping via [MapCheck.java](MapCheck.java). Baseline and initial use one loader thread. The candidate uses one and three. The check compares full loader records including samples, table status and the skip groups. The raw JAR digest can change with ZIP metadata. The content digest hashes the concatenation, in sorted member-name order, of each uncompressed member’s 32-byte SHA-256 digest, its UTF-8 name and one zero byte. Different compilers or dependencies may produce different classes.

## Replay both CLI modes

```sh
python3 -IB exercise.py baseline --jar jars/baseline.jar --out runs
python3 -IB exercise.py candidate --jar jars/candidate.jar --out runs
python3 -IB verify.py --runs runs --jars jars
```

Use a fresh `runs` directory. Each CLI uses `-svu` to skip version updates. The direct loader and the reporting code share the underlying validators. Agreement establishes consistency across interfaces. It cannot prove that every check is mathematically complete or correctly classified. The reference [catalogue](evidence/expected.tsv) was obtained separately from the validator-notices audit. The saved runtime tables cover 166 validator/code/notice-class triples observed in JUnit and 78 on a combined test schedule, with 13 shared. The two [runtime tables and test input](evidence/runtime) are included. For the original instrumentation and collection steps see the [catalogue replay guide](notice-catalogue/REPLAY.md).

## Optional reader tests

The browser test needs Node, Playwright, Chromium and axe-core. Point `CHROMIUM` at a local executable and `AXE_PATH` at `axe.min.js` if needed. It uses a browser context with networking disabled. Pass the saved output directories to include all 186 import cases. Use a fresh destination for extraction.

```sh
python3 -m zipfile -e evidence/runs.zip reader-inputs
RUNS=reader-inputs node check-reader.cjs
```

The test covers the 16 example states, seven viewport widths, filtering, sample display, CSV export and malformed inputs. It runs automated accessibility checks in three states. These checks do not replace testing with assistive technology.

## Optional archive replay

```sh
python3 -IB field.py baseline --jar jars/baseline.jar --out archive-runs --inputs feeds
python3 -IB field.py candidate --jar jars/candidate.jar --out archive-runs --inputs feeds
python3 -IB field.py collect --out archive-runs
python3 -IB verify.py --field archive-runs/field.json
```

The scripts require files named `<id>.zip` matching the [78 zone](evidence/zone-sources.csv) and [15 group](evidence/group-sources.csv) snapshots. Six IDs overlap. Use a fresh directory, or continue an interrupted run with the same binary. URLs marked latest can change. Provider terms apply and the original schedules are excluded. The archived comparison used the observed baseline and the rebuilt candidate from `builds.csv`. Those records agree with their respective rebuild pairs by member content. The capture script checks each temporary HTML report and saves only summary data. Sample hashes sort the outer notices by canonical JSON, preserving the inner sample order. Rows beyond the validator's sample limit cannot be compared individually.

These are research materials for review. MobilityData and its contributors retain their rights in the [Apache-licensed source](upstream/LICENSE). The diffs identify the changed files. [GTFS schedule reference for locations](https://github.com/MobilityData/gtfs.org/blob/ff9a8b3c65c811c23ef7534282c15b9438d7f8ee/docs/en/documentation/schedule/reference.md#L802-L826).

