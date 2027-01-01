# Reproduce the validator-to-notice audit

## Read or verify the archive offline

This directory includes `SHA256SUMS`. From this directory, run these commands on Linux or use an equivalent SHA-256 checker.

```sh
sha256sum -c SHA256SUMS
python3 -IB verify.py
python3 -IB test_checks.py
python3 -IB lookup.py --example parse_error
python3 -IB lookup.py --example absent
```

`verify.py` uses only Python's standard library. It regenerates the synthetic ZIPs in a temporary folder, compares their bytes, checks all five runtime traces against the typed inventory and reconciles the four CLI reports. It does not run Java. It can also compare an independent export. Use UTF-8 TSV with one unique pair per row under `validator` and `code`. Short class names such as `GtfsTripRouteIdForeignKeyValidator` are required. Additional columns are ignored.

```sh
python3 -IB verify.py --candidate evidence/pairs.tsv
```

## Repeat source attribution and runtime observations

We tested Linux, Python 3.12.14, Corretto 17.0.21.1.2 and Gradle 8.14.3. The replay takes local inputs and invokes no dependency resolver. It writes to one new output directory. The CLI runs with update checks off, one validator thread, US country code and date 2026-01-15. The Java runtime uses UTC and one active processor. No internet access is needed after building or obtaining these inputs.

- Use the [upstream source archive at 037da041e995dd27fff6851a74a964bd205cc610](https://codeload.github.com/MobilityData/gtfs-validator/tar.gz/037da041e995dd27fff6851a74a964bd205cc610). The SHA-256 of the archive we used is `83cfe03162f72423db2b11f526d3b98c4e10f32a57d0ae54cc3c838ca1948337`.
- Build the source's CLI shadow JAR and annotation-processor output. The public 9.0.1 binary has different content. The upstream version plugin requires a Git worktree. A local checkout at the pinned commit works. For a freshly extracted source tarball, initialize a local Git worktree and create an empty local commit before running Gradle. Keep its tree isolated from other projects.
- Provide a folder containing `auto-value-annotations-1.11.1.jar`, `junit-4.13.2.jar`, `hamcrest-core-1.3.jar` and `truth-1.4.5.jar`. The Gradle dependency cache is suitable. The pinned SHA-256 values are in [replay.py](replay.py). Set `JAVA_HOME` and put the matching `java`, `javac` and `gradle` on PATH.

If building from scratch, use the following commands in the pinned upstream worktree. Gradle may resolve public dependencies on its first invocation. Add `--offline` if the cache is complete.

```sh
gradle --console=plain --max-workers=1 --no-daemon --no-scan \
  -Prelease.forceVersion=9.0.1-integration :main:testClasses :cli:shadowJar
export SOURCE="$PWD"
set -- "$SOURCE"/cli/build/libs/*-cli.jar
export CLI="$1"
export LIBRARIES="$HOME/.gradle/caches/modules-2/files-2.1"
```

Return to this packet's directory. Supply a fresh directory for each replay.

```sh
python3 -IB replay.py --root "$SOURCE" --jar "$CLI" \
  --libraries "$LIBRARIES" --out repeat-01
```

If the pristine source directory and build tree differ, pass `--generated-root /path/to/build/tree`. The program resolves generated validators under `main/build/generated/sources/annotationProcessor/java/main/org/mobilitydata/gtfsvalidator/validator`. The replay accepts a matching CLI containing exactly 22,382 unique archive entries. Its content digest is `9165ac7f01fae9bc2552fb9090bae988841f30100b6b015a12777966960bca80`. To compute it, iterate entries in ascending name order including directories, concatenate each uncompressed entry's 32-byte SHA-256 digest, UTF-8 name and a zero byte, then hash that concatenation with SHA-256. This ignores ZIP timestamps and compression. The specific local JAR hash was `49e0eba96a06102e6f9a302448110cc3986d623535419cf95b8102c40605d9b0`.

Our CLI came from a baseline build that included the isolated upstream [#2294 test fixture change](https://github.com/MobilityData/gtfs-validator/pull/2294) in `core/src/test`. It affects none of the scanned files, tested classes or CLI production code. Our generated source directory was shared with a separate patch review. We used pristine handwritten source and the baseline JAR. The replay hashes the 96 handwritten files, 63 generated files, 99 selected test and helper files, and the original `NoticeContainer.java` separately. Every class and runtime witness must agree. A mismatched snapshot fails the replay.

## What the outputs mean

- `javac_inventory` and `inventory` resolve the source graph with annotation processing disabled. Generated files are inputs. The matching CLI supplies upstream types. `sites.tsv` gives a construction line and a representative path from the validator entry. `calls.tsv` records the sink line and static type of its first argument. Neither file claims execution of every individual source line.
- `javac_tests` compiles the 98 selected test classes, `CalendarUtilTest` as a helper, `Probe.java` and a temporary copy of `NoticeContainer.java` with one added observer call. The source checkout and CLI JAR stay unchanged. `junit.tsv` records successful test attempts by method. Counts are aggregated per validator, class, code, severity and input. Tests can use deliberately partial entities.
- For each fixture the replay runs the original CLI and the instrumented CLI in separate processes. `reports.json` retains both normalized notice arrays and both lists of skipped classes. Sample objects, notice arrays and names are sorted. Run timings, paths, HTML and other summary metadata are outside the comparison. The replay rejects a system error on either side. Full local stdout, stderr and output directories stay in the scratch folder.
- `OUTSIDE` means no qualifying entry was found on the call stack. Five such calls occurred in the JUnit run, four involving duplicate keys and one involving direct invocation of a helper. The CLI traces also include loader notices. These count toward the CLI totals and never establish a validator/code pair.
- The last step repeats `verify.py` against fresh evidence and compares every evidence file to the archive byte for byte. This intentionally pins one snapshot. A changed upstream version needs a fresh review of any unhandled source constructs and new runtime witnesses.

## Attribution

MobilityData's [GTFS validator](https://github.com/MobilityData/gtfs-validator) and its contributors supply the upstream sources, generated classes, test suite and notice definitions under the [Apache License 2.0](LICENSE). The replay modifies only a temporary copy of `NoticeContainer.java`, copyright 2020 Google LLC, and retains its header. This packet omits upstream binaries, dependency caches and public transit schedules. All fixture agencies, identifiers and schedules were created for these checks. The dataset is intentionally invalid and unsuitable for routing.

Tanmay Patil directed the work. OpenAI Codex produced the code, analysis and writing. No upstream endorsement is implied.
