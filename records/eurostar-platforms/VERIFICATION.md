# Replay the platform audit

Run in the directory containing this file. The tested environment used Python 3.12.14, SQLite and OpenJDK 21 on Linux. No command here writes to a feed or to GitHub.

## Standard-library replay

```sh
sha256sum -c SHA256SUMS
python3 -IB check.py
python3 -IB test_check.py
```

The first command uses GNU coreutils. On macOS use `shasum -a 256 -c SHA256SUMS`. The two Python commands need Python 3.11 or later with the standard `lzma` module. [Recorded stdout and tests](evidence/replay.txt).

1. [check.py](check.py) reads the full Eurostar schedule, a compact MBTA index and the complete target warning groups. It compares all 113 Eurostar and 142 MBTA stop IDs and CSV rows. It also reproduces the two warnings in the synthetic fixture.
2. [wire.py](wire.py) reads the required fields from the binary feed messages. This is a small reader for these frozen inputs. Each XZ stream decompresses to 47 consecutive original protobufs in request order. Split using the per-packet byte lengths in [sources.json](evidence/sources.json). Each message must match its SHA-256 digest, header time and assigned grid slot. The capture grid uses requests. The change table uses provider header times.
3. The verifier compares the counters, the [70-key ledger](evidence/assignments.csv) and the [seven changes](evidence/changes.csv) with the saved results. In the ledger, `N` means an assignment with `NO_DATA`, `D` means an assignment with a delay field, and `.` means no qualifying observation of that exact key in that bulletin. A dot does not establish that a trip was canceled. Character 1 corresponds to slot 0.
4. [Tests](test_check.py) cover missing and conflicting IDs, service dates, other stations, simultaneous duplicates, cancellations, repeated observations, explicit zero delay, malformed input, truncated validator output, the fixture and the plotted changes. To regenerate the graphic, run `python3 -IB plot.py > changes.svg`.

## Second implementation

[The SQLite check](crosscheck.py) decodes Eurostar's messages through the generated GTFS Realtime bindings, constructs its own schedule tables, and joins via SQL. It imports no code from the primary checker. Use [these package versions](requirements-crosscheck.txt) in an isolated environment.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements-crosscheck.txt
.venv/bin/python -IB crosscheck.py
```

This compares all 2,860 observations, including the slot, trip, day, sequence, assigned and original IDs, original timetable row, target stop row and timing category. It recomputes the 113 warned stop IDs and rows and the counts of visits, targets and switches. The check uses the same raw files and inclusion criteria, with different decoding and join code. It does not independently certify the MBTA fare proxy, the live feed's accuracy or the operational reason for a switch. Both implementations were produced by the same AI system. There has been no independent human review.

## Optional full schedule and Java replay

Obtain the [Dec 21 MassDOT archive](https://cdn.mbtace.com/archive/20261221.zip) and the [unmodified validator 9.0.1 JAR](https://github.com/MobilityData/gtfs-validator/releases/download/v9.0.1/gtfs-validator-9.0.1-cli.jar) separately. Supply their local paths. The checks reject unexpected SHA-256 digests before running Java. The verifier sets a December 29, 2026 validation date and disables update lookup. Allow 4 GiB heap plus overhead for the full MBTA replay.

```sh
python3 -IB check.py --mbta-zip /path/to/20261221.zip
python3 -IB verify_cli.py /path/to/gtfs-validator-9.0.1-cli.jar --mbta-zip /path/to/20261221.zip
```

Omitting `--mbta-zip` from the Java command checks Eurostar and the fixture alone. [verify_cli.py](verify_cli.py) compares version, date, all target notices, all errors and every fixture notice. It requires an empty Java system-error report. Other categories on the two real feeds are outside the comparison. The four Eurostar time-order errors are retained. No assignment row belonged to any of the four affected trips.

[project_mbta.py](project_mbta.py) rebuilds the MBTA index from 3,251,303 stop-time rows and compares its decompressed JSON bytes. Each stop retains the CSV row, type, parent, platform code, vehicle extension, explicit fare-linked modes and per-route count pairs. Each count pair gives total references and Dec 29 active references after removing rows with both passenger actions forbidden. The route table maps ID to mode and replacement flag. An explicit rail-replacement network or description and type 3 are required to set this flag.

## Six-file regression case

```sh
python3 -IB build_fixture.py /path/to/new-fixture.zip
```

The stop `BUS_UNCODED` and the two coded children `RAIL_TRK_1` and `RAIL_TRK_2` share `STN_1`. Only the bus stop and `BUS_TERM` appear in scheduled stop times. The original validator reports both track IDs and also recommends `feed_info.txt` and `shapes.txt`. Both simulated rules remove both track notices. Giving the scheduled bus stop a code restores both under the narrow rule. The names convey the designer's intent. The schedule contains no direct rail mode for either target.
