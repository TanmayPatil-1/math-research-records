# Reproduce Railcheck

Begin in the directory containing `railcheck.py`. The example uses only included files once dependencies are installed. Python 3.12.14 and Node.js 24.22.3 were used for the release checks. Linux commands are shown. On macOS, `shasum -a 256 -c SHA256SUMS` checks the inventory.

## Fixed evidence

```sh
sha256sum --check SHA256SUMS
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -IB -m unittest discover -s tests
.venv/bin/python -IB verify.py
.venv/bin/python -IB check_netex.py
.venv/bin/python -IB check_netex.py --csv | cmp - evidence/calls.csv
.venv/bin/python -IB railcheck.py
```

The Python unit suite contains 15 tests. Expected output from the two verification programs follows.

```text
PASS 20261229T032048Z.pb 393 updates, 9 unknown stop references, 2 blank
PASS 20261229T032148Z.pb 398 updates, 8 unknown stop references, 2 blank
PASS 20261229T032648Z.pb 434 updates, 6 unknown stop references, 3 blank
PASS 1,225 updates. All 30 flagged observations match the selected archived train data.
PASS 6 absent IDs at 3 stations, 11 distinct visits on 4 trips, 3 separate blank origins.
PASS NeTEx agrees on 11 scheduled visits. All six alternative codes have distinct quay references.
```

`verify.py` checks the schedule table hashes and raw message hashes. Its SQLite join uses Monday and Tuesday because these three bulletins contain only those two service dates. It compares the two computations row by row and checks the saved exception list and train histories. The time-zone conversion in this replay is specific to the Finnish dates in December 2026. `check_netex.py` checks the two frozen XML files, including their hashes, before tracing line L. The mapping of a live station and track to a catalogue entry is a candidate based on code and name.

## Browser edition

The single file [railcheck.html](railcheck.html) embeds the stop list, original three bulletins and all required code. It reads the provided files into browser memory. It does not upload them, save them to browser storage or automatically call a web service. The documented links open only if selected. Only the explicit export writes a JSON report.

Open the saved page and select **Export all JSON** on the example. Check it with the following command, substituting the location of the download.

```sh
.venv/bin/python -IB check_export.py railcheck-fintraffic-example.json
```

Expected result is `PASS browser and Python agree on all 1,225 rows and aggregate counts.` The comparison covers source metadata, entity ID, trip, route, date, status codes, sequence, direct and assigned IDs and lookup flags. It assumes the built-in example, in its original order. The browser export contains a zero-based source index into `sources`. Filters affect the display only.

To rebuild, use a current Node 24 installation with npm and the locked packages. Only dependency installation requires network access.

```sh
cd web
npm ci --ignore-scripts --no-audit --no-fund
npm test
npm run build
cd ..
sha256sum --check SHA256SUMS
```

The six JavaScript tests include an independent parse of the real bulletins and a check of the 30 flagged records against `observations.json`. Additional local UI checks loaded the built HTML in a headless Chromium test page with network access disabled, exercised file selection, malformed input, filters, search, paging and JSON export, and checked widths from 320 to 1,440 pixels. No outside requests were observed. The test environment blocked direct file URL navigation, so the browser test loaded the HTML bytes into a blank page. The manual download and opening flow can vary by browser.

## Optional source comparisons

[sources.json](evidence/sources.json) records origin URLs, UTC request windows, sizes and hashes. The timetable archive from the [dated URL](https://rata.digitraffic.fi/api/v1/trains/gtfs-passenger-stops.zip?on_date=2026-12-29) had SHA-256 `08cd91516de5bab08ee9495c74ea31eabedf7da0a6612e935a559d8576765e82`. Supply the original files if available. No extra downloads are needed for the main replay.

```sh
python3 -IB check_sources.py gtfs-passenger-stops.zip
python3 -IB check_sources.py gtfs-passenger-stops.zip --history history
python3 -IB check_netex.py --full FTR-netex.zip
```

The optional `history` folder uses filenames `history-22.json`, `history-8402.json`, `history-8404.json`, `history-8405.json`, `history-8577.json` and `history-8811.json`. This check reports whether each whole response matches the captured bytes, then compares the identified versions with the included field projection. A history may grow or disappear. The NeTEx full-file check requires the recorded archive hash. The live URLs change over time. Re-fetching today's feed cannot reconstruct these three past bulletins.

## Static validator control

Use the **original complete** schedule ZIP. The small six-table extract deliberately omits files unnecessary for the join. The [MobilityData GTFS Validator 9.0.1](https://github.com/MobilityData/gtfs-validator/releases/tag/v9.0.1) command-line JAR had SHA-256 `59616efa88ea0abe83feb00bc961f925e7ac6ea5629bf5e0ca8a1cc6cc4e2ccb`.

```sh
java -XX:ActiveProcessorCount=2 -Xmx4g -Duser.timezone=UTC \
  -jar gtfs-validator-9.0.1-cli.jar -svu -q -c FI -t 2 -d 2026-12-29 \
  -i gtfs-passenger-stops.zip -o validation
```

The saved run recorded zero system errors, zero `ERROR` notices and no `stop_without_stop_time` notice. Its other notice codes and totals are recorded in [validator.json](evidence/validator.json). This checks the static feed only. The [Java regression tests](patch/README.md) target a different program.

## Scope

- **Browser.** Exact, case-sensitive membership of nonempty IDs in the supplied stop list. An absent field is represented by `null` and a transmitted blank by `""`. No trip or service matching. The parser reads selected fields, ignores extensions and rejects repeated singular fields. Limits are 128 MiB for the schedule ZIP, 32 MiB for `stops.txt`, 500,000 stop IDs, eight full messages totaling 64 MiB, 200,000 entities per message and 200,000 updates overall. The browser reads only the root `stops.txt` from a ZIP.
- **Command line.** Fixed scheduled services with stop-level times, root-level CSV files and at least one of `calendar.txt` and `calendar_dates.txt`. Optional metadata disagreements are reported. Service matching requires a start date and stop sequence. Assignments with `NO_DATA` may be compared. Other unsupported statuses remain visible. Dates, trip IDs and sequences are used as supplied. There is no inference from the feed header time. Frequency, zone and location-group schedules are outside scope. Each bulletin is limited to 64 MiB.
- **Both.** Use trusted inputs. Each message must be a full feed with at least one TripUpdate stop row. Differential processing, departed-stop inference, passenger routing, delay accuracy, feed freshness and comprehensive GTFS compliance are outside scope. These tools cannot count assignments that were never sent.
