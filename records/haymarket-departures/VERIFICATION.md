# Reproduce the departure comparison

**Data provided by MassDOT.** Use Python 3.12 with its standard SQLite support. Run these commands from the folder containing [check.py](check.py). Use a new path for the optional export.

```sh
sha256sum -c SHA256SUMS
python3 -IB notice.py
python3 -IB check.py
python3 -IB sweep.py
python3 -IB test_checks.py
python3 -IB viewer.py
python3 -IB check.py --export all-choices.csv
```

On macOS, use `shasum -a 256 -c SHA256SUMS` for the checksum command. The CSVs and viewer are verified in place. Passing `--write` to `check.py`, `sweep.py` or `viewer.py` regenerates their respective outputs.

## From the inputs to the choices

1. [notice.py](notice.py) reads both complete files in [bulletins.zip](evidence/bulletins.zip). It verifies their SHA-256 digests, timestamps, record identity, route and stop selectors, facility, reported period and the English detour order. The 12 selectors are four stops or stations crossed with three routes.
2. [check.py](check.py) validates the digest of each CSV, reads the two transfer thresholds and selects a departure by binary search. [earliest.sql](earliest.sql) separately parses unmodified service-day clock strings, enumerates departure pairs, and takes a conditional minimum. The programs must agree on both timestamps or their absence for every arrival. The 2,266 comparisons comprise two settings for each of 552 arrivals in the first window and 581 in the service-day window.
3. [sweep.py](sweep.py) repeats the first window for all **121 integer buffer settings** from 0 to 120 seconds. It checks the two choices against a separate SQL enumeration for all 66,792 arrival and buffer pairs. It also checks the change flag against the proved minute formula. The [five intervals](bands.csv) cover every setting.
4. [test_checks.py](test_checks.py) runs ten controls. These exercise exact equality, a one-second difference, the horizon, GTFS times past midnight, rejected source changes, altered boarding permissions, alert selectors, the example trips, and the arithmetic for buffers through 3,600 seconds.

The default [changes.csv](changes.csv) contains the 109 and 113 shifts from the first window under the two comparison settings. It records source row numbers, trip IDs, gaps, choices and the departure shift in seconds. The optional full export includes unchanged choices and missing options. A blank train or gap indicates absence. A zero shift means two identical choices. A blank shift indicates that at least one choice is missing.

## Rebuild the schedule extract

Download the [December 21 timetable](https://cdn.mbtace.com/archive/20261221.zip) separately, then run

```sh
python3 -IB extract.py /path/to/20261221.zip
```

The script checks the [archive digest](FREEZE.md), excludes frequency-based service, checks the timezone, resolves Monday service and calendar exceptions, selects trips with `wheelchair_accessible=1` and extracts 812 calls at the three stops plus four transfer rules. The stop and trip records count each file's header as 1. The extract retains all branches before the route filter. Use `--write` only to regenerate the two files.

The [elevator matrix](evidence/elevator-matrix.csv) is byte-identical to [expected.csv in the companion record](https://github.com/TanmayPatil-1/math-research-records/blob/0f57ed14959e168b514a54f61f02e65d72036903/records/haymarket-transfer/expected.csv). To check that input from the pathway network, use the [graph verification instructions](https://github.com/TanmayPatil-1/math-research-records/blob/0f57ed14959e168b514a54f61f02e65d72036903/records/haymarket-transfer/VERIFICATION.md).

## Lean and browser checks

With [Lean 4.34.1](proof/lean-toolchain) installed and `lean` and `leanchecker` on PATH, run

```sh
python3 -IB proof/replay.py
```

The script recompiles [Transfer.lean](proof/Transfer.lean) in a temporary directory, checks the axiom lists for each of the four theorems and invokes `leanchecker --fresh -v Transfer`. See the [recorded log](proof/checked.txt). No additional Lean libraries are required.

The HTML has no runtime dependencies. The optional browser checks use Python, Node.js, Playwright 1.62.1, Chromium 156.0.8078.79 and axe-core 4.10.3 in the recorded run. Use `CHROMIUM` for a system Chromium executable and `AXE_PATH` for an explicit `axe.min.js` location if needed.

```sh
node test-viewer.cjs
```

The test recomputes the SQL answers and compares them with the browser's departure choices at every setting. It checks all 121 displayed totals, keyboard operation, the 07:10 boundary, a lost option, seven widths from 320 to 1320 pixels and four automated accessibility scans. It also rejects page errors and network requests. The scans do not replace manual accessibility review.
