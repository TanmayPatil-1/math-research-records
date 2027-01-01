# Reproduce the Haymarket result

Start in the directory containing [check.py](check.py). The [model and limits](NOTE.md) apply throughout. **Data provided by MassDOT.**

## Offline checks

Python 3.12 with the standard library is enough for this section. With the extracted files unchanged, run

```sh
sha256sum -c SHA256SUMS
python3 -IB check.py
python3 -IB check.py --closed 905
python3 -IB check.py --closed 906
python3 -IB test_check.py
python3 -IB snapshot.py
python3 -IB build.py
```

On macOS use `shasum -a 256 -c SHA256SUMS` for the first line. The default check validates the four transfer rows, calendar, two scheduled calls, graph translation and all 256 CSV rows. It compares Dijkstra's algorithm on `wheelchair_traversal_time`, Floyd–Warshall on `traversal_time` and the explicit closure rule. Both algorithms read the same station extract. Each finite distance is an integer. Omitting every ID after `--closed` selects the all-open case.

Expect 110 seconds in each direction with all elevators open, 230 seconds with only 905 closed and `NO_PATH` with only 906 closed. For each transfer there are 16 short paths, 2 detours and 46 disconnected cases across the closure sets. The 12 tests include negative controls for changed input rows, malformed submissions, ignored closures, deleted platforms, loops and parallel links.

## Compare a router

Use each closure set and ordered pair in [expected.csv](expected.csv) as a query. Implement the [cost rules](NOTE.md#cost-rules) on the `pathways` array of [haymarket.json](source/haymarket.json), then emit your answers with this exact header. The following three lines of data illustrate the format. A complete comparison needs 256.

```csv
closed_elevators,from_stop_id,to_stop_id,elevator_seconds
,70024,70203,110
905,70203,70024,230
905 906,70204,70024,NO_PATH
```

Use UTF-8. Separate closed IDs with spaces. An empty first field means all elevators are open. Supply a nonnegative whole number of seconds with at most ten digits or `NO_PATH`. Row order and the order of the closed IDs do not matter. Each key must occur exactly once.

```sh
python3 -IB check.py --compare candidate.csv
```

| Exit | Meaning |
|---:|---|
| 0 | All 256 answers agree. |
| 1 | At least one answer differs. The command prints the count and up to ten differences. |
| 2 | Input error, such as an unknown elevator, duplicate key or incomplete matrix. |

Use `expected.csv` as the candidate to test a successful invocation. To exercise the mismatch path, change the first data row in a copy to 111 seconds.

## Verify against the original schedule

Download the [dated ZIP](https://cdn.mbtace.com/archive/20261221.zip) separately. Keep the original file intact. The following command checks the [pinned digest](FREEZE.md), parses seven GTFS tables, reconstructs the retained component and compares the selected fields and record numbers to the bundled JSON byte for byte.

```sh
python3 -IB project.py /path/to/20261221.zip
```

The `--write` option on `project.py`, `snapshot.py`, `check.py` and `build.py` regenerates the JSON, Lean snapshot, CSV and HTML respectively. The default commands check the existing files without replacing them.

## Replay the formal proof

Use the [pinned Lean 4.34.1 toolchain](proof/lean-toolchain) with `lean` and `leanchecker` available on PATH. No Mathlib or network connection is needed once the toolchain is installed.

```sh
python3 -IB proof/replay.py
```

The script first verifies the translation to Lean. It then compiles four modules in a fresh temporary directory, treats warnings as errors, checks the reported axioms for six theorems, and runs `leanchecker --fresh -v` on every module. See the [recorded output](proof/checked.txt) and [theorem guide](NOTE.md#what-lean-proves). Allow several minutes for the kernel checks.

## Optional browser tests

To repeat [test-viewer.cjs](test-viewer.cjs), provide Node.js, Playwright, axe-core and Chromium. The recorded run used Playwright 1.62.1, axe-core 4.10.3 and Chromium 156.0.8078.79. Set `CHROMIUM` to the executable if using a system browser and `AXE_PATH` to the absolute path of `axe.min.js` if needed.

```sh
node test-viewer.cjs
```

The offline test compares the browser's Bellman–Ford computation against every row, checks the intermediate platform and route display, exercises seven widths from 320 to 1320 pixels, runs four automated accessibility checks, compares the CSV download byte for byte, and checks for page errors or network requests. No violations appeared in those axe checks. Manual accessibility review remains useful.
