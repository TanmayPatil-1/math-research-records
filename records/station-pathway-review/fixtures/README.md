# Paper Harbor Transit

[demo.zip](demo.zip) is a complete fictional GTFS Schedule for the Lantern Line. It connects Canal Exchange, Copper Lantern and Lightwell Park. Its names, coordinates and 26 daily trips are test data. The reviewer only reads the three station tables.

The [expected report](demo.expected.json) counts 14 stop records, 13 pathways, 7 levels, 4 stairs and 6 elevators. It returns **eight findings on seven pathways**. Each two-way pathway is one source row.

| Record in `pathways.txt` | Pathway | Expected review |
| ---: | --- | --- |
| 2, 13 | `arcade-stairs`, `park-stairs` | `STAIR_COUNT` for each blank count |
| 3, 14 | `arcade-lift`, `park-lift` | `LANDING` for each |
| 5 | `gallery-lift` | `LANDING` then `GAP`. The levels are −0.5 and −4. Time is blank. |
| 6 | `garden-lift` | `LANDING` only. A 32-second time is supplied. |
| 9 | `market-lift` | `LANDING` only. The exact gap is one. Time is blank. |

Records 4 and 8 supply −31 and 18 steps. Record 12 connects two regular platforms. These controls produce no finding. A missing count can be valid. The separate [zero-count case](zero-count.zip) includes an explicit zero, which MobilityData GTFS Validator 9.0.1 flags. Verify source information before considering edits. Index differences alone cannot establish physical floors or duration.

## Repeat the checks

Run these commands from the **parent directory** with Python 3.12. The optional `--shell` flag also exercises every case through the CLI.

```sh
python3 -IB station_review.py fixtures/demo.zip
python3 -IB checks/examples.py --shell
```

To compare a JSON export from the browser’s demo, use its local filename.

```sh
python3 -IB checks/examples.py --case demo --export FILE
```

[The case list](cases.json) covers 17 expected reports and 55 expected rejections. Only `demo.zip` is a complete feed. The other tiny archives isolate input handling and rule behavior. Expected values were specified by hand, independently of the two clients.

```sh
python3 -IB fixtures/build.py
python3 -IB fixtures/build.py --output NEW_DIRECTORY
python3 -IB fixtures/demo_source.py NEW_DEMO.zip
```

The default check rebuilds in memory. Creation commands require new destinations. The demo uses stored ZIP members for byte reproducibility. A different DEFLATE encoding in another fixture is reported separately when decoded bytes, names, sizes, CRCs and selected metadata agree. Keep the distributed archive unchanged for checksum verification.

## Endpoint combinations

The separate [matrix check](../checks/matrix.py) creates three small ZIPs in a temporary directory and removes them on completion. Use a new output directory to keep them for the browser.

```sh
python3 -IB checks/matrix.py
python3 -IB checks/matrix.py --output MATRIX_DIRECTORY
python3 -IB checks/matrix.py --case above --export FILE
```

Each ZIP pairs 15 possible origins with 15 possible destinations. Each side combines five location types with a missing, lower or upper level. Three time settings per pair give 675 lift records. The other six modes add 24 controls. This is a rule test. Some combinations are unsuitable for a published schedule.

| Case | Level gap | LANDING | GAP | STAIR_COUNT |
| --- | --- | ---: | ---: | ---: |
| `unit` | 1 | 432 | 0 | 2 |
| `above` | 1 + 10⁻⁴⁶ | 432 | 84 | 2 |
| `unavailable` | Level table omitted | 0 | 0 | 2 |

Six of the 15 endpoints on each side qualify. This leaves 15² − 9² = 144 qualifying pairs per time setting. Of those, 42 span the two distinct levels. Two untimed settings produce 84 additional findings when the gap exceeds one.

## Independent schedule check

[MobilityData GTFS Validator 9.0.1](https://github.com/MobilityData/gtfs-validator/releases/download/v9.0.1/gtfs-validator-9.0.1-cli.jar) reported zero errors and four missing-recommended-field warnings on the demo. They concern `stair_count` at records 2 and 13 and `traversal_time` at records 5 and 9. See [the recorded hashes and counts](../checks/demo-validation.json). The external validator is optional.

```sh
java -Xmx256m -XX:ActiveProcessorCount=1 -jar "$VALIDATOR" -svu \
  -c US -d 2027-01-01 -i fixtures/demo.zip -o "$REPORT"
python3 -IB checks/examples.py --validator-report "$REPORT"
```

Tanmay Patil directed the work. OpenAI Codex prepared the fictional data, analysis and tests.
