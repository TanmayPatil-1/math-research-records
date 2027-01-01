# Which flags matched a change in the router?

**EXACT COMPUTATION (finite cases)** · These results apply to the pinned inputs and configuration. A source row, a directed movement, a physical device and a passenger journey are different units.

## Run locally

```sh
python3 -IB verify.py --shell
```

Python 3.12 and the standard library suffice. The verifier checks the archive's hashes when present, regenerates fixtures, compares the embedded sample with the supplied ZIP, exercises the API and command line and checks detour selection by enumeration. The rejection cases check that unsupported inputs produce an explicit error.

| Test | Expected result |
| --- | --- |
| [Synthetic ZIPs](fixtures/README.md) | 17 exact reference reports and 55 expected rejections |
| [Endpoint matrix](checks/matrix.py) | 2,097 source rows, 954 findings. An exact gap of 1 and a gap of 1 + 10⁻⁴⁶ trigger different outcomes. |
| [Detour enumeration](checks/detours.py) | Every directed simple graph on four nodes, 4,096 graphs and 32,768 queries, plus two-way and tie cases |
| [Independent validator result](checks/demo-validation.json) | The fictional schedule has no validation errors and four warnings in MobilityData 9.0.1. This tool reports eight findings on seven records. |

Ordinary checks use the saved validator summary. See [fixture reproduction](fixtures/README.md) to repeat the separate validation. The [browser exercise](checks/browser.py) uses an installed Playwright and Chromium. It runs the local document offline, tests exports and checks the worker independently of the Python CLI. Neither browser automation nor Java is needed to use [Review.html](Review.html).

## Data check

The offline tool contains no agency feed. To repeat this part, download the two test kits at these exact revisions and extract them next to this folder.

| Kit | Download and SHA-256 |
| --- | --- |
| Elevator cases | [LandingLevels.zip](https://raw.githubusercontent.com/TanmayPatil-1/math-research-records/23302956344a492f1f05a04c85185228cabe9a1c/downloads/LandingLevels.zip) · `e67b442731c50cebfaafb10974b9c9e3d4bf678bc28c6615096942d5d036b57e` |
| S5 timetable | [StairMode.zip](https://raw.githubusercontent.com/TanmayPatil-1/math-research-records/3b49ade0e1dbd1b87d9728a9e2043b3cbf2f6bd1/downloads/StairMode.zip) · `cb883c6168de0aa09777a1e37f3335ce10c90893f94f42488c0506445e037297` |

```sh
python3 -IB checks/field.py --landing ../LandingLevels --stairs ../StairMode
```

For an independent UI comparison, choose a new output directory. Use `--chromium /path/to/chromium` on the first command to select a specific browser. Both scripts also accept `--vbb /path/to/original.zip` for the complete VBB snapshot used to build the station extract.

```sh
python3 -IB checks/browser.py --landing ../LandingLevels --stairs ../StairMode \
  --exports ../station-exports
python3 -IB checks/field.py --landing ../LandingLevels --stairs ../StairMode \
  --exports ../station-exports
```

The [field check](checks/field.py) verifies the source record numbers, pathway and endpoint IDs, orientation, numeric levels and API fields. It compares every saved Java elevator traversal and every flagged gap on the three agency inputs against the separate comparison builds. It also checks the actual stair and walkway sequences for one train example. The comparison uses saved router outputs. Follow the linked studies to repeat the Java routing.

| Station data | Pathway records | Stair count | Landing | Gap | Directed elevator movements | Newly known directions |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| VBB | 128,462 | 4,458 | 1,552 | 0 | 1,552 | 1,552 |
| MBTA | 9,535 | 0 | 498 | 0 | 498 | 498 |
| Edmonton | 295 | 6 | 56 | 11 | 112 | 98 |
| **Total** | **138,292** | **4,464** | **2,106** | **11** | **2,162** | **2,148** |

- **Labels.** These 2,106 source lift records correspond to 2,162 directed movements because Edmonton supplies bidirectional records. The landing patch recovers 4,262 endpoint labels. Fourteen movements have equal level indices and retain unknown direction. The comparison contains all of the lift records in these three inputs. The synthetic matrix tests cases with no flag.
- **Time.** The landing patch changes none of these traversal times. A separate experimental build uses the index difference in the time calculation. Its 22 changed durations match the two directions of the 11 `GAP` records. This rule intentionally excludes gaps of one or less and ordinary platform pairs. It cannot detect every timing error.
- **Stair detours.** Among the 4,458 flagged VBB stair links, 2,402 have a directed chain between their endpoints after removing stairs and escalators. The remaining 2,056 have no such chain. None of the 12 directions of the six flagged Edmonton stairs have one. A different entrance, a path that branches earlier, or an unrecorded link can give another option. A chain can contain gates and elevators. It need not be usable.
- **Train example.** The S5 timetable is a subset of the VBB data and is excluded from the totals. Its six flagged records occur in the full feed. At record 19, the explicit destination in the [example](README.md#try-an-actual-passenger-example) selects the three walkway links in the patched itinerary. The feed times sum to 161 seconds versus 30 seconds via the stair. The router tests the timetable independently. This checker has no train search.

The [saved aggregate results](checks/field-results.json) include each input and report digest. Both implementations matched on the test material, including field extracts. They implement the same definitions and can share mistakes. The feeds were selected to reproduce known cases. These results cannot measure error rates in other cities.

## Sources and credits

Tanmay Patil directed the work. OpenAI Codex wrote the software, conducted the tests and prepared the analysis. Original code uses the [MIT license](LICENSE-CODE) and original notes use [CC BY 4.0](LICENSE-NOTES).

- [GTFS Schedule reference](https://github.com/MobilityData/gtfs/blob/68a4380eff479acf29f8feaa48eb002706f1868c/gtfs/spec/en/reference.md#pathwaystxt), [validator stair-count schema](https://github.com/MobilityData/gtfs-validator/blob/v9.0.1/main/src/main/java/org/mobilitydata/gtfsvalidator/table/GtfsPathwaySchema.java#L52-L53) and [OpenTripPlanner source](https://github.com/opentripplanner/OpenTripPlanner/commit/127720170ecc3486057053b4146a1c3be82bbdc0). The [landing study](https://github.com/TanmayPatil-1/math-research-records/blob/23302956344a492f1f05a04c85185228cabe9a1c/records/otp-landing-levels/otp/NOTICE.md) and [S5 study](https://github.com/TanmayPatil-1/math-research-records/blob/3b49ade0e1dbd1b87d9728a9e2043b3cbf2f6bd1/records/otp-stair-mode/field/NOTICE.md) retain source versions, terms, data modifications and attribution.
- **Powered by VBB: [www.vbb.de](https://www.vbb.de/)** · Verkehrsverbund Berlin-Brandenburg, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The S5 route comparison also incorporates © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright), ODbL 1.0.
- Data provided by the Massachusetts Department of Transportation (MassDOT). See the [MassDOT Developers License Agreement](https://github.com/mbta/gtfs-documentation/blob/02da961b963ba3d3a66042ca4d5bd19e21ce5c0a/developers-license-agreement.pdf).
- Contains information licensed under the Open Government Licence – City of Edmonton. [City licence](https://data.edmonton.ca/stories/s/City-of-Edmonton-Open-Data-Terms-of-Use/msh8-if28/).
