# Why 34 Neuenhagen origins returned NO_STOPS_IN_RANGE

On the unmodified [development build](https://github.com/opentripplanner/OpenTripPlanner/commit/127720170ecc3486057053b4146a1c3be82bbdc0), **the time limit for reaching a stop explains the 34 empty results in this grid**. All 34 errors identify the origin. Increasing only that limit produced a journey at each point. Every recovered first approach still showed street stairs before station entry.

The experiment uses the separate StairMode kit’s Neuenhagen fixture. It tests 81 artificial origins around one entrance at 10:01:20 CET on 28 December 2026. Each request asks for Fredersdorf on a small S5 graph. Some coordinates lie off the cropped street network.

| Run on the same development graph | Origins with journeys | Origins with an access error |
| --- | ---: | ---: |
| Wheelchair defaults, 45-minute access limit, 40-minute transit search window | 47 | 34 |
| Extend only the transit search window to 90 minutes | 47 | 34 |
| Change only the wheelchair stair time setting from 5 to 1 | 47 | 34 |
| Extend only the access limit to 90 minutes | 59 | 22 |
| Extend only the access limit to six hours | 81 | 0 |
| Disable wheelchair preferences | 81 | 0 |

[Per-point results](evidence/points.csv) also include the original stock 2.10.0 comparison. That release found journeys at all 81 points. The controlled runs above vary settings on a single development build. No source patch is applied.

## One second can change the answer

The default street search checks elapsed time **before** taking the next link. The stop can therefore be reached after the nominal limit.

* At `grid-+0-2`, a street stair consumes 4,023 modeled seconds before entry. A five-second GTFS stair follows. A 4,027-second access limit yields no nearby stop. A 4,028-second limit allows the last 25-second walkway, giving 4,053 seconds in total.
* At `grid--2-1`, a 2,752-second limit selects a station path with stairs. A 2,753-second limit admits three station walkways with 12 fewer cost units. The selected approach takes 114 seconds longer. Both use the same train and encounter street stairs before the station.

See the [24 boundary requests](evidence/cutoffs.csv) and [source analysis](METHOD.md). The [street calculation](evidence/projections.csv) uses a fixed wheelchair stair time factor of 1,000. The configurable factor still affects cost. The separate GTFS staircase has an explicit five-second time.

## Verify locally

Set `STAIRS` to the root of the extracted StairMode kit, containing `field/` and `release/`. Run the offline verification from this folder with Python 3.12.

```sh
python3 -IB replay.py --stairs "$STAIRS"
```

For a fresh run, use JDK 25 and the stock production classpath created by the [build instructions](METHOD.md#fresh-run).

```sh
python3 -IB replay.py --stairs "$STAIRS" --jdk "$JAVA_HOME" \
  --classpath-file "$WORK/cp-before"
```

The six-hour limit is a diagnostic extreme. The 34 additional approaches took **3,108 to 7,960 modeled seconds**. Opening the search to them supplies no evidence of step-free access. These results establish neither a real-world travel time nor a regression across all trips. Do not use this fixture for travel planning.

Tanmay Patil directed the work. OpenAI Codex produced the software, tests, analysis and writing. Independent human review is pending.

**Powered by VBB: [www.vbb.de](https://www.vbb.de/)** · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Map © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright), [ODbL 1.0](https://opendatacommons.org/licenses/odbl/1-0/). [Sources and credits](METHOD.md#sources-and-credits).
