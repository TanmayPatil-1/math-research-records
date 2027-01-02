# Which steps hide a station stair?

At S Neuenhagen (b Berlin), a walking request from the coordinates of entrance `000300817015` returns **161 m in one station instruction**. The selected route actually includes three staircases. None of the three carries a step count. The proposed directions change marks all three on the existing route.

| Inbound sequence | Metres | GTFS pathway |
| --- | ---: | --- |
| Walkway | 30 | 265352 |
| Stair | 11 | 265315 |
| Walkway | 51 | 265322 |
| Stair | 11 | 265312 |
| Walkway | 16 | 265330 |
| Stair | 7 | 139053 |
| Walkway | 35 | 138988 |

The local model gives 117 seconds and a walk cost of 236 in both builds. Both choose S5 trip `314853876` at 10:22:54 CET on 28 December 2026. Each new staircase feature has direction `UNKNOWN`.

## Read the evidence

Use Python 3.12 in this folder. Point `STAIRS` to the root of the extracted [StairMode edition](https://github.com/TanmayPatil-1/math-research-records/tree/3b49ade0e1dbd1b87d9728a9e2043b3cbf2f6bd1/records/otp-stair-mode). The verifier checks the listed files against its pinned manifest, then imports the study’s Python helpers. Use a trusted extraction.

```sh
python3 -IB compare.py --stairs "$STAIRS" --case enter-000300817015-walk
python3 -IB compare.py --stairs "$STAIRS" --case grid--2-1
```

The same script verifies all saved results without Java. The optional case name prints the first journey and its instructions.

| Example | What to inspect |
| --- | --- |
| `grid--2-1` | A wheelchair search with stairs. Compare the 19.8 m street stair before entry with the separate 7 m station stair between a 26 m and a 35 m walkway. |
| `gate-chair` | Three station walkways total 224 m. There is no station stair to mark here. |
| `gate-walk` | A 7 m stair previously counted as part of the entrance step. |
| `reverse-walk` | A 35 m walkway, then a 7 m stair before the exit. |
| `north-walk` | A short street stair precedes the entrance and a station stair follows. |

[Changed first journeys](evidence/changes.csv) lists the affected request keys, path IDs in order, stair IDs and first trip. The [summary](evidence/summary.json) gives the counts and response digests. The requests overlap by design. They do not represent independent riders.

## What was compared

The **before** build already includes the stair mode routing patch. The **after** build adds the instruction change. Each uses two freshly built graphs from the [same fixture](https://github.com/TanmayPatil-1/math-research-records/tree/3b49ade0e1dbd1b87d9728a9e2043b3cbf2f6bd1/records/otp-stair-mode/field/inputs). The ordinary graph keeps the published sign fields. On the diagnostic graph the only edit to the GTFS tables is to set each pathway’s `signposted_as` to `trace-` followed by its pathway ID. These artificial signs make the selected links observable.

The 2,109 requests per graph consist of 1,389 standard requests, 441 close starts, 243 additional grid cases and 36 entrance controls. The extra grid cases use the original 81 coordinates for returning wheelchair trips and ordinary walking in each direction. The entrance controls use the coordinates of each of the nine GTFS entrances with and without wheelchair routing, both ways. The route can use a different entrance from the one at the query coordinates. All trips use the local schedule projection for 28 December 2026. The queries use the original GraphQL selection plus `legGeometry { length points }`.

| Per graph | Count |
| --- | ---: |
| Requests returning two journeys | 2,039 |
| Requests returning an error | 70 |
| Returned itineraries | 4,078 |
| Walking legs, including both options | 4,074 |
| Walking legs with station stairs | 372 |
| Other walking legs | 3,702 |
| Station stair occurrences, counting multiple stairs in one leg | 396 |

The [verifier](compare.py) matches all 2,283 original ordinary and trace replies after dropping the newly requested geometry field. Across the four graphs it compares every returned field outside `steps`, including the entire encoded geometry, boarding trip, scheduled times, leg costs, total costs, departure window and errors. Each train is checked against the retained timetable.

It also checks the instructions. Each sign must identify the next GTFS link at the expected coordinate and cover its stated distance. The chain must connect the entrance and platform, agree with the encoded station portion of the walk, and add up to the station instruction length. At each station stair the new feature must start at the correct cumulative distance and coordinate, cover only that stair, and report unknown direction. All six mode-2 rows are observed. The comparison preserves street instructions outside the entrance, the entrance feature, diagnostic signs and every walkway-only walk. These checks include both offered journeys.

These are modeled responses on a cropped network. The test does not show whether a passenger could use these stairs or whether an app will display the feature. A wheelchair request can still contain stairs.

## Rebuild the graphs

With JDK 25 and both production classpath files prepared, run from this folder.

```sh
python3 -IB compare.py --stairs "$STAIRS" --jdk "$JAVA_HOME" \
  --before-cp-file "$CP_MODE" --after-cp-file "$CP_PLUS"
```

The [live runner](live.py) launches four loopback-only servers in sequence. It submits 8,436 requests and compares all four response maps with the recorded values. The temporary workspace is removed on exit. Add `--out` with a new path outside both kits to keep the graphs, logs and replies. The SHA-256 values in the summary use UTF-8 JSON, sorted keys, no ASCII escaping, compact separators and no final newline. The query is encoded as a JSON string for its digest.

Tanmay Patil directed the work. OpenAI Codex produced the software, tests, analysis and writing. Independent human review is pending.

**Powered by VBB: [www.vbb.de](https://www.vbb.de/)** · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Map © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright), [ODbL 1.0](https://opendatacommons.org/licenses/odbl/1-0/). [Sources and terms](https://github.com/TanmayPatil-1/math-research-records/blob/3b49ade0e1dbd1b87d9728a9e2043b3cbf2f6bd1/records/otp-stair-mode/field/NOTICE.md).
