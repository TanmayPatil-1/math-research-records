# Review GTFS station pathways offline

Run [station_review.py](station_review.py) with Python 3.12. It uses the standard library and reads selected tables directly from a local ZIP. It makes no network requests, extracts no files and leaves the feed unchanged.

## Try the example

From this folder, run the synthetic example.

```sh
python3 -IB station_review.py fixtures/demo.zip
```

The [expected JSON](fixtures/demo.expected.json) has **eight findings on seven pathways**. The lift `gallery-lift` at record 5 has two findings. Its endpoints have levels `-0.5` and `-4`, and the feed supplies no positive traversal time. Review both the landing labels and any timing assumptions. The difference of 3.5 does not establish a physical floor count.

To save a report, choose a new filename in an existing directory.

```sh
python3 -IB station_review.py feed.zip --output review.json
```

Without `--output`, JSON goes to standard output. The command refuses to overwrite any file. Diagnostics go to standard error. Exit status 0 means the review completed, even with findings. Status 2 indicates unsuitable input or arguments. Status 1 indicates an output problem.

## Read the report

`station-review/1` counts source records. A bidirectional pathway counts once. Separate records for opposite directions count separately. A record number is the logical position in `pathways.txt`, starting with the header at 1. A quoted multiline field belongs to one record. Physically empty lines do not count.

| Rule | What to review |
| --- | --- |
| `STAIR_COUNT` | A mode 2 staircase has a missing, blank or zero count. An omitted count can be valid. [MobilityData GTFS Validator 9.0.1](https://github.com/MobilityData/gtfs-validator/blob/v9.0.1/main/src/main/java/org/mobilitydata/gtfsvalidator/table/GtfsPathwaySchema.java) flags an explicit zero. A negative count indicates a supplied descent. Check the source row and any measured count before changing the data. |
| `LANDING` | A mode 5 lift has a level on an entrance, generic node or boarding area. The tested OpenTripPlanner version can omit that information from instructions. One known endpoint, or two equal indices, cannot determine up or down. |
| `GAP` | A landing candidate has both levels, a difference greater than one and no positive traversal time. This flags a risk when estimating time from the gap. It does not recommend a duration. |

In [the tested OpenTripPlanner revision](https://github.com/opentripplanner/OpenTripPlanner/commit/127720170ecc3486057053b4146a1c3be82bbdc0), the additional wheelchair stairs multiplier depends on a nonzero count. Its effect also depends on traversal time or distance. A mode alone does not create walking time for a zero-length link with coincident endpoints. This tool does not run the router, validate the whole feed or establish physical accessibility.

The `unavailable` list matters. Without `pathways.txt`, no pathway assessment is possible. Without `levels.txt`, stair checks still run and the level rules are unavailable. A header-only table is present with zero rows. Only a stop’s explicit `level_id` is resolved. The report retains trimmed `level_index` strings in `from_level` and `to_level`, using an empty string for an unresolved endpoint. It never inherits a parent’s level. Treat IDs as source data and check sharing terms before distributing a report.

## Accepted input

The checker accepts partial tables so reviewers can work before a feed is complete. For a published schedule the [GTFS reference](https://github.com/MobilityData/gtfs/blob/68a4380eff479acf29f8feaa48eb002706f1868c/gtfs/spec/en/reference.md#pathwaystxt) also requires `is_bidirectional`, positive traversal times if supplied, and a levels table for elevators. Run a full schedule validator separately.

* Place `stops.txt` and any `pathways.txt` and `levels.txt` at the ZIP root with these exact names. Only these members are read. They must be unique, regular, unencrypted and stored or deflated. The archive limit is 512 MiB and 10,000 entries. Selected tables can occupy 32 MiB each and 64 MiB combined after decompression.
* Use UTF-8 CSV with an optional initial BOM, consistent column counts and unique, nonempty headers. Quote fields from their first character. Double embedded quotes. Outer spaces, tabs and line breaks are trimmed after parsing. Empty lines are ignored. Whitespace-only lines and quoted empty fields are records.
* Each table allows 250,000 data rows and 512 columns. Fields allow 65,536 Unicode characters, with 4,096 for the reviewed IDs. Keep IDs unique within each table and supply both pathway endpoints in the stops table. When a level table is present, every supplied stop level must resolve.

| Table | Required columns | Other interpreted columns |
| --- | --- | --- |
| `stops.txt` | `stop_id` | `level_id`, `location_type` (0–4, default 0) |
| `pathways.txt` | `pathway_id`, `from_stop_id`, `to_stop_id`, `pathway_mode` (1–7) | `stair_count`, `traversal_time` |
| `levels.txt` | `level_id`, `level_index` | None |

Types and modes use a single digit. Nonempty counts are signed 32-bit decimal integers. Times use digits only and cannot exceed 2,147,483,647. Level indices allow a sign and a decimal point, including `.5` and `1.`, with a 48-character limit and no exponent. Gap comparisons use exact decimal arithmetic.

## Check for a mapped detour

Pick a `STAIR_COUNT` record from the report. These queries use the start of the stair, its reverse and a new destination respectively.

```sh
python3 -IB detour.py fixtures/demo.zip --record 2
python3 -IB detour.py fixtures/demo.zip --record 2 --reverse
python3 -IB detour.py fixtures/demo.zip --record 2 --to 004
```

The separate [detour command](detour.py) returns JSON on standard output. It considers the complete directed pathway network in the selected ZIP. It does not add street links or implicit parent links. It excludes stairs and escalators of every kind and permits other modes including elevators and gates. Specify `--reverse` only for a two-way selected stair. A destination override changes the target after any reversal.

| Status | Meaning |
| --- | --- |
| `found` | A chain uses the fewest mapped links. A zero-link result means both endpoints are the same. |
| `none` | No directed chain under these rules connects the chosen endpoints. |
| `unavailable` | At least one pathway lacks a recognized direction value. The main report remains usable. |

An invalid record number, unknown target or unsupported input exits with status 2. IDs are strings, including any leading zero. The returned `links` array contains logical record, pathway ID, directed endpoints and mode. A traversed reverse link keeps the original row number and pathway ID.

Python first finds the minimum distance to the destination in the reversed graph. At each step it chooses the earliest source row that decreases that distance by one. The browser uses forward breadth-first search in file order. These give the same deterministic choice among shortest chains. The result cannot establish physical access or travel time.

## Call from Python

When the module is on the Python import path, `review` accepts a filename or path and returns the same dictionary. It raises `ReviewError`, a subclass of `ValueError`, for unsupported input.

```python
from station_review import review
from detour import Network

report = review("fixtures/demo.zip")
print(report["unavailable"])
print(report["counts"])
network = Network("fixtures/demo.zip")
print(network.detour(2, target="004"))
```

Tanmay Patil directed the work. OpenAI Codex produced the software, analysis, tests and writing.
