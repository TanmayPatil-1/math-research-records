# When a rail update names a platform missing from the timetable

**Status: EXACT COMPUTATION and INDEPENDENT CROSS-VALIDATION**

**29 December 2026 · Finland · Three full TripUpdates bulletins**

Source: [Fintraffic / digitraffic.fi](https://www.digitraffic.fi/en/railway-traffic/#gtfs), license [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See the [data transformations](NOTICE.md).

## One visit in detail

Train 8404 had a scheduled departure from Koivuhovi at 05:17 local time. Its trip ID was `8404_20270214`, its service date was `20261229` and the stop sequence was 8. The first saved bulletin reported `KVH_4` in `stop_id`. The schedule uses `KVH_2` for that visit and has no row for `KVH_4` in `stops.txt`.

Two other records give this discrepancy context.

- The train history version identified by the update reports commercial track 4 at Koivuhovi for that scheduled departure.
- The NeTEx timetable assigns the scheduled visit to `KVH-2`. The shared catalogue contains both `KVH-2` and `KVH-4`, linked to different quay references. A quay is a boarding location in this format.

A consumer that looks up the direct ID in this GTFS stop list gets no match. A consumer that uses the trip and sequence can still identify the scheduled visit. Whether a particular app would show a platform, use a fallback or ignore the update requires testing that app.

## Counts from the fixed sample

| Feed header time, UTC | Entities | Stop updates | Explicit assignments | Direct IDs absent from stop list | Blank direct IDs |
|---|---:|---:|---:|---:|---:|
| 03:20:48 | 40 | 393 | 37 | 9 | 2 |
| 03:21:48 | 42 | 398 | 37 | 8 | 2 |
| 03:26:48 | 48 | 434 | 42 | 6 | 3 |
| Total across bulletins | 130 | 1,225 | 116 | 23 | 7 |

All 1,225 rows matched scheduled visits. Of these, 1,171 identified the scheduled stop directly or by assignment and 24 identified another platform at the same station. The remaining 30 are [listed individually](evidence/observations.json). All 116 nonempty `assigned_stop_id` fields resolved. The 23 unmatched references came from `stop_id`.

Counting each combination of trip ID, service date, stop sequence and missing ID once reduces those 23 rows to **11 calls on four trains**. Each combination corresponds to one distinct trip, date and sequence in this sample. These were opportunistic snapshots, so the counts measure neither frequency over a day nor passenger impact.

| Station | Scheduled → reported | Candidate NeTEx quay for reported code | Distinct calls |
|---|---|---|---:|
| Kera | `KEA_1` → `KEA_3` | `FSR:Quay:101149` | 2 |
| Kera | `KEA_2` → `KEA_4` | `FSR:Quay:101150` | 2 |
| Kilo | `KIL_1` → `KIL_3` | `FSR:Quay:751` | 2 |
| Kilo | `KIL_2` → `KIL_4` | `FSR:Quay:754` | 2 |
| Koivuhovi | `KVH_1` → `KVH_3` | `FSR:Quay:844` | 2 |
| Koivuhovi | `KVH_2` → `KVH_4` | `FSR:Quay:841` | 1 |

The [comparison CSV](evidence/calls.csv) contains both quay references for each call. The alternative is a catalogue match based on the station code, name and track suffix. It is not an official crosswalk between formats or proof of where a train physically stopped.

The seven blank fields were present, zero-length strings at sequence 1. They represent three distinct first departures. Train 22 at Rovaniemi was 11 seconds early, 8404 at Kirkkonummi was 8 seconds early and 8811 at Helsinki was 5 seconds early. The archived actual departure times reproduce these differences, and the arrival and departure delays in the bulletins agree. The station and sequence are recoverable. The blank field alone does not prove a lost assignment.

## How the checks fit together

1. [Fintraffic's documentation](https://www.digitraffic.fi/en/railway-traffic/#gtfs) specifies `gtfs-passenger-stops.zip` for matching real-time stop sequences. The live download and [dated copy](https://rata.digitraffic.fi/api/v1/trains/gtfs-passenger-stops.zip?on_date=2026-12-29) were byte-identical. The schedule version is `2026-12-29T02:36:07.173Z`, with 758 stop or station IDs and 161,936 stop-time rows.
2. [Railcheck](railcheck.py) matches the trip and service date, applies calendar exceptions and looks up the stop sequence. [A separate SQLite join](verify.py) checks all 1,225 classifications and the selected row fields. Both Python paths use the same protobuf bindings and the same inputs. The browser's separately written wire reader and CSV parser reproduce the ID lookups and the common fields in all 1,225 rows. It does not perform the calendar join.
3. [Train histories](evidence/history.json) for six trains supplied nine versions. Match the train number and version in `entity.id`, then the service date, station and scheduled departure time. For the 23 missing references, the station code and commercial track reproduce the reported ID. For the seven blank fields, the check uses the actual departure time. Live delay estimates at intermediate stations are outside this comparison.
4. [The NeTEx check](check_netex.py) selects the line L journey for that Tuesday, checks the calendar period and absence of a dated override, and follows each journey's pattern and passing-time references. All 11 scheduled tracks and departure times agree with GTFS. Each alternative code has its own `PassengerStopAssignment` and `QuayRef` in the shared catalogue. These sources share a publisher. Cross-validation means agreement of the specified computations, with no independent human review.

## What a feed maintainer can test

A static check can establish that the platforms in a schedule have stop times. A separate check can catch real-time references to IDs that the schedule never lists. For this full schedule, the [static validator](VERIFICATION.md#static-validator-control) recorded no errors or `stop_without_stop_time` notices. It did report other warnings.

The upstream [schedule generator](https://github.com/tmfg/digitraffic-rail/blob/241312b28b89f7107ad73fe196d0404cc1e6fde1/AvoinDataUpdater/src/main/java/fi/livi/rata/avoindata/updater/service/gtfs/GTFSService.java#L122-L145) filters its candidate list to stops used in scheduled trips and their stations [before writing the feed](https://github.com/tmfg/digitraffic-rail/blob/241312b28b89f7107ad73fe196d0404cc1e6fde1/AvoinDataUpdater/src/main/java/fi/livi/rata/avoindata/updater/service/gtfs/GTFSService.java#L190-L204). The sample does not reveal whether the six IDs reached that filter. A maintainer could compare the incoming candidate list, the retained IDs and the real-time output for these three stations.

Separately, [the proposed Java patch](patch/README.md) fixes two reproducible losses of already constructed assignments in a pinned source revision. The observed blank first stops are consistent with one code path. The internal flags and deployed revision are unknown. The patch does not repair the six missing static IDs, and the bulletins cannot reveal which updates were never emitted.
