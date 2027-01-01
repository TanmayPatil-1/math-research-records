# Elevator direction and route cost in Edmonton and Sofia

**Keep routing costs unchanged when restoring elevator directions.** In Sofia, using the full level-index gap for untimed elevator rides adds 140 seconds to one modeled wheelchair approach under the application defaults. A faster direct street request switches from an elevator to stairs in the same timing experiment. Restoring level annotations separately avoids both changes.

This independent replay supports the companion OpenTripPlanner mainline elevator review at [commit 1277201](https://github.com/opentripplanner/OpenTripPlanner/commit/127720170ecc3486057053b4146a1c3be82bbdc0). It uses station pathways from two unmodified schedule snapshots observed on January 1, 2027. Each comparison concerns a local station graph. It makes no claim about an installed planner, a specific rider, live elevator status or measured travel times.

Contains information licensed under the [Open Government Licence – City of Edmonton](https://data.edmonton.ca/stories/s/City-of-Edmonton-Open-Data-Terms-of-Use/msh8-if28/). The other schedule was published by the [Sofia Urban Mobility Centre](https://www.sofiatraffic.bg/en/info-center/gtfs-danni). [Credits and reuse limits](NOTICE.md) apply.

## What changed

The GTFS import has the level at each landing. The graph builder originally looked only in the regular-stop index, losing levels at generic nodes, entrances and boarding areas. The proposed patch keeps the earlier calculation of hop cost and retrieves the missed levels for annotations. A separate experimental build uses the new lookup for both annotations and fallback timing.

| Directed elevator movements | Edmonton | Sofia |
| --- | ---: | ---: |
| Movements, counting each travel direction | 112 | 36 |
| With no traversal time supplied | 54 | 36 |
| Original direction unknown | 112 | 36 |
| Proposed up / down / still unknown | 49 / 49 / 14 | 18 / 18 / 0 |
| Endpoint labels present before → proposed | 62 → 224 | 20 → 72 |
| Travel times changed by proposed fix | 0 | 0 |
| Travel times changed by timing experiment | 22 | 36 |

The remaining 14 unknown directions have equal indices at both ends. Sofia supplies no level names. Its recovered labels are numeric fallbacks. A label or a relative index does not establish how many physical floors the elevator crosses.

### Sofia shows why request settings matter

For both directions between entrance `SU_E1` and platform `M8`, the original and proposed builds chose elevator `SU19`. Its two generic landings have indices −8 and −16. The parallel stairs `SU18` have no step count. OTP gives those stairs an accessibility penalty. Its extra stair multiplier requires a nonzero count.

| Wheelchair-enabled station search | Original | Proposed | Experimental timing |
| --- | ---: | ---: | ---: |
| Application defaults, 1.0 m/s | 157.339 s | 157.339 s | 297.339 s |
| Selected link at 1.0 m/s | Elevator | Elevator | Elevator |
| Direct street request, 1.33 m/s | 145.592 s | 145.592 s | 44.951 s |
| Selected link at 1.33 m/s | Elevator | Elevator | Stairs |
| Exclude stairs and escalators at 1.33 m/s | 145.592 s | 145.592 s | 285.592 s |

At 1.0 m/s the timing experiment changes 46 elapsed times across 566 directed entrance–platform queries, with **no change to selected links**. At 1.33 m/s the same experiment replaces one elevator with stairs in 16 paths. Fourteen already include another stairway. Only the two directions above gain their first stairway. The proposed annotation change preserves every selected path and time at both speeds.

**A separate issue remains.** Of 44 directions with a route excluding stairs and escalators, the original and proposed builds choose stairs in two at both speeds, between `OM_E1` and `M308`. None of the tested metro trips carries an affirmative wheelchair flag. Both request types test a station graph with explicit endpoints. The application setting uses the production request mapper. Neither station test includes timetable routing or a physical accessibility check.

### Edmonton provides an offline check

At Clareview, `Clv-04` joins two generic nodes. The proposed instructions say up from Concourse Level to Station Level and down on the return. The model keeps 110 seconds in either direction. At Belvedere, two consecutive untimed elevators keep the modeled route at 220 seconds. The experiment increases it to 260 seconds.

At either speed, 258 of 432 directed entrance–platform queries had a route when explicitly excluding stairs and escalators. The experiment increased 34 durations across five stations and changed no selected paths. Of those 34 directions, 27 also had a scheduled pickup or drop-off of the relevant kind on both service days examined. No timetable was used in the station search.

## Run locally

From this directory with Python 3.12, run the following command. No downloads or third-party Python libraries are required.

```sh
python3 -IB replay.py
```

This checks all included file hashes, recreates the catalogue selection, recomputes the Edmonton results and verifies the companion Java traces. Sofia source data and Java traces are excluded. To recompute its results, supply the [pinned Sofia ZIP](https://files.mobilitydatabase.org/mdb-2848/latest.zip?generation=1798770797354368) if still available. The script checks the full archive hash first.

```sh
python3 -IB replay.py --sofia /path/to/sofia.zip
```

Additional local options, input pins and the analytic checks are in [METHOD.md](METHOD.md). The companion review contains the proposed patch and three portable synthetic controls for the missing stair count.

| Evidence | Contents |
| --- | --- |
| [Edmonton summary](evidence/edmonton.json) · [Sofia summary](evidence/sofia.json) | Proposed and experimental effects by search setting |
| [Elevator directions](evidence/elevators.csv) · [Direct requests](evidence/queries.csv) · [Mapped requests](evidence/mapped_queries.csv) | Edmonton source record numbers, labels, times, paths and weights |
| [Stations](evidence/stations.csv) · [Service](evidence/service.csv) | Edmonton counts and schedule checks for January 1 and 4 |
| [Screen](evidence/screen.csv) · [Source pins](data/sources.json) | Thirteen selected public listings, including one auxiliary file |
| [Validation](evidence/validation.json) | Full-feed validator counts and caveats for both snapshots |
