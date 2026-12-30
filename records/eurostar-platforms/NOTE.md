# What a timing-only filter misses

**Status — EXACT COMPUTATION and INDEPENDENT CROSS-VALIDATION**

The counts below are exact for a selected, finite sample. A second implementation checked the European assignment observations and their grouping. The Massachusetts comparison is a separate control. [Verification](VERIFICATION.md) gives the scope of each check.

## Question and prior work

[MobilityData issue #2262](https://github.com/MobilityData/gtfs-validator/issues/2262) describes how a platform absent from scheduled stop times can still be assigned in real time. The [December 23 proposal](https://github.com/MobilityData/gtfs-validator/issues/2262#issuecomment-8007305470) would suppress the warning when an uncoded sibling appears in the timetable. The [specification](https://github.com/google/transit/blob/68a4380eff479acf29f8feaa48eb002706f1868c/gtfs-realtime/spec/en/reference.md#L204-L235) already describes assignments without predictions.

The empirical question here is how much information a timing filter would remove in these particular bulletins. The [earlier transit record](https://github.com/TanmayPatil-1/math-research-records/blob/5568879cd1b2475b9374eafb219104161c02e759/records/transit-platform-warnings/NOTE.md) showed a different encoding in a different sample. It found four predictions naming flagged platforms through the ordinary `stop_id` field. The present analysis checks explicit assignments and follows the same trip positions through time.

## Finite domain

On December 29, 2026, we requested 47 pairs of full TripUpdates bulletins at five-minute intervals from 06:13:30 through 10:03:30 UTC. Both providers returned all 47, with distinct header times and digests. Eurostar header times span 06:13:15–10:03:15 UTC. We selected Eurostar because an earlier screening observation had a positive join. That observation stays outside the grid. Neither provider was randomly selected.

The relevant warning is `stop_without_stop_time` from GTFS Schedule Validator 9.0.1. For these two schedules there are no referenced location groups. A stop or platform has location type 0 or blank. We subtract direct stop-time references and require exact agreement with every exported warning ID and CSV row, including the header as row 1. The validator also reported four Eurostar time-order errors on separate trips. None of those trips had an assignment in the sample.

## From repeated reports to visits

| Eurostar unit | Count |
|---|---:|
| Stop updates across 47 bulletins | 89,044 |
| Updates with a nonempty assignment, all platforms | 3,267 |
| Assignment rows targeting a warning ID | 2,907 |
| Excluded rows from a canceled trip | 47 |
| Eligible assignment observations | 2,860 |
| Observations marked `NO_DATA` without arrival or departure | 2,587 |
| Observations with a delay field | 273 |
| Distinct trip, date, sequence and assigned ID combinations | 70 |
| Distinct trip, date and sequence combinations | 63 |
| Distinct assigned warning IDs | 7 |

Each eligible row refers to an active, scheduled trip with a unique timetable row at its stop sequence. We check the route if supplied, the service date, the same nonempty station parent, a coded target and an uncoded scheduled stop. Any accompanying `stop_id` must agree with the assignment. The scheduled route is rail. A repeated assignment to the same position in one bulletin would fail the check.

For these rows, `NO_DATA` always came without either timing message. Every other eligible assignment had a scheduled stop relationship and an arrival or departure delay field. Even a delay of zero counts as present. No absolute event time was needed. The comparison asks what would survive a filter that retained only assignment rows with an arrival or departure message. It makes no claim about a specific deployed app.

Of the 70 visit and target combinations, **57** occurred only without predictions. At the visit level, **50 of 63** would disappear completely. Of the seven platform IDs, only `paris_nord_14` disappears entirely. The other six would retain some evidence somewhere in the sample. The denominators answer different questions.

All seven visits that switched IDs have one eligible assignment in every bulletin. One switch first appears at 07:23:15 UTC and six at 09:33:15 UTC. Each visit changes ID once between adjacent samples. The timing filter preserves neither side of five changes and only the later side of two. These are changes in the feed between observations. Their exact effective times are unknown. Simultaneous updates may share a cause, and distinct trip IDs need not represent independent physical trains.

## Two static rules

For a warned, coded station child, the broad proposal accepts any directly scheduled sibling. The narrow proposal accepts an uncoded one. Both simulations preserve the original warning set as the denominator.

| Schedule | Actual warning IDs | Broad would hide | Narrow would hide | Warning IDs observed in eligible explicit assignments |
|---|---:|---:|---:|---:|
| Eurostar | 113 | 113 | 113 | 7 |
| MBTA | 142 | 46 | 45 | 0 |

Eurostar's seven comprise five Paris-Nord and two London St Pancras platforms. In every eligible observation the original scheduled stop really is an uncoded sibling. Nothing in this sample establishes the use or disuse of the remaining 106.

For the MBTA control, MassDOT supplied the schedule and real-time data. Of 260,100 stop updates, none carried an explicit assignment. Forty-four ordinary `stop_id` references named five warning IDs, counting repeats and including added trips. These references stay separate. The Boston window was only 01:13–05:03 local time. **[SHORT_WINDOW_LOWER_BOUND]** The absence of an assignment here cannot establish that an ID is unused.

Scheduled sibling modes come from stop times, trips and `routes.route_type`. Standard `stops.txt` has no route type. For a target with no schedule we infer a possible rail role only when the target's explicit stop areas connect through fare rules to networks with a single route type of 2. We repeat the test separately with the MBTA `vehicle_type` extension. Each identifies the same two broad and ten narrow rail targets with only other qualifying modes. Narrow can discard a coded rail sibling while retaining a bus sibling. These are compatibility diagnostics, with no conclusion about actual operations.

Seven of the ten narrow cases rely solely on labeled rail replacement buses. Limiting the supporting rows to active Dec 29 service, excluding routes explicitly labeled as rail replacements and removing rows with pickup and drop-off both forbidden leaves 38 narrow suppressions, including three inferred rail targets with only other modes. The two Lynn tracks, `ER-0115-01` and `ER-0115-02`, have just one scheduled sibling, busway `14748`. Ten ordinary bus routes still qualify. The [synthetic fixture](evidence/fixture_cross_mode_2262.zip) isolates this failure of inference without requiring any operator-specific field.

## Interpretation

Check explicit assignment data before timing filters. In a static-only review, preserve an inspectable diagnostic and explain that a platform may be assigned later. This is a design recommendation. The audit neither estimates system-wide warning accuracy nor proves an error in the live feed.

[Reproduce](VERIFICATION.md) · [Sources, attribution and rights](NOTICE.md) · [Complete counters](evidence/expected.json)
