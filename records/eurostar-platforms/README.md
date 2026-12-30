# A platform assignment can change without a time prediction

At Paris-Nord, Eurostar trip `9423-1229` was scheduled at the general stop `paris_nord`. The live feed switched its first stop from platform **10** to **7**. Both messages said `NO_DATA`. A reader that drops updates without an arrival or departure prediction would miss the change entirely.

| Feed timestamp on 29 December 2026, UTC | Trip | Stop sequence | Assigned stop ID | Timing |
|---|---|---:|---|---|
| 07:18:15 | `9423-1229` | 1 | `paris_nord_10` | `NO_DATA` |
| 07:23:15 | `9423-1229` | 1 | `paris_nord_7` | `NO_DATA` |

The [GTFS Realtime specification](https://github.com/google/transit/blob/68a4380eff479acf29f8feaa48eb002706f1868c/gtfs-realtime/spec/en/reference.md#L235) explicitly allows this combination. **Check `assigned_stop_id` before filtering on timing.** Keep the platform and prediction as separate pieces of information.

## What the sample showed

We examined platforms that the schedule validator flagged for having no stop times. In 47 Eurostar bulletins, seven of those platform IDs received explicit assignments at **63 scheduled visits**. A visit is one trip, service date and stop sequence.

- **50 of 63** visits carried only `NO_DATA` in the matching assignment updates. A timing filter would lose all assignment evidence for them.
- **Seven** visits changed assigned platform. Five never carried a timing prediction in the matching updates. The other two included a delay only after the switch.
- Six changes first appeared in the same bulletin. A batch update could account for the clustering. The data describe published IDs. Actual train movements and boarding are unknown.

![Platform codes before and after each of seven changes at Paris-Nord. Five visits have no timing field throughout. The other two include a delay after the switch.](changes.svg)

[Seven changes with timestamps](evidence/changes.csv) · [All 70 visit and platform combinations](evidence/assignments.csv) · [Methods and limits](NOTE.md)

## Why a static validator still needs care

Both proposed rules in [MobilityData #2262](https://github.com/MobilityData/gtfs-validator/issues/2262) would suppress the seven warnings above. Both would also suppress two rail warnings at Lynn, Massachusetts, solely because the station has a scheduled busway. A scheduled sibling can be a clue. It cannot establish that a live platform assignment exists.

[Six synthetic schedules](controls/README.md) test a known error. Change one digit in a rail trip from track `T5` to `T4`. The validator's only warning flags the now unused `T5`. Both proposed rules would hide that warning because a bus bay at the station has no platform code. Giving the bus bay a code restores the warning under the narrower rule, even though the rail trip is unchanged.

An [earlier MBTA audit](https://github.com/TanmayPatil-1/math-research-records/blob/5568879cd1b2475b9374eafb219104161c02e759/records/transit-platform-warnings/README.md) studied direct `stop_id` references. This study tests the separate, experimental `stop_time_properties.assigned_stop_id` field and follows assignments across successive bulletins.

## Replay locally

From this directory, run Python 3.11 or newer. The basic replay uses the standard library and the included evidence. It works offline.

```sh
python3 -IB check.py
python3 -IB test_check.py
```

[Verification options](VERIFICATION.md) include a separate SQLite and protobuf calculation, the full MBTA schedule and a Java validator replay. See the [file inventory](FREEZE.md) and [data terms](NOTICE.md).

Eurostar and the Massachusetts Department of Transportation (MassDOT) provided the transit data. Tanmay Patil directed the work. OpenAI Codex wrote the code and documentation and ran the checks. No independent human review, operator endorsement or software adoption is claimed.
