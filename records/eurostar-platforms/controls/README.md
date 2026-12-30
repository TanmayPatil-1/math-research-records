# Can a bus bay hide a rail scheduling error?

Changing a single digit in a fictional rail schedule sends trip `x5` to the wrong track. The released validator flags the unused track. Both warning suppression rules discussed in [#2262](https://github.com/MobilityData/gtfs-validator/issues/2262#issuecomment-8007305470) would hide that clue when an uncoded bus bay shares the station.

These six schedules use fictional data. The [live-feed study](../README.md) asks a separate question about real platform assignments.

## Reproduce

From this directory, use Python 3.11+ and Java 17+ in a writable folder. Supply the unmodified [v9.0.1 CLI JAR](https://github.com/MobilityData/gtfs-validator/releases/download/v9.0.1/gtfs-validator-9.0.1-cli.jar), SHA-256 `59616efa88ea0abe83feb00bc961f925e7ac6ea5629bf5e0ca8a1cc6cc4e2ccb`.

```sh
python3 -IB check.py --jar /path/to/gtfs-validator-9.0.1-cli.jar
```

Compare with [expected.txt](expected.txt). The checker verifies the JAR hash, regenerates the feed bytes, checks all four one-byte edits and calls the released CLI with the date fixed to 2026-12-28 and the update check disabled. Unexpected notices, incomplete IDs, incorrect severity and system errors fail the run. Without a JAR, `python3 -IB check.py` exercises just the generator and simulation. No third-party Python packages are needed.

## What the CLI found

The v9.0.1 column lists every notice returned by the unmodified CLI. Each ID denotes a single `stop_without_stop_time` warning. The last two columns show the warnings that would remain after **simulating** each proposal. For a coded child of station `S`, broad suppression requires a scheduled sibling. Narrow suppression requires a scheduled sibling whose `platform_code` is blank.

| Feed | v9.0.1 | Broad | Narrow |
|---|---|---|---|
| [spare-correct](feeds/spare-correct.zip) | None | None | None |
| [spare-uncoded](feeds/spare-uncoded.zip) | T5 | None | None |
| [spare-coded](feeds/spare-coded.zip) | T5 | None | T5 |
| [rail](feeds/rail.zip) | T1, T2 | None | None |
| [bus](feeds/bus.zip) | T1, T2 | None | None |
| [detached](feeds/detached.zip) | T1, T2 | T1, T2 | T1, T2 |

### A known scheduling error

1. **Correct → uncoded.** In `spare-correct`, route `X` has five rail trips leaving tracks 1–5 and route `L` serves uncoded bus bay `G`. Changing `T5` to `T4` for trip `x5` at sequence 1 in `stop_times.txt` creates `spare-uncoded`. The wrong ID exists. The sole notice points to the missing use of `T5`. Both proposals would remove that clue.
2. **Uncoded → coded.** Adding `A` to `G.platform_code` creates `spare-coded`. The rail error remains identical. The narrower proposal now preserves the warning. The broad proposal still removes it.

### Two controls

3. **Rail → bus.** Only `routes.txt` changes. Route `L` changes from type 2 to 3. The stop, stop-time and location-group inputs used by [the validator](https://github.com/MobilityData/gtfs-validator/blob/037da041e995dd27fff6851a74a964bd205cc610/main/src/main/java/org/mobilitydata/gtfsvalidator/validator/LocationHasStopTimesValidator.java#L61-L92) stay identical. Both proposals suppress `T1` and `T2` in both cases.
4. **Bus → detached.** Remove `S` from `G.parent_station`. Both proposals now preserve both warnings.

One byte means one edit in the uncompressed CSV data. ZIP checksums naturally differ. GTFS defines `route_type` on routes. The tracks have explicit synthetic roles, names and a fare area linked to rail route `X`. A fare link alone cannot prove scheduled service. The two modified `spare` feeds share the same deliberately planted error. These examples say nothing about how often an agency makes that error.
