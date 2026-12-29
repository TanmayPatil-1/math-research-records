# A scheduled bus bay can hide a rail platform warning

The Massachusetts Department of Transportation (MassDOT) provided the schedule data. [Sources and terms](../NOTICE.md).

[MobilityData issue #2262](https://github.com/MobilityData/gtfs-validator/issues/2262) asks when to suppress a warning for a platform with no scheduled stops. One proposal looks for any scheduled sibling at the same station. A [second proposal](https://github.com/MobilityData/gtfs-validator/issues/2262#issuecomment-8007305470) requires a scheduled sibling without a platform code.

**Both rules would hide two rail warnings at Lynn based solely on the busway.** In the MBTA schedule whose archive starts December 17, 2026, tracks `ER-0115-01` and `ER-0115-02` have no scheduled stop times. Their only scheduled sibling without a platform code is `14748`, a bus stop. A schedule alone cannot tell us whether a real-time feed assigns trains to either track.

This example motivates a regression test. If an unassigned train platform shares a station with a scheduled bus bay, should the bus bay be enough to erase the warning? A reasonable interim choice is to keep the notice visible when all the qualifying siblings serve different modes. Unknown modes need a separate decision. Information about a platform's mode is optional in many feeds.

## Four archived schedules

The unit in this table is a single stop ID within an archive. The date is the start of the schedule's archived service range. **Broad** and **narrow** count warnings each proposal would suppress. **Different mode** counts the subset of narrow cases for which no qualifying sibling has a matching scheduled trip mode.

| Archive start | Official warnings | Broad | Narrow | Different mode | Only bus service qualifies |
| --- | ---: | ---: | ---: | ---: | ---: |
| [2026-05-29](https://cdn.mbtace.com/archive/20260529.zip) | 138 | 46 | 46 | 10 | 9 |
| [2026-08-30](https://cdn.mbtace.com/archive/20260830.zip) | 141 | 46 | 44 | 10 | 9 |
| [2026-11-30](https://cdn.mbtace.com/archive/20261130.zip) | 141 | 45 | 44 | 10 | 9 |
| [2026-12-17](https://cdn.mbtace.com/archive/20261217.zip) | 142 | 46 | 45 | 10 | 9 |

All four archives contain the [same ten rail platform IDs](mismatch-ids.txt) across seven stations. For nine, only buses qualify. At Braintree, bus and subway service qualify. The same platforms recur. Counting them once per snapshot would overstate the number of affected places.

The current validator issued the warnings in the second column. The other columns model proposals. No policy has been applied to the validator or agency feeds. No claim is made about actual platform use, false-positive rates, passenger impact or performance in other agencies.

## Try it in under a minute

Extract the package. From this folder, use Python 3.11 or later. The following commands use the standard library and run offline.

```sh
python3 -IB replay.py
python3 -IB test_audit.py
```

The first command constructs a tiny fictional schedule. Expect four warnings in the reconstructed baseline, three affected by the broad rule, two by the narrow one and one involving different modes. It prints `official+SQL=skipped` until you supply the validator. The second runs nine regression tests, including a deliberately altered result with unchanged counts.

To inspect the individual examples in a new directory, run the following with the paths adjusted to the script location.

```sh
python3 -IB example.py sample.zip
python3 -IB audit.py sample.zip --details
```

| Synthetic stop | Directly scheduled sibling | Broad suppresses | Narrow suppresses |
| --- | --- | --- | --- |
| M-1, rail | Uncoded bus bay | Yes | Yes |
| G-1, rail | Uncoded railway stop | Yes | Yes |
| P-1, rail | Coded rail platform | Yes | No |
| U-1, rail | None | No | No |

## Full comparison with the official validator

The following download is optional. The [source list](sources.json) pins the official Java CLI and MBTA ZIPs by SHA-256. The fetch step checks the digests. A separate command runs the validator with its update check disabled. The full run needs Python 3.11+, Java 21, about 179 MB of downloads, space for temporary reports and enough memory for a 5 GiB Java heap. Use a local directory that supports hard links.

```sh
python3 -IB fetch.py data --jar --all
python3 -IB replay.py --data data --jar data/validator.jar
```

For a smaller check, replace `--all` with `--snapshot 20261217` in the first command and append `--snapshot 20261217` to the second. To check only the synthetic example with Java, omit `--all` in the first command and `--data data` in the second. Downloaded archives and the validator are outside this package.

[Method and limitations](VERIFICATION.md) · [Recorded outputs](replay.txt) · [Input metadata](sources.json) · [Expected results](expected.json)

Tanmay Patil directed the work. OpenAI Codex generated the analysis, tests and writing. The original issue and proposal belong to their respective contributors. The work is independent of MobilityData and the MBTA. No endorsement, maintainer acceptance or independent human review is claimed.
