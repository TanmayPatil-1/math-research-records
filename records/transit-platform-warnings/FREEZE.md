# Release inventory

Frozen December 29, 2026 UTC. This directory contains a reproducible audit of one bulletin and a separate comparison of four schedules. The Massachusetts Department of Transportation (MassDOT) provided the schedule and real-time data. See [sources and licensing](NOTICE.md) before reusing them.

| Material | Contents |
| --- | --- |
| [Main finding](NOTE.md) and [one-page brief](brief.pdf) | Claim, example, scope and limits |
| [Source list](evidence/sources.json) | Download timestamps, source URLs, feed version, input digests and schedule counts |
| [JSON](evidence/trips.json.gz) and [Protocol Buffer](evidence/trips.pb.gz) | Two losslessly compressed representations of the same real-time bulletin |
| [Warnings](evidence/warnings.json) and [schedule extract](evidence/schedule-extract.json) | Complete selected warning group and the schedule fields needed to check the six references |
| [Expected records](evidence/expected.json) and [run log](evidence/replay.txt) | Six decisions and the verified terminal output |
| [Verification guide](VERIFICATION.md) | Methods and commands for the offline, full-schedule, official and SQL checks |
| [Earlier schedules](static/README.md) | Separate inputs, tests, small synthetic example and recorded comparison of the two proposals |

The full GTFS ZIP archives and Java executable are fetched separately. Their sources and digests appear in [the real-time study metadata](evidence/sources.json) and [the static study metadata](static/sources.json). These are versioned inputs and may change at the source.

[SHA256SUMS](SHA256SUMS) covers every other file in this directory and its subdirectories at release. Verify from this folder with `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS. The repository manifest also covers this checksum list.
