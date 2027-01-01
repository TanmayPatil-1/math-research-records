# Release inventory · 1 January 2027

[SHA256SUMS](SHA256SUMS) covers every other file under this record. The repository manifest also covers the checksum file. The main observations were taken on December 31 UTC.

| Evidence | Purpose |
| --- | --- |
| [Source pins](evidence/master.csv) and [input files](upstream) | Seven build and workflow file identities at the pinned revision |
| [First run](evidence/runs.zip) and [replay](evidence/replay.zip) | Gradle logs, aggregate counters and direct module results for the controlled failure |
| [62 methods](evidence/methods.csv) | Method identities with original, direct, corrected and restored outcomes |
| [Minimal build](minimal) and [four results](evidence/mini.json) | Two-test example with a separate dependency group as a control |
| [Guard](check-aggregation.gradle) and [outcomes](evidence/guard.json) | Direct project requests compared with selected components |
| [Patches](patches) | Test aggregation and optional report retention as separate proposed changes |

See the [note](NOTE.md), [replay instructions](REPLAY.md) and [source credits](NOTICE.md). There is no compiled upstream binary in the record.
