# Release inventory · December 30, 2026

[SHA256SUMS](SHA256SUMS) covers the files in this record except itself. The repository manifest also covers the checksum file. The observations were collected December 29 UTC.

| Item | What is fixed |
|---|---|
| [Sources](evidence/sources.json) | Per-packet lengths and digests, request and provider timestamps, schedule hashes, resource identifiers and JAR digest |
| [Eurostar schedule](evidence/eurostar.zip) | Original schedule ZIP |
| [Eurostar](evidence/eurostar.pb.xz) and [MBTA](evidence/mbta.pb.xz) | 47 full protobuf messages each, concatenated in grid order and compressed with XZ |
| [MassDOT schedule index](evidence/mbta-index.json.xz) | Derived stop-level projection, reproducible from the linked archive |
| [Validator groups](evidence/validator.json) | Complete target groups and errors for both schedules, and all notices for the [fixture](evidence/fixture_cross_mode_2262.zip) |
| [Assignments](evidence/assignments.csv) and [changes](evidence/changes.csv) | Target-level presence and timing for all 47 slots, and timestamps on both sides of all seven switches |
| [Six synthetic schedules](controls/README.md) | One-byte CSV edits, feed generator, checker and [expected validator output](controls/expected.txt) for the separate controls |
| [Counters](evidence/expected.json) and [replay log](evidence/replay.txt) | Frozen totals, tests and secondary checks |

The [note](NOTE.md) defines the scope. The [guide](VERIFICATION.md) explains how to recheck the evidence. Eurostar and the Massachusetts Department of Transportation (MassDOT) supplied the data under [their respective terms](NOTICE.md).
