# Release inventory · 1 January 2027

[SHA256SUMS](SHA256SUMS) covers every other file under this record. The repository manifest also covers the checksum file. The [notice catalogue](notice-catalogue/README.md) has its own nested checksum list.

| Material | Verification scope |
| --- | --- |
| [Source rebuild](rebuild.py), [patch order](sequence.txt) and [diffs](patches) | Pinned source digest, 16 initial patches and the two reporting diffs |
| [Build pairs](evidence/builds.csv), [logs](evidence/gradle.zip) and [methods](evidence/junit.csv) | Raw and member-content digests, focused failure and passing aggregate |
| [31 schedule digests](evidence/fixtures.csv) and [CLI captures](evidence/runs.zip) | Seven files per build and fixture plus two binary hashes. Filesystem roots normalized under `/review/` |
| [Loader probe](ObserveCoverage.java) and [production mapping](MapCheck.java) | Four loader comparisons and the production copy of the code catalogue |
| [Archive comparison](evidence/field.json) | 87 pinned input hashes across two source lists, per-code counts and sample digests |
| [Reader](Check-coverage.html) and [tests](check-reader.cjs) | Single-file export reconstructed by [viewer.py](viewer.py). [Preview](reader-example.png) from Chromium |
| [Verification](verify.py) and [20 controls](test_controls.py) | Offline consistency and deliberate evidence changes |

Read the [scope](NOTE.md), [verification guide](REPLAY.md) and [attribution](NOTICE.md). No provider archives, compiled JARs or dependency caches are included.
