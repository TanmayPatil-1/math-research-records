# Which GTFS checks actually ran?

**[Get the report reader](Check-coverage.html)** · [Findings](NOTE.md) · [31 cases](evidence/fixtures.csv) · [Reproduce](REPLAY.md) · [Inventory](FREEZE.md)

On GitHub, open **Check-coverage.html** and choose **Download raw file**. Open the saved file in your browser. The eight example pairs are built in. You can also select a validator report from your computer. The reader works without a server or internet connection.

A transit schedule can pass through a validator with a broken reference and no notices. A second problem is harder to see. A check can report one error, yet miss the next row because an unrelated field is unreadable. This prototype distinguishes checks that ran on some rows from those blocked entirely. It also changes how the validator handles MultiPolygon service zones, license checks and optional data.

[![The offline reader shows four reported notices, three partial checks and twelve blocked checks in the route color example.](reader-example.png)](Check-coverage.html)

## One row to try

Open the reader and switch between **Before fix** and **After fix** in the route color example. In [the first schedule](fixtures/visible_bad.zip), the checker flags poor color contrast on route R. Route Q uses an invalid color, `ZZZZZZ`, on row 3 of `routes.txt`. The report records three partially run checks, including contrast, and twelve blocked checks.

[The second schedule](fixtures/visible_fixed.zip) changes just that cell to `222222`. The report now flags poor contrast on **both** routes and a duplicate route name. The input repair makes the second problem visible. Matching a code to a blocked validator alone cannot prove a defect in the feed.

The reader accepts a GTFS Validator report, JSON from standard output, or a file-mode text log. It works locally without network access. A dash means the file does not establish a count. Export CSV respects your filter and omits sample values. The reader does not run the Java validator or edit feeds.

## What changed on identical inputs

Two builds read the same 31 synthetic schedules. Across 124 CLI invocations, both modes agreed with the Java loader on every saved notice, sample and count. Counting each schedule once per build, the original emitted 76 notices and the candidate emitted 85. The nine additions occurred on four inputs. All previously reported notices remained unchanged.

| Fixture | Original → candidate | New information |
| --- | ---: | --- |
| [Open zone boundary](fixtures/broken_ring.zip) | 0 → 1 | A MultiPolygon ring on feature Z fails to close. |
| [Broken location ID](fixtures/typo_wrapped.zip) | 0 → 1 | Row 2 of `stop_times.txt` refers to a missing location. |
| [Bad latitude and license](fixtures/spdx_bad_stop.zip) | 1 → 2 | The independent license check rejects `Not-A-License`. |
| [Mixed license errors](fixtures/mixed_bad_stop.zip) | 1 → 7 | Six license findings appear alongside the latitude error. |

The new report fields record partial checks on 12 of the 31 schedules and blocked checks on 19. Those groups overlap. The count of blocked checks is a count of validator classes. One class may emit several codes, and multiple classes can emit the same code.

## What happened on archived schedules

We replayed 87 distinct schedule archives from two existing collections. All per-code totals, severities and hashes of the reported samples matched across builds, covering 170,275 notice occurrences per build. Five schedules went from unreadable location tables to 229 parsed features in total. On these samples the benefit is better coverage information. **No new notices appeared in the archives.**

| Schedule snapshot | Location table after changes | Blocked checks before → after | Partial checks after |
| --- | ---: | ---: | ---: |
| mdb-2185 · Senior Resource Development Agency | Still unreadable | 7 → 5 | 0 |
| mdb-2443 · RADAR | 129 | 7 → 0 | 0 |
| mdb-3473 · Sunny Valley Transit, demo | 2 | 10 → 5 | 2 |
| mdb-3529 · Metro Transit | 9 | 7 → 0 | 0 |
| tdg-81394 · Région des Pays de la Loire | 75 | 7 → 0 | 0 |
| tdg-81648 · Oise Mobilité | 14 | 7 → 0 | 0 |
| Other 81 | Unchanged | 0 → 0 | 0 |
| **Total** | **229 newly parsed** | **45 → 10** | **2** |

The reduction combines checks able to run and rules that have no applicable input. A reduction of 35 entries does not establish 35 new executions. Both partial checks on the demo concern booking rules. The [field records](evidence/field.json) include code and severity counts, sample hashes, logged class names and the candidate maps. The input lists identify snapshots by hash. The collections overlap, include a demo, and do not support estimates of prevalence or claims about current operator data.

## Engineering checks and limits

- The [test aggregation audit](../gtfs-test-aggregation/README.md) isolates the missing module. The [aggregate test repair](patches/restore-processor-tests.patch) removes a stray empty project that displaced `:processor:tests`. The repaired build selected all 18 requested projects correctly and passed [1,413 tests across 11 test modules](evidence/junit.csv), including 62 from that module. The three new report cases include a mixed-row test that failed without the final change.
- Four direct loader runs of the 31 inputs cover the original build, the combined changes before the final reporting patch, and the final build with one and three threads. Reporting alone left the observed loader data unchanged. A separate [reference catalogue](notice-catalogue/README.md) covers 231 class/code pairs across 156 validators and 153 unique notice codes. The recorded catalogue was observed across multiple test inputs. Any one input exercises only a subset.
- The optional JSON fields are `skippedNoticeCodesByValidator` and `partiallyCheckedNoticeCodesByValidator`. Empty groups are omitted. HTML and file-mode logs identify the groups separately. The public loader accessor for partially run checks leaves the existing reason enum unchanged.
- Coverage describes recorded parsing effects, rather than an exhaustive trace of every method. Missing headers, early termination, optional data, custom providers and unmapped checks can produce incomplete or conservative lists. Partial coverage gives no row-by-row execution guarantee. Parsed geometry does not certify geographic accuracy. The license rule still requires usable license input.
- These are proposed changes against [MobilityData/gtfs-validator at 037da04](https://github.com/MobilityData/gtfs-validator/tree/037da041e995dd27fff6851a74a964bd205cc610). Related discussions include [#1537](https://github.com/MobilityData/gtfs-validator/issues/1537), [#1536](https://github.com/MobilityData/gtfs-validator/issues/1536) and [#1485](https://github.com/MobilityData/gtfs-validator/issues/1485). No upstream submission, acceptance or deployment is implied.

Tanmay Patil directed this work. OpenAI Codex produced the code, tests, analysis, proofs and writing. The original validator belongs to MobilityData and its contributors under [Apache 2.0](upstream/LICENSE). The separate [test fixture](upstream/2294.patch) is by davidgamez from [PR #2294](https://github.com/MobilityData/gtfs-validator/pull/2294). Schedule providers retain their rights.

