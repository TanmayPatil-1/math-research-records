# How a transit schedule can hide a second error

**Verification status — EXACT COMPUTATION** on the finite inputs listed below. Recorded January 1, 2027. [Reader and overview](README.md) · [Replay instructions](REPLAY.md) · [Source and credit](NOTICE.md)

## Two questions that require different tests

**What happens when a feed editor repairs one field?** In [the first example](fixtures/visible_bad.zip), row 3 of `routes.txt` contains an invalid color. The route contrast check still runs on row 2. Since another row could not be read, a contrast notice is both a real finding and a possible gap. Correcting that one value reveals another contrast problem and a duplicate route name. This comparison holds the validator fixed and changes the input.

**What happens when a maintainer changes the validator?** In [the location example](fixtures/typo_wrapped.zip), row 2 of `stop_times.txt` points to a nonexistent location called `typo`. The original parser could not read the MultiPolygon zone. Its reference check did not issue a notice. With the parser changes the reference check reports `foreign_key_violation`. This comparison holds the input fixed and changes the software.

These comparisons serve different purposes. The count of nine additional notices comes solely from the second design, across the 31 inputs. It does not include any comparison of an input with its edited counterpart.

## Finite results

| Test | Measured result |
| --- | --- |
| Two source builds × two CLI modes × [31 synthetic schedules](evidence/fixtures.csv) | 124 successful invocations. Counting a schedule once per build, 76 → 85 notice occurrences with no earlier notice lost. Two inputs changed from zero to one. |
| Loader versus report | 12 inputs with partially run validators and 19 with blocked validators. The same input may be in both groups. No mismatches between the two thread settings or before and after the final report-only patch. |
| [Archived schedules](evidence/field.json) | 87 distinct hashes. Five previously unreadable location tables yielded 129 + 2 + 9 + 75 + 14 = 229 features. There were 45 → 10 recorded blocked validator/schedule pairs and two newly reported partial checks on a demo schedule. |
| Notices on archives | 170,275 occurrences per build. Counts by code and severity and hashes of emitted samples agreed for every schedule. No additional defects were observed in these archives. |
| [Method identities](evidence/junit.csv) | The mixed-row test failed in the focused pre-fix run. The corrected aggregate ran 1,413 tests in 11 modules with no failures or skips. |
| [Catalogue](notice-catalogue/README.md) | 156 validator classes, 153 codes, 231 distinct pairs. A code may occur under several classes. |

A check is **blocked** when the loader records it as wholly prevented by input parsing. A **partial** check ran on some rows while at least one row could not be read. Rules with no applicable data form a separate group. The code list associated with a check is its possible output. Only an actual notice contributes to the notice count.

The [baseline](evidence/original.json) retains upstream production code. The [initial build](evidence/initial.json) includes 16 patches. The [final build](evidence/candidate-1.json) adds the partial-coverage report and its tests. Comparing baseline to final measures the combined changes. The final reporting step alone does not explain the nine notices. No live defect rate or downstream impact follows from this sample.

## Read the limits first

The two archive collections overlap in six IDs. Their union includes a demo. They are convenience samples, and the validator retains only a limited set of examples for high-volume notices. Hash equality covers the samples actually retained. The archive comparison cannot establish row-by-row equivalence beyond those samples.

The probes and CLI share the Java loader. Their agreement checks reporting consistency. Missing headers, early failures, additional providers and optional fields can still leave incomplete information. Absent coverage fields in older reports leave the affected counts unknown.

The [separate test aggregation experiment](../gtfs-test-aggregation/NOTE.md) explains why the combined build includes a Gradle change. Its test counts come from a different patch set.
