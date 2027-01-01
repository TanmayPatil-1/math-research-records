# Which GTFS checks can still report an error?

**A broken agency URL can hide an invalid agency reference while the report still shows a foreign key error.** Fix the URL and run the feed again to recover the skipped check. A count of zero for a notice code also tells you little without knowing which checks ran.

This local audit connects **156 validators to 153 public notice codes** in [MobilityData's GTFS validator at 037da041](https://github.com/MobilityData/gtfs-validator/tree/037da041e995dd27fff6851a74a964bd205cc610). All 231 validator/code pairs have a recorded runtime example. The [lookup tool](lookup.py) works offline, uses Python's standard library and never sends a schedule anywhere.

## Try it

Run inside this directory with Python 3.11 or later.

```sh
python3 -IB lookup.py --example parse_error
python3 -IB lookup.py --code foreign_key_violation
python3 -IB lookup.py --validator BookingRulesEntityValidator
python3 -IB verify.py
```

[Validator index](evidence/validators.tsv) · [Pairs with notice classes and default severities](evidence/pairs.tsv) · [Complete replay instructions](REPLAY.md)

For a local feed, use the **pinned build** in file mode. The lookup reads the ordinary log and optional JSON report from the same invocation. A release or another source revision can change the mapping.

```sh
java -jar "$CLI" -svu -t 1 -c US -d 2026-01-15 -i fixtures/parse_error.zip -o result 2>validator.log
python3 -IB lookup.py --log validator.log --report result/report.json
```

Use the appropriate country and date for your data. The tool requires a complete single-run English log with summary logging enabled. The upstream `--stdout` mode suppresses this summary. The supplied JSON report must come from that exact run. The tool checks its version string but cannot prove it matches the log.

## Three six-file schedules show what goes missing

Each feed has one trip with a nonexistent route. The first two feeds also have a route with a nonexistent agency. The third omits the optional `agency_id` column in `routes.txt`.

| Input | Validators blocked by parsing | Possible codes affected | Reported `foreign_key_violation` notices |
| --- | ---: | ---: | ---: |
| [Readable agency](fixtures/baseline.zip) | 0 | 0 | 2 |
| [Same feed with a malformed agency URL](fixtures/parse_error.zip) | 10 | 20 | 1 |
| [Optional route column omitted](fixtures/absent.zip) | 0 | 0 | 1 |

The malformed URL changes `https://example.org/` to `example.org`. `GtfsRouteAgencyIdForeignKeyValidator` is blocked, while `GtfsTripRouteIdForeignKeyValidator` still reports the missing route. With the column absent, the former appears on the separate absent-data list. In each case the [plain and observed reports](evidence/reports.json) agree on every notice, severity, count, sample field and skip list.

**Report the checks affected by unreadable files.** Keep the associated validator names next to each code. Twelve codes can come from multiple validators. One code, `foreign_key_violation`, has 49 such sources. The 20 possible codes here describe the capabilities of classes the loader marked as blocked. Some would still be inapplicable to this feed after repair. They are neither 20 observed defects nor 20 guaranteed additional checks. The lookup excludes classes the loader lists only for absent data.

This distinction matters for upstream issues [#1536](https://github.com/MobilityData/gtfs-validator/issues/1536) and [#1485](https://github.com/MobilityData/gtfs-validator/issues/1485). [#1537](https://github.com/MobilityData/gtfs-validator/issues/1537) covers collecting skip reasons. This archive contains independent evidence and a local tool. It makes no upstream changes.

## How we checked the mapping

| Origin | Discovered validators | Pairs | Observed in upstream tests | Observed in [all.zip](fixtures/all.zip) |
| --- | ---: | ---: | ---: | ---: |
| Handwritten | 95 | 166 | 162 | 13 |
| Generated | 61 | 65 | 4 | 65 |
| Total | 156 | 231 | 166 | 78 |

The last two columns overlap on 13 pairs. Their union covers all 231. The upstream run executes 624 JUnit methods across [98 classes](evidence/junit-tests.txt) selected by `*ValidatorTest.java`, with no skips or failures. The second run uses one deliberately inconsistent 29-table schedule. It exercises all generated pairs plus four handwritten pairs missing from the test trace. The remaining three schedules isolate skip behavior.

1. [NoticeInventory.java](NoticeInventory.java) asks JDK 17 to resolve declarations, types, overloaded calls and method references across both validator source trees. It starts at methods overriding the two validator contracts. It compares the annotated classes to the validator's own runtime discovery and follows calls to in-scope helpers. It resolves actual notice classes with `Notice.getCode` and `ValidationNotice.getDefaultSeverityLevel`. [Construction sites](evidence/sites.tsv) and [container calls](evidence/calls.tsv) include source lines and a representative path.
2. [Probe.java](Probe.java) watches a temporary copy of `NoticeContainer` immediately before retention. It records the first active annotated validator entry on the call stack, the actual notice class, public code, severity and test or fixture. It receives no candidate mapping. [JUnit attempts](evidence/junit.tsv) and [CLI attempts](evidence/all.tsv) retain `OUTSIDE` rows when no such entry exists. The verifier excludes those rows from pair coverage.
3. [verify.py](verify.py) checks the entire union against the source inventory and reconciles every fixture's observed attempts with the plain CLI totals. On these small inputs there is no notice truncation. The verifier can also compare a proposed mapping exported to a TSV with headers `validator` and `code` using `python3 -IB verify.py --candidate proposal.tsv`.

### Cases that defeat simple name matching

- `BookingRulesEntityValidator` supplies three constructor references at lines 24, 30 and 36 to a helper that invokes a factory at lines 104–105. Searching only for `new` misses all three.
- `ExpiredCalendarValidator` builds two lists at lines 69–80. One list is conditionally merged. Line 92 submits the resulting batch. These are the two [external calls](evidence/external.tsv) where a reachable method passes a notice to an unscanned target.
- `ShapeToStopMatchingValidator` calls a converter at line 185. Four concrete types return through a switch and a conditional. The synthetic schedule has a stop whose coordinates fit the shape while its supplied distance puts it in the wrong place.
- `TransfersInSeatTransferTypeValidator` emits a notice nested under `TransfersStopTypeValidator`. Both can emit the same code. `FareLegJoinRuleValidator` has an overloaded helper named `validate`. Only its one-parameter method overrides the framework entry.
- A call to `PickupBookingRuleIdValidator.validate(entity, container)` in a unit test bypasses its file-level entry. The trace keeps this attempt outside the inventory. The synthetic feed separately exercises the framework entry.

Of 270 construction sites, 261 are direct typed arguments to a container call. The other nine feed the three indirect paths above. Runtime coverage is per validator/code/class triple. It does not imply every branch ran or every pair can occur after a full CSV import. Some witnesses use hand-built entities in tests. Source analysis is conservative about paths and does not model arbitrary reflection, asynchronous factories or external helper implementations. Table loaders and unannotated code also emit notices. This inventory covers `@GtfsValidator` classes discovered in the default package at this revision.

Tanmay Patil directed the work. OpenAI Codex produced the code, analysis and writing. See [reproduction and attribution](REPLAY.md).
