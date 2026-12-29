# Railcheck 1.0 · Release inventory

**Freeze date** 29 December 2026. This record fixes the claims in [NOTE.md](NOTE.md) to the public inputs and the source revision below. [SHA256SUMS](SHA256SUMS) lists every distributed file in this directory except itself, using relative paths. The parent repository manifest additionally covers the checksum file.

| Component | Frozen inputs and output |
|---|---|
| Static GTFS | Passenger stops schedule `2026-12-29T02:36:07.173Z`. [Six tables](evidence/schedule.zip) and [source and table hashes](evidence/sources.json). |
| GTFS Realtime | [03:20:48](evidence/20261229T032048Z.pb), [03:21:48](evidence/20261229T032148Z.pb), [03:26:48](evidence/20261229T032648Z.pb) UTC on 29 December. Each file is an individual full message. |
| Train histories | [Selected records](evidence/history.json) and [30 flagged observations](evidence/observations.json). |
| NeTEx | [Two XML files](evidence/netex.zip) carrying the publisher timestamp `2026-12-29T05:05:33.173459992`, shown as supplied without a zone. [11 calls](evidence/calls.csv). |
| Validator | [Notice totals](evidence/validator.json) for the complete original static ZIP, using GTFS Validator 9.0.1. |
| Tools | [Python](railcheck.py), [offline browser build](railcheck.html), [browser source](web/engine.mjs), [Python pins](requirements.txt) and [npm lock](web/package-lock.json). |
| Upstream | [digitraffic-rail 241312b28b89f7107ad73fe196d0404cc1e6fde1](https://github.com/tmfg/digitraffic-rail/tree/241312b28b89f7107ad73fe196d0404cc1e6fde1). [Diffs, tests, comparison and results](patch/README.md). |

The source URLs are provenance. Their current responses can change. The replay runs on the saved observations and selected tables. The Java tests separately require a checkout and build dependencies. [Reproduction instructions](VERIFICATION.md) and [attribution](NOTICE.md) travel with this record.
