# Railcheck

**Check whether real-time train updates point to stops that a timetable can identify.** Railcheck reads GTFS Schedule and GTFS Realtime files locally. It includes a Finnish passenger rail example and a tested patch for two ways a feed generator can drop a platform assignment.

[Download the offline checker](https://github.com/TanmayPatil-1/math-research-records/raw/refs/heads/main/records/digitraffic-platforms/railcheck.html) · [One-page brief](brief.pdf) · [Read the findings](NOTE.md) · [Review the Java patch](patch/README.md) · [Reproduce the checks](VERIFICATION.md)

## Try it in a browser

1. Save [railcheck.html](railcheck.html) using GitHub's **Download raw file** button and open the saved file in a current browser. The example loads without an internet connection.
2. Search for `8404`. At Koivuhovi the schedule for this train calls for track 2. The update for sequence 8 names `KVH_4`, which is absent from that schedule's `stops.txt`. The [11-call comparison](evidence/calls.csv) shows both platforms for each affected visit.
3. Choose **Check your files** to compare your own schedule ZIP or `stops.txt` with one to eight full TripUpdates protobuf files. **Export all JSON** saves every row, including rows hidden by filters.

The browser checks membership in a stop list. Pick the timetable edition paired with your real-time service. A missing ID is a reason to investigate the pairing and the source data. A blank field is reported separately because a sequence can be sufficient to identify a visit.

## What we found on 29 December 2026

| Observation | Result | What a maintainer can check |
|---|---|---|
| Public feeds | Three saved bulletins contained 1,225 updates. Six nonempty stop IDs were missing from the paired schedule. | [11 distinct calls](evidence/calls.csv) on four trains, matched to train histories and a second timetable format. |
| Source code | A platform can disappear when the first departure is early or when a later stop has the same delay. | [Five focused tests](patch/regression.patch) and a [small proposed change](patch/production.patch) to `FeedMessageService`. |
| Local regression run | Three new tests failed on the pinned original. All 95 tests in the 12 selected GTFS service classes passed after the change. | [Test excerpts](patch/results.txt) and a [3,645-case comparison](patch/matrix.txt) of synthetic journeys. |

**The two investigations have different scopes.** The Java change preserves an assignment that the generator has already constructed. It does not add missing IDs to a schedule. The public data alone cannot establish which production code produced it or what any traveler saw.

## Check a timetable in Python

For fixed schedules, the command-line tool also checks the service calendar, trip, stop sequence, available route and direction information, and parent station. It retains unmatched rows in the report.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -IB railcheck.py
.venv/bin/python -IB railcheck.py --json timetable.zip update1.pb update2.pb > results.json
```

Use Python 3.11 or newer. With no arguments the tool checks the saved example. For a data pipeline, add `--fail-on-missing`. Exit 1 then means that at least one nonempty reference was absent from the stop list, even if its trip could not be matched. Detected input errors return 2. An ordinary completed check returns 0. See [scope and edge cases](VERIFICATION.md#scope).

## Evidence and credit

- [Case study](NOTE.md), [verification steps](VERIFICATION.md), [input versions](evidence/sources.json) and [release inventory](FREEZE.md).
- [Source code and data rights](NOTICE.md). Example source: [Fintraffic / digitraffic.fi](https://www.digitraffic.fi/en/railway-traffic/#gtfs), license [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). This record selects and repackages timetable files, preserves three bulletins and derives comparison tables.
- Tanmay Patil directed the work for Macedon. OpenAI Codex investigated the data, wrote the tools, patch, tests and text, and ran the checks. This is an independent project. There is no claim of agency endorsement, upstream acceptance, deployment or peer review.
