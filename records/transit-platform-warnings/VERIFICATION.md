# Reproduce the transit audit

Run these commands from this directory with Python 3.11 or later. The recorded run used Python 3.12.14 on Linux and Java 21 for the optional validator check. The Massachusetts Department of Transportation (MassDOT) provided the transit data.

## Quick replay, offline

```sh
python3 -IB check.py
python3 -IB test_check.py
python3 -IB static/replay.py
python3 -IB static/test_audit.py
```

The first check decompresses [the saved JSON](evidence/trips.json.gz), verifies its digest and scans every stop update. It uses the [warning group](evidence/warnings.json) and [selected schedule rows](evidence/schedule-extract.json). It checks the full result against [the expected records](evidence/expected.json), including the exclusions. The quick path trusts those two static inputs. The full path below rebuilds both.

Expect `142 warnings | 22723 stop updates | 6 references | 4 matched`. Add `--json` to see trip and stop status, service day, scheduled start time, trip ID, route, direction, sequence, event time, platform IDs and the reason for each decision. The tests cover status and calendar changes, missing or inconsistent fields, cross-mode stops, duplicate hits, incorrect warnings and incomplete inputs. The last two commands exercise a separate four-platform fictional schedule and the static policy tests.

## Rebuild from the complete timetable

Use the exact [December 21 schedule](https://cdn.mbtace.com/archive/20261221.zip). If you have the ZIP, this step needs only Python.

```sh
python3 -IB check.py --schedule 20261221.zip
```

This path verifies the ZIP digest, reconstructs every warning ID by subtracting directly scheduled stops from all stops of type zero or blank, and rebuilds the small schedule extract. Each object is compared exactly with the saved copy. The subtraction is valid for this feed, which lacks location groups and zones.

## Run the official validator and the second implementation

Use a machine with room for a 5 GiB Java heap. The two downloads total about 68 MB plus the Python packages. The download directory must support hard links. The fetch step checks file digests and exits. The next command runs the verified CLI with update checks disabled and two worker threads.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements-crosscheck.txt
.venv/bin/python -IB replay.py --fetch data
.venv/bin/python -IB replay.py --data data --protobuf
```

The validator uses country US and date 2026-12-28. The replay checks the version, date, lack of system and ERROR-level notices, and equality of the complete warning ID set. A count alone cannot pass. Order of warnings and unrelated informational notices do not affect the comparison. [Recorded output](evidence/replay.txt) includes both checks. To skip Python package installation and the Protocol Buffer comparison, use `python3 -IB replay.py --fetch data` then `python3 -IB replay.py --data data`.

If the archive has changed, the pinned replay stops. A newer ZIP or current real-time response is a different observation. [Source metadata](evidence/sources.json) records the timestamps and checksums of the original downloads. The bulletin hashes apply after gzip decompression.

## Two ways to check the same bulletin

1. [check.py](check.py) scans the full JSON feed for any stop update with a flagged direct or assigned ID. It checks scheduled status, service calendar including additions and removals, trip ID, stop sequence and available trip metadata. It joins to a different, coded stop under the same station as the uncoded timetable stop. It rejects a known mode conflict. All four observed matches have both modes present and equal, full route, direction and start information, and a positive event time. Each has sequence 1. The same trip, date, start and sequence cannot count twice.
2. [crosscheck.py](crosscheck.py) parses the Protocol Buffer bulletin with the GTFS bindings. It compares the entity IDs and the multiset of 13 values for each stop update with JSON. These are entity, trip, route, direction, service day, start, trip status, sequence, direct ID, assigned ID, stop status, arrival time and departure time. Missing fields use the defaults in the script. Other fields, including vehicle labels, are outside this comparison.
3. The second check builds SQLite tables from the ZIP. It counts all timetable rows, derives the full unused-stop set, joins the binary stop updates and checks status counts. It verifies all six hits fall on Monday, December 28, then applies the Monday calendar flag and date exceptions, matching route, direction, first scheduled departure, parent station, platform codes and modes. It checks the exact four trip, sequence, scheduled ID and live ID tuples against the reference. It does not import the primary implementation. Both checks rely on the same data and share assumptions about the GTFS fields.

## Other inputs and limits

The [custom command](README.md) is for a compatible fixed timetable and MBTA-style snake_case JSON with a full dataset. Provide the matching full report from a successful validator run. If available, use a separate validator for the real-time feed. Supply trusted, reasonably sized files. This script reads them locally without editing them.

The custom path allows missing optional mode information and checks route, start time and direction where supplied. A direct reference needs a timed prediction. A separate assignment field may also occur with `NO_DATA`. The two IDs must agree when both appear. Frequency service, zones and group membership are outside this path. Calendar validity does not establish freshness of a prediction. The tool checks consistency of the described pattern and cannot certify a GTFS feed or recommend automatic deletions.

For the separate archived comparison, use [the static study's download and run instructions](static/README.md) and [method](static/VERIFICATION.md). All logs and results are bounded to the inputs in their own manifests.
