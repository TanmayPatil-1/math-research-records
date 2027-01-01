# How to check the elevator results

Start with `otp/patches/upstream.patch`. GTFS pathways can start or end at another type of station element, including a generic node. OTP’s original graph builder looks up levels through the regular-stop index. The patch reads those levels from the actual endpoints for instructions. It retains the separate calculation that determines travel time. The [timing patch](otp/patches/experimental-timing.patch) is a sensitivity test only.

## Offline review

From the extracted folder run the following with Python 3.12.

```sh
python3 -IB verify.py
```

The check first verifies the outer SHA-256 manifest. The [Java evidence replay](otp/replay.py) checks its own manifest and the recorded test, validator, resolver, cost and search outputs. The [field calculation](field/replay.py) recomputes Edmonton from its station data, matches 24 companion CSV hashes and compares both request profiles. Finally [verify.py](verify.py) joins the direct elevator observations by dataset, pathway and ordered endpoints. It checks directions against the sign of the GTFS level difference and compares every row embedded in [Viewer.html](Viewer.html). The program exits with a nonzero status on a mismatch.

| What to check | Primary record |
|---|---|
| Three field sources and 874 requests per profile | [Application-mapped](otp/evidence/mapped/field.csv) and [direct](otp/evidence/field.csv) totals |
| The actual resolver outputs | [Original](otp/evidence/mapped/before_api.csv) and [patched](otp/evidence/mapped/after_api.csv), `source=hop` for the viewer |
| Which times change when request profiles differ | [Profile comparison](otp/evidence/profiles.csv) |
| Reasons for excluding the timing experiment | [Edmonton and Sofia](field/README.md) |
| Which tests failed before the fix | [Focused results](otp/evidence/focus.json) and [broad test counts](otp/evidence/reactor.csv) |

For a machine-readable copy of the displayed rows, supply `--export new-file.json`. Each row holds the feed, pathway, origin, destination, the original triple (from name, to name, direction), the proposed triple, the two source level indices, unchanged duration in milliseconds, experimental duration in milliseconds and supplied ride seconds (0 for no positive time). Each total includes OTP’s boarding allowance.

## Fresh checks

[Build instructions](otp/METHOD.md) explain the pinned Java tree, JDK, Maven, validation, and how to run the Java tests with both request configurations. The focused test-only change failed two assertions against the original build. The patch passed all five cases. The 17-project Maven run reported 10,341 passed and 20 skipped, with one Surefire fork and default exclusions. The 704 related tests are a subset. The offline command above rechecks recorded data without recompiling Java.

The direct requests use 1.33 m/s and the application mapper uses 1.0 m/s. The patch comparison holds each speed fixed. The [directed movements](otp/evidence/mapped/after_hops.csv) in the viewer include `stationMBTA`, `stationVBB` and `stationEdmonton` only. The broader engineering suite includes modified and synthetic cases. The VBB projection contains elevator links only. Counts are finite test results, with no fleet-wide extrapolation.

[Source-replay instructions](field/METHOD.md) explain the external inputs used for the broader checks. Sofia’s raw records and native traces are excluded. The offline run reports this explicitly. With the pinned source archive, follow [the field check](field/README.md) to regenerate the calculation. The independent implementation shares GTFS inputs and model assumptions. It is not an independent human audit.

## Reuse

Data provided by the Massachusetts Department of Transportation (MassDOT). **Powered by VBB: [www.vbb.de](https://www.vbb.de/)**. Verkehrsverbund Berlin-Brandenburg, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Contains information licensed under the Open Government Licence – City of Edmonton. Data were selected, repackaged, and combined with modeled results. The [OTP license and data notices](otp/NOTICE.md) and [field notices](field/NOTICE.md) apply. These results do not imply agency endorsement.
