# Give elevator riders the missing floor names

At a Boston subway entrance, OpenTripPlanner can return an elevator ride with neither landing named and the direction `UNKNOWN`. The [proposed change](otp/patches/upstream.patch) gives **Street → Lobby, DOWN** for pathway `kencl-100`. The modeled ride still takes 132 seconds, including 90 seconds to board.

[Download the complete offline kit](https://github.com/TanmayPatil-1/math-research-records/raw/refs/heads/main/downloads/LandingLevels.zip) and open **Viewer.html** after extracting it. Search for a stop, pathway or floor name. Each comparison uses fields returned by OTP’s in-process GTFS GraphQL resolver. The viewer runs locally, including on a phone.

## What changed in three transit feeds?

| Scheduled data sample | Directed elevator movements | Directions recovered | Endpoint labels recovered | Travel times changed |
|---|---:|---:|---:|---:|
| MBTA | 498 | 498 | 996 | 0 |
| VBB | 1,552 | 1,552 | 3,104 | 0 |
| Edmonton Transit Service | 112 | 98 | 162 | 0 |
| **Total** | **2,162** | **2,148** | **4,262** | **0** |

A movement is one direction on one elevator pathway. One lift can account for several rows. **The other 14 movements have equal level indices.** OTP has no basis for picking up or down, so it keeps `UNKNOWN`.

We also tested 874 station searches using the application’s wheelchair settings. Of 682 returned paths, **350 gained better elevator directions**. The patch preserved every tested path, duration and routing cost. The [same comparisons](otp/evidence/field.csv) held with a second request configuration. These are repeated tests of the same stations. They do not measure passenger volume or predict on-site accessibility.

## Why keep the old time estimate?

An agency can number adjacent levels −8 and −16. Basing travel time on the index difference added 140 modeled seconds in a [Sofia example](field/README.md). At the application’s wheelchair speed the elevator still won. With a faster direct street request, the router switched to stairs. The proposed patch uses the extra information for instructions only. [The timing experiment](otp/EXPERIMENT.md) documents why.

## Review or reproduce

- [Inspect the two-file change](otp/patches/upstream.patch), its [test cases](otp/README.md) and [review draft](otp/PULL_REQUEST.md).
- [Check the evidence](NOTE.md) or run `python3 -IB verify.py` in this directory with Python 3.12 and its standard library. The offline check includes the embedded viewer data.
- [Read the independent Python calculation](field/METHOD.md) for Edmonton and the separately reproducible Sofia sensitivity check.
- [Compare the earlier Boston journey](https://github.com/TanmayPatil-1/math-research-records/tree/main/records/otp-boston-directions), which tested the released router and a rendering client. This packet targets the development branch.

**Status** · Local research against [OpenTripPlanner 12772017](https://github.com/opentripplanner/OpenTripPlanner/commit/127720170ecc3486057053b4146a1c3be82bbdc0). The change has not been submitted upstream or deployed. Independent human review remains open. Tanmay Patil directed the research. OpenAI Codex generated the implementation, checks and writing.

Data provided by the Massachusetts Department of Transportation (MassDOT). **Powered by VBB: [www.vbb.de](https://www.vbb.de/)**. Verkehrsverbund Berlin-Brandenburg, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Contains information licensed under the Open Government Licence – City of Edmonton. Samples were filtered and joined with modeled results. See [source licenses](otp/NOTICE.md) and [field attribution](field/NOTICE.md).
