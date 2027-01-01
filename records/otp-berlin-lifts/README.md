# The lift on the detour can fail too

**A simulated pair of lift closures at Berlin Hauptbahnhof hides a usable rail connection.** OpenTripPlanner has a route through lift PA4 and a backup through PA5. If both close, the original build has no remaining wheelchair transfer from platform 6 to 16. The [proposed change](patches/closures.patch) also saves the route through **PA6 and PA1**. That restores the RE3 → S9 trip arriving at Bellevue at **09:31:48** in this model.

[Download the offline kit](https://github.com/TanmayPatil-1/math-research-records/raw/refs/heads/main/downloads/BerlinLifts.zip), extract it and open **Viewer.html**. Switch the lifts on and off or pick any of the 182 directed platform pairs. The viewer includes the data it displays. It sends no requests.

## What the passenger search returned

We requested wheelchair routing from Potsdamer Platz to Bellevue at 09:13 CET on Monday, 28 December 2026. We allowed stops of unknown accessibility at a cost. OTP’s stricter default blocks this request even with every lift open. The [service-day test](service/README.md) keeps 5,747 scheduled trips serving the three station groups.

| Simulated closures | Transfer at Hauptbahnhof | Earliest original arrival | Earliest patched arrival |
|---|---|---|---|
| None | 235 s via PA4 | 09:26:48 | 09:26:48 |
| PA4 | 455 s via PA5 and PA1 | 09:29:18 | 09:29:18 |
| PA4 and PA5 | 498 s via PA6 and PA1 | No result in the window | **09:31:48** |
| PA4, PA5 and PA6 | Neither finds this transfer. Both find a long detour elsewhere. | 12:41:48 | 12:41:48 |
| Reopened | 235 s via PA4 | 09:26:48 | 09:26:48 |

The RE3 reaches platform 6 at 09:17. The third route reaches platform 16 at 09:25:18. That leaves 114 seconds to the S7, six short of the 120-second transfer margin. The passenger can take the S9 at 09:29:42 instead. From a separate bus stop, both builds still give a 09:36:48 arrival. The requests use a 20-minute departure window.

Across 735 paired requests with different closures and preferences, 29 gained a journey and 59 gained an earlier first arrival. No previously nonempty result became empty. **31 lists lost at least one earlier option** even though the best arrival did not get worse. See the [schedule scope and alternative results](service/VERIFICATION.md).

## What the station test covers

A separate, smaller schedule isolates movement between the 14 platforms. For each profile and direction we tried all 256 subsets of the eight tracked lifts. We compared each saved answer with a fresh street search in the same graph, including the ordered edges of returned paths.

| Profile | Existing paths kept | Missing paths recovered | Neither found a path | Total |
|---|---:|---:|---:|---:|
| Wheelchair | 23,296 | 2,464 | 20,832 | 46,592 |
| Walking | 42,880 | 3,712 | 0 | 46,592 |
| **Total** | **66,176** | **6,176** | **20,832** | **93,184** |

With exactly two lifts closed there were 144 wheelchair and 58 walking recoveries. Closing PA4 and PA5 alone recovers **32 wheelchair directions**. These are combinations of settings and platforms. They do not count people, outages or independent stations.

**Cost.** In this station test, preparing alternatives took 369 additional street searches over the primary searches, up from 189. The number of paths stored for lift-dependent transfers rose from 539 to 821. A wider performance review is warranted.

## Check or review the result

- Run `python3 -IB verify.py` with Python 3.12 from the extracted folder. It reconstructs the ordered alternatives from the recorded searches, checks the map, timetable, status timeline, test results and viewer, and replays the service-day comparisons.
- [Rebuild and repeat](NOTE.md) with the pinned source, JDK and Maven. [Review the patch](REVIEW.md) for its cost, eight-ID limit and regression tests.
- [Read the Lean proof](proof/Coverage.lean) or run `python3 -IB verify.py --lean` with Lean 4.34.1. The theorem assumes complete underlying street searches. OTP can miss feasible routes under a duration limit. The proof does not certify the Java router.
- [Trace the underlying measurements](evidence/counts.json) and [reproduce the service selection](service/VERIFICATION.md).

This local study extends a limitation documented in [OpenTripPlanner #8258](https://github.com/opentripplanner/OpenTripPlanner/pull/8258). It uses the optional elevator-alternatives setting, a clipped map and synthetic status updates. The schedule projections omit GTFS pathways to isolate the street graph. No real outage, successful passage or impact on riders was observed. **Do not use this for travel planning.**

Tanmay Patil directed this work. OpenAI Codex generated the implementation, proof, analysis and writing. Independent human review is pending. The patch has not been submitted to OpenTripPlanner.

**Powered by VBB: [www.vbb.de](https://www.vbb.de/)**. Verkehrsverbund Berlin-Brandenburg, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Map data © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright), [ODbL 1.0](licenses/ODbL-1.0.txt). Both datasets were filtered for these tests. [Sources, changes and reuse](NOTICE.md).
