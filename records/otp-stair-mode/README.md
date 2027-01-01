# When a blank step count changes the train

At the published coordinate of a Neuenhagen station entrance near Berlin, OpenTripPlanner directs a wheelchair request over a five-second staircase. The transit feed identifies the stairs. It leaves the recommended step count blank. **Using the stair type to apply the existing wheelchair penalty switches the itinerary to three walkways and the next S5, 20 minutes later.**

[Download the complete study](https://github.com/TanmayPatil-1/math-research-records/raw/refs/heads/main/downloads/StairMode.zip), extract it and open [field/view.html](field/view.html) in a browser. Try 10:00:13 and advance one second to see when the two results diverge. No installation or connection is needed for the viewer.

## What a rider would see in this test

The request starts at entrance `000300817002` of S Neuenhagen (b Berlin) at **10:01:20 CET on 28 December 2026** and asks for Fredersdorf. Wheelchair routing is enabled. [The two recorded itineraries](field/evidence/cases.csv) use the same schedule and street map.

| First journey | Development build | With the [proposed change](patches/mode.patch) |
| --- | ---: | ---: |
| Approach to platform | Stairs and a walkway | Three walkways |
| Distance and time | 42 m in 30 s | 224 m in 161 s |
| S5 leaves | 10:02:54 | 10:22:54 |
| Arrival | 10:06:48 | 10:26:48 |

The earlier train is reachable in the model only if the rider can use the chosen short approach at the assumed speed. A longer route needs an earlier start. The last feasible start for this train moves from 10:02:24 to 10:00:13. In a [20-minute sweep](field/evidence/intervals.csv), **131 of 1,200** one-second starts change train. In reverse, the same train is selected and the modeled exit takes 131 seconds longer.

The [release check](release/README.md) reproduces the original approach on stock 2.10.0 and on [development revision 12772017](https://github.com/opentripplanner/OpenTripPlanner/commit/127720170ecc3486057053b4146a1c3be82bbdc0). Neither exposes this stair as a `StairsUse` feature at the gate. We tested the patch on that development revision only.

## How far the result travels

- **The origin matters.** At 10:01:20 only the central point of an [81-point grid](field/evidence/locations.csv) changes train under the patch. Both development variants fail to find a nearby stop at 34 points. On a separate [441-point finer grid](field/sensitivity/points.csv), 12 points switch off the 10:02:54 train. Two more, with additional street stairs, switch off the 10:22:54 train. These artificial grids cannot estimate passenger exposure.
- **A wider screen identifies cases for review.** In a [regional comparison](field/README.md), 244 of 39,572 ordered entrance–platform pairs at 17 stations in the VBB feed chose an approach with an uncounted stair at a strictly lower cost than the best route excluding stairs. Twelve of those directions have affirmative station, gate and platform flags. The screen does not establish 244 affected journeys.
- **The change has limits.** It keeps a finite penalty, so stairs can still appear. It adds no warning to instructions. It does not validate a walkway, measure conditions at the station or certify a step-free trip. The tests use a cropped map and a dated timetable. Do not use them to plan travel.

## Inspect or reproduce

If you downloaded the first edition, get the current ZIP for the [corrected field replay](NOTE.md#source-correction). Run `python3 -IB verify.py` after extracting the ZIP. The [verification guide](NOTE.md) separates the saved evidence, patch reconstruction, Java regression tests and fresh requests. See also the [one-station example](field/ISSUE.md), [regional method](field/METHOD.md) and [release procedure](release/VERIFICATION.md). This is a proposal for independent review. No upstream submission or deployment is claimed.

Tanmay Patil directed the work. OpenAI Codex prepared the software, experiments and write-up. [Sources, licenses and changes](field/NOTICE.md) apply to the study.

**Powered by VBB: [www.vbb.de](https://www.vbb.de/)** · Verkehrsverbund Berlin-Brandenburg, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Map © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright), [ODbL 1.0](field/licenses/ODbL-1.0.txt).
