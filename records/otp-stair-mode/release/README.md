# OTP 2.10.0 returns the Neuenhagen stair for a wheelchair request

**Both unmodified builds return a 30-second wheelchair approach that includes a five-second stair.** The entrance, platform and train carry affirmative accessibility flags. Neither result shows a `StairsUse` feature for this station link.

On 28 December 2026 at 10:01:20 CET, the [gate-chair request](../field/inputs/variables.json) starts at the published coordinate of entrance `000300817002` and asks for Fredersdorf. Both builds offer S5 trip `314853916`, departing Neuenhagen at 10:02:54 and arriving at 10:06:48. The approach starts at 10:02:24. Supplying the entrance ID directly yields `LOCATION_NOT_FOUND` in both builds.

| From the first itinerary | Released 2.10.0 | dev-2.x at 12772017 |
| --- | --- | --- |
| Access time, distance and generalized cost | 30 s, 42 m, 302 | 30 s, 42 m, 302 |
| Entrance instruction | Enter station, 0 m | Enter station, 7 m |
| Next instruction | Continue, 42 m | Left, 35 m |

GTFS pathway `139053` is marked as stairs (`pathway_mode=2`) with a blank `stair_count`. It takes 5 seconds and covers 7 metres. Walkway `138988` adds 25 seconds and 35 metres. This is the only directed station path matching both totals. The release API’s geometry also passes through their shared node. In reverse, both builds offer S5 trip `314854046` and a 30-second exit over the reverse pair.

## What carries over to the release?

The same 30-second station leg appears in both builds for all 1,200 second-by-second departures at this gate and 96 daytime S5 checks in both directions. Step formatting varies. The upstream [signed-count correction](https://github.com/opentripplanner/OpenTripPlanner/pull/8027) leaves a missing count at zero.

**Moving the origin changes the comparison.** On the 81-point grid the release finds journeys at all points. The development build reports `NO_STOPS_IN_RANGE` at 34 and selects a different first train at six others. All 40 affected release approaches show a separate street stair before station entry. Several grid points lie off the cropped street network. These are software tests with a single line, a local street extract and a dated timetable. They cannot establish conditions at the station or guide travel.

Run `python3 -IB replay.py verify` here with the adjacent [field fixture](../field/README.md). The [verification guide](VERIFICATION.md) traces the route, explains the differences and gives the fresh release command. This comparison uses only the original development responses and the stock release.

**Powered by VBB: [www.vbb.de](https://www.vbb.de/)** · Verkehrsverbund Berlin-Brandenburg, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Map © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright), [ODbL 1.0](../field/licenses/ODbL-1.0.txt). [Sources and credits](VERIFICATION.md#sources-and-credits).
