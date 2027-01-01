# Can the passenger still reach Bellevue?

**With two lifts closed at Berlin Hauptbahnhof, the proposed fix recovers RE3 → S9 and an arrival at Bellevue at 09:31:48.** The original station search gives no result in the departure window. Starting at a nearby bus stop instead brings up M41 → S5, arriving five minutes later. The model does not include access between those starting points.

This is a local test for [OpenTripPlanner #8258](https://github.com/opentripplanner/OpenTripPlanner/pull/8258). It uses scheduled service for Monday 28 December 2026 and simulated lift outages. All times are local (CET). The map covers Berlin Hauptbahnhof and its immediate surroundings. The results are unsuitable for travel planning.

## The 09:13 request

Search from Potsdamer Platz to Bellevue with wheelchair routing enabled and a 20-minute departure window. The [shared configuration](../fixture/router-config.json) allows stops of unknown accessibility at a cost and requires trips marked accessible. Selecting the individual platforms or both station parents gives the same results below.

| Lifts reported unavailable | Transfer at Hauptbahnhof | Original arrival | [Patched](../patches/closures.patch) arrival |
|---|---|---|---|
| None | 235 s via F.PA4 | S5 at 09:26:48 | S5 at 09:26:48 |
| F.PA4 | 455 s via F.PA5 and F.PA1 | S7 at 09:29:18 | S7 at 09:29:18 |
| F.PA4 and F.PA5 | 498 s via F.PA6 and F.PA1 on the patched build | No result in the window | **S9 at 09:31:48** |
| F.PA4, F.PA5 and F.PA6 | Detour via Seehausen, returning to platform 1 | S3 at 12:41:48 | S3 at 12:41:48 |
| All reopened | 235 s via F.PA4 | S5 at 09:26:48 | S5 at 09:26:48 |

The original two-lift result is `NO_TRANSIT_CONNECTION_IN_SEARCH_WINDOW`. A 60-minute window gives the same result on each build. With the search window omitted, OTP chose 60 minutes for the original platform search, 90 minutes for the original parent search and 50 minutes for both patched searches. Limiting the search to one transfer still recovers the S9. The original platform query then returns `NO_TRANSIT_CONNECTION`.

**Why the S9?** The 09:15 RE3 arrives at platform 6 at 09:17. The 498-second transfer ends at platform 16 at 09:25:18. Only 114 seconds remain until the 09:27:12 S7, six seconds short of OTP’s default two-minute transfer margin. The S9 leaves at 09:29:42. Replaying the request with a diagnostic 114-second margin selects the S7. A 115-second margin selects the S9.

## How the answer changes

- **Choose the bus stop.** With F.PA4 and F.PA5 closed, both builds offer the 09:16 M41 from `de:11000:900100020::5`. It reaches Hauptbahnhof at 09:23. A 576-second transfer via F.A 10 and F.PA1 ends at 09:32:36. That leaves 126 seconds until the 09:34:42 S5, just six seconds above the modeled margin. It arrives at 09:36:48. This bus stop lacks a GTFS parent. Among the 14 active Potsdamer Platz origins tested individually with one transfer allowed, only that stop gives a wheelchair result on the original build under the shared policy. The patch adds the RE3 platform as a second origin with a result.
- **Require known accessible stops.** The feed records unknown boarding accessibility for all 39 boarding stops with active service in the three groups. With OTP’s default stop and trip policy, neither build offers the wheelchair journey even with every simulated lift open.
- **Allow unknown trips at a cost.** FEX trip `315035536` has an unknown accessibility flag. Under this additional policy change the original station-parent query offers FEX → S5 arriving at 09:36:48. The patched result adds RE3 → S9 five minutes earlier. With wheelchair routing disabled, the original station query also finds FEX → S5, and the patched query adds RE3 → S5 arriving at 09:26:48.
- **Close F.PA6 as well.** Under the shared policy neither build returns the intended platform transfer. Without a transfer cap, both give the detour through Seehausen (UM) in the table. A departure window permits late arrivals. Capping the search at one transfer removes that detour.

## What changed across the test?

Of 735 matched requests, 647 returned identical normalized answers, 29 gained a journey where none was shown and 59 improved the earliest arrival time. Every previously nonempty result still offered a journey. In 31 comparisons, at least one previous option dropped out of the list. Counts include repeated controls across policies and closure states.

## Scope and replay

The [schedule selection](evidence/scope.json) retains 5,747 complete service-day trips on 46 route IDs touching any of the three station groups, including 901 trips calling between 08:00 and 11:00. No scheduled trip runs directly between the two endpoint groups in either direction. As a reverse control, both builds returned S5 → RE3 from Bellevue at 09:18:24, arriving at Potsdamer Platz at 09:34 under the two-lift outage. The station map gives very limited walking coverage outside Hauptbahnhof. The model cannot establish how a passenger would reach the bus stop, the best journey across Berlin, actual lift status or physical accessibility.

Run `python3 -IB replay.py verify` from this folder to check the recorded outcomes. The [verification guide](VERIFICATION.md) traces the example through the evidence and explains how to rebuild it from local files.

**Powered by VBB: [www.vbb.de](https://www.vbb.de/)** · Verkehrsverbund Berlin-Brandenburg, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Map © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright), [ODbL 1.0](../licenses/ODbL-1.0.txt). [Sources, changes and credits](VERIFICATION.md#sources-and-credits).
