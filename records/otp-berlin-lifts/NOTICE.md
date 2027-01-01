# Sources and reuse

## Station map

© [OpenStreetMap contributors](https://www.openstreetmap.org/copyright), [Open Database License 1.0](licenses/ODbL-1.0.txt). The derived database is available in machine-readable [JSON](fixture/berlin.json) and [PBF](fixture/berlin.osm.pbf) under the ODbL. The map and the route overlays in the viewer are derived from these data.

Two public API responses were retrieved on 1 January 2027. The live URLs can change.

| Local input for optional reproduction | Source | SHA-256 of original bytes |
|---|---|---|
| `berlin.osm` | [Hauptbahnhof bounding box](https://api.openstreetmap.org/api/0.6/map?bbox=13.36755,52.52340,13.37172,52.52648) | `1a64e175bb90b6898ef4263b0ecc7b3888ae7f03f6aafa9584dd745626346e6b` |
| `berlin-ends.osm` | [Eight additional platform member ways](https://api.openstreetmap.org/api/0.6/ways?ways=998011586,998011587,998011589,998011591,998012953,998012954,998012955,998012956) | `aaea3f20c9eec77171960056a70bb4f99828d23200c39ad066d8bee6706db754` |

[The projector](checks/project.py) keeps relevant ways, eight platform multipolygons, referenced nodes and a whitelist of tags. It removes contributor and change metadata. Latitude and longitude are stored in ten-millionths of a degree. The JSON has 1,851 nodes, 730 ways and eight relations. The viewer draws a plan view of edge endpoints. It does not resolve the different indoor levels into a navigable floor plan.

## Timetable

**Powered by VBB: [www.vbb.de](https://www.vbb.de/)**. Verkehrsverbund Berlin-Brandenburg (VBB) supplied the [GTFS Schedule](https://files.mobilitydatabase.org/mdb-3233/latest.zip) via Mobility Database under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The rotating URL was retrieved on 1 January 2027. The 77,359,235-byte archive had SHA-256 `5bf0855623e20722ce5a87fa1c152a92591dff4c3488c8afcb6fb31d55a789cd`.

The small projections filter stops, calendars, routes and trip calls, remove shapes and omit pathways, transfers and unrelated service. The larger service-day selection has its [own method and retained fields](service/VERIFICATION.md). All closure messages are synthetic. Times and graph observations describe these models. No operating agency supplied or endorsed the conclusions.

## OpenTripPlanner

The [source commit](https://github.com/opentripplanner/OpenTripPlanner/commit/127720170ecc3486057053b4146a1c3be82bbdc0) has Git tree `91be9bb3d38139f6497eddfff994cd0d1ef34fb6`. The [patch](patches/closures.patch) dated 1 January 2027 changes alternative-path generation, related tests and documentation. The patch follows the upstream LGPL v3 or later. See the [upstream notice](licenses/OpenTripPlanner.txt), [LGPL](licenses/COPYING.LESSER), [GPL](licenses/COPYING) and [Apache License](licenses/Apache-2.0). The packet distributes source and measurements. Supply your own OTP checkout, JDK, Maven and optional GTFS validator for new builds.
