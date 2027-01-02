# Sources and reuse

Tanmay Patil directed this Macedon engineering review. OpenAI Codex produced the code, experiments, analysis and writing. Independent human review is pending. No operator or project endorsement is implied.

Original standalone tools and viewer code use the [MIT license](LICENSE-CODE). Original text and diagram use [CC BY 4.0](LICENSE-NOTES). Third-party works retain their own terms. The enclosed reference kits keep their original licenses and attributions.

## Software

The [OpenTripPlanner baseline](https://github.com/opentripplanner/OpenTripPlanner/commit/127720170ecc3486057053b4146a1c3be82bbdc0) has Git tree `91be9bb3d38139f6497eddfff994cd0d1ef34fb6`. The two [unmodified mapper sources](patches/feature-base.zip) and the [directions diff](patches/stair-feature.patch) follow OpenTripPlanner's LGPL version 3 or later. The diff prepared on 1 January 2027 changes step grouping and vertical direction mapping and adds six regression tests. The other source diffs carry the same terms. See the [upstream notice](licenses/OpenTripPlanner.txt), [LGPL](licenses/COPYING.LESSER), [GPL](licenses/COPYING) and [Apache License](licenses/Apache-2.0).

The [StairMode reference](inputs/StairMode.zip) is the corrected [3b49ade edition](https://github.com/TanmayPatil-1/math-research-records/tree/3b49ade0e1dbd1b87d9728a9e2043b3cbf2f6bd1/records/otp-stair-mode). It supplies the cost patch, associated source material, cropped schedule, station graph inputs and earlier responses. The [TransitChecks reference](inputs/TransitChecks.zip) is the [436a060 edition](https://github.com/TanmayPatil-1/math-research-records/tree/436a0605e9ba1dae71a7a1db88d1d2ba8f081369/records/otp-transit-checks). It supplies the remaining build inputs for the integration comparison. The packet includes source and measured results. Fresh execution requires external build tools and dependencies.

## Data

**Powered by VBB: [www.vbb.de](https://www.vbb.de/)** · Verkehrsverbund Berlin-Brandenburg, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original [schedule](https://files.mobilitydatabase.org/mdb-3233/latest.zip) obtained through Mobility Database on 1 January 2027 has SHA-256 `5bf0855623e20722ce5a87fa1c152a92591dff4c3488c8afcb6fb31d55a789cd`. The rotating location may serve different data. The S5 fixture selects a subset of the schedule. The diagnostic sign variant adds pathway IDs to reveal the ordered route. The diagram uses the supplied GTFS link lengths. The viewer groups repeated observations by request.

Map data © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright), [Open Database License 1.0](licenses/ODbL-1.0.txt). The S5 street network is cropped. Its machine-readable projection and derivation accompany the [station fixture](https://github.com/TanmayPatil-1/math-research-records/tree/3b49ade0e1dbd1b87d9728a9e2043b3cbf2f6bd1/records/otp-stair-mode/field) and the enclosed StairMode ZIP.

The [isolated link tests](isolated/ISOLATED.md) read three station tables from the [LandingLevels release](https://github.com/TanmayPatil-1/math-research-records/tree/23302956344a492f1f05a04c85185228cabe9a1c/records/otp-landing-levels).

Data provided by the Massachusetts Department of Transportation (MassDOT). See the [MassDOT Developers License Agreement](https://github.com/mbta/gtfs-documentation/blob/02da961b963ba3d3a66042ca4d5bd19e21ce5c0a/developers-license-agreement.pdf).

Contains information licensed under the Open Government Licence – City of Edmonton. See the [city licence](https://data.edmonton.ca/stories/s/City-of-Edmonton-Open-Data-Terms-of-Use/msh8-if28/).
