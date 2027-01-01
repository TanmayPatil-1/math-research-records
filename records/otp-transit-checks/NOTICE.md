# Sources and reuse

Tanmay Patil directed this Macedon engineering review. OpenAI Codex wrote the new code and text, ran the experiments and prepared the evidence. Independent human review is pending. No endorsement by a transit operator, software project or data provider is implied.

The original standalone helpers and viewer code use the [MIT license](LICENSE-CODE). The original notes use [CC BY 4.0](LICENSE-NOTES). Upstream materials, patches and data retain their own licenses. The [five earlier releases](evidence/kits.json) keep their own notices, including in the combined download.

## Software

The original source files in [base.zip](patches/base.zip) and [help-base.zip](patches/help-base.zip) come from [OpenTripPlanner revision 12772017](https://github.com/opentripplanner/OpenTripPlanner/commit/127720170ecc3486057053b4146a1c3be82bbdc0). This review of 1 January 2027 supplies source diffs for level labels, alternative transfers, GTFS stair costs, the wheelchair guide and generated help. They follow the upstream LGPL version 3 or later. See the [upstream notice](licenses/OpenTripPlanner.txt), [LGPL](licenses/COPYING.LESSER), [GPL](licenses/COPYING) and [Apache License](licenses/Apache-2.0). No OTP, JVM or browser binary is distributed here.

The signed-count correction in the earlier Boston control belongs to [VillePihlava’s #8027](https://github.com/opentripplanner/OpenTripPlanner/pull/8027), based on [ricardovargasri’s #7965](https://github.com/opentripplanner/OpenTripPlanner/pull/7965). The [current stair change](patches/mode.patch) handles a separate case in which the count is missing. The desktop package retains the Boston study’s separate OpenTripPlanner and Digitransit notices.

## Data

**Powered by VBB: [www.vbb.de](https://www.vbb.de/)**. Verkehrsverbund Berlin-Brandenburg supplied the [schedule](https://files.mobilitydatabase.org/mdb-3233/latest.zip) through Mobility Database under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The address rotates. The original archive retrieved 1 January 2027 has 77,359,235 bytes and SHA-256 `5bf0855623e20722ce5a87fa1c152a92591dff4c3488c8afcb6fb31d55a789cd`. The fixtures select station records and service subsets and omit unrelated trips. The experiments use artificial starts, synthetic closure messages and controlled routing settings. The [diagnostic method](diagnostic/METHOD.md) describes the geographic calculation and schedule selection.

Map data © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright), [Open Database License 1.0](licenses/ODbL-1.0.txt). The S5 and Hauptbahnhof studies use cropped street networks. Machine-readable projections and source methods accompany the [S5 study](https://github.com/TanmayPatil-1/math-research-records/tree/3b49ade0e1dbd1b87d9728a9e2043b3cbf2f6bd1/records/otp-stair-mode/field) and [Berlin lift study](https://github.com/TanmayPatil-1/math-research-records/blob/ae170b6a3b3b0daaac7d70e5b73e4e609a6998ee/records/otp-berlin-lifts/NOTICE.md).

Data provided by the Massachusetts Department of Transportation (MassDOT). See the [MassDOT Developers License Agreement](https://github.com/mbta/gtfs-documentation/blob/02da961b963ba3d3a66042ca4d5bd19e21ce5c0a/developers-license-agreement.pdf).

Contains information licensed under the Open Government Licence – City of Edmonton. See the [city licence](https://data.edmonton.ca/stories/s/City-of-Edmonton-Open-Data-Terms-of-Use/msh8-if28/). The [station comparisons](evidence/edmonton.csv) select 20 directed requests and record routed weights, times and directed connectivity in the pathway data.
