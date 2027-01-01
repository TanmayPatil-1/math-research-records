# Credits and source terms

Tanmay Patil directed the work. OpenAI Codex produced the software, tests and writing. These are local engineering results. Independent human review is pending. No endorsement by the project or any data provider is implied. The files are supplied as is and are unsuitable for travel planning.

## OpenTripPlanner

[OpenTripPlanner at 12772017](https://github.com/opentripplanner/OpenTripPlanner/commit/127720170ecc3486057053b4146a1c3be82bbdc0) is distributed under the GNU Lesser General Public License, version 3 or later. The two original Java files in [upstream-sources.zip](data/upstream-sources.zip) are unmodified. The local patches dated 1 January 2027 change how the graph builder handles elevator landing levels and add tests. They follow the upstream license. See the [original notice](licenses/OpenTripPlanner.txt), [LGPL](licenses/COPYING.LESSER), [GPL](licenses/COPYING) and [Apache License](licenses/Apache-2.0). Only one patch is proposed for review. No compiled OpenTripPlanner code, Java distribution or validation binary is included.

## Transit data

Data provided by the Massachusetts Department of Transportation (MassDOT). The [MassDOT Developers License Agreement](https://github.com/mbta/gtfs-documentation/blob/02da961b963ba3d3a66042ca4d5bd19e21ce5c0a/developers-license-agreement.pdf) and its [text copy](licenses/MassDOT.txt) apply. The MBTA station file repackages four unchanged source tables from the [21 December 2026 archive](https://cdn.mbtace.com/archive/20261221.zip). The facility closure filter is a local simulation.

**Powered by VBB: [www.vbb.de](https://www.vbb.de/)**. [Verkehrsverbund Berlin-Brandenburg](https://files.mobilitydatabase.org/mdb-3233/latest.zip) supplied the VBB schedule under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). Three original tables were repackaged. The replay selects elevator links, their endpoints and parent stations. A separate counterfactual removes one supplied travel time. All computed traces are derivatives. The archive URL is mutable.

Contains information licensed under the Open Government Licence – City of Edmonton.

The [City of Edmonton licence](https://data.edmonton.ca/stories/s/City-of-Edmonton-Open-Data-Terms-of-Use/msh8-if28/) is version 1.0, July 2022. Edmonton Transit Service produced feed version `261126_1307`. The [city catalogue](https://data.edmonton.ca/d/urjq-fvmq) describes the feed. Three unmodified tables were repackaged from a [Mobility Database copy](https://files.mobilitydatabase.org/mdb-714/latest.zip). Computed results are derivatives. The mirrored archive was used for this analysis. Direct byte equality with an independently retrieved city archive has not been established.

[Mobility Database](https://files.mobilitydatabase.org/feeds_v2.csv) provided source references. Its [catalogue metadata](https://github.com/MobilityData/mobility-database-catalogs/blob/02e9e0f88b741841563ff0a2043e2079fb698474/README.md#license) is under [CC0](https://creativecommons.org/publicdomain/zero/1.0/). The underlying datasets have their own terms. [Source records](data/sources.json) identify the tables by SHA-256 so the replay works without relying on current upstream schedules. VBB source identity is based on the directory and member hashes.

The example stations and services in `feed/` and the five top-level ZIP files are synthetic. Optional local station inputs and outputs remain the responsibility of their holder. This packet includes none of those private files.
