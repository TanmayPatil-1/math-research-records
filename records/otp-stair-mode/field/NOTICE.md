# Sources, changes and reuse

Tanmay Patil directed the work. OpenAI Codex prepared the software, analysis and local tests on 1 January 2027. Independent human review is pending. No agency, data provider or project endorsement is implied. The results are provided as is and are unsuitable for travel planning.

The [source inventory](inputs/sources.json) records URLs, versions, sizes and SHA-256 digests. Archive contents may change or disappear. The local verifier never downloads inputs. The pinned schedule copies come from MobilityData. Their identity with a separately retrieved publisher ZIP has not been verified.

## Berlin and Brandenburg

**Powered by VBB: [www.vbb.de](https://www.vbb.de/)**

[Verkehrsverbund Berlin-Brandenburg](https://unternehmen.vbb.de/fileadmin/user_upload/VBB/Dokumente/API-Datensaetze/gtfs-mastscharf/GTFS.zip) schedule data are licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). S-Bahn Berlin GmbH is the operator of the selected services. The [Mobility Database snapshot](https://files.mobilitydatabase.org/mdb-3233/latest.zip?generation=1798165146152072) has a last-modified date of 25 December 2026. The catalogue identifies this feed as `mdb-3233`.

[The local S5 ZIP](inputs/s5.zip) contains selected and re-serialized GTFS records with complete stop sequences for the included trips. The script retains the original source field values. The separately generated diagnostic version substitutes pathway identifiers for sign text. Computed station results, schedule tables, UI summaries, fine-grid tables and API records are derivatives. The viewer shows station segments schematically.

## Street network

© [OpenStreetMap contributors](https://www.openstreetmap.org/copyright). OpenStreetMap data are available under the [Open Database License, version 1.0](https://opendatacommons.org/licenses/odbl/1-0/). See the [local licence](licenses/ODbL-1.0.txt).

The [original Neuenhagen public map request](https://api.openstreetmap.org/api/0.6/map?bbox=13.6976000,52.5192000,13.7020000,52.5219500) was made on 1 January 2027 at 21:45 UTC. [The complete reduced map database](inputs/roads.json) and its [OSM PBF encoding](inputs/roads.osm.pbf) are offered under ODbL 1.0. [The conversion script](mapdata.py) retains 80 highway ways, 326 referenced nodes and a selected set of tags. It omits relations, contributor metadata and other elements. The original live map can change. The replay uses the bundled derivative, and the routing results incorporate its street geometry.

## Bucharest

The catalogue lists Asociația de Dezvoltare Intercomunitară pentru Transport Public București – Ilfov (TPBI). The feed attributes authority to ADTPBI. METROREX SA operates the metro routes analyzed here. The schedule reports FlashWeb IT as publisher and version `6.41.1`. Sources are the [listed publisher endpoint](https://gtfs.tpbi.ro/regional/BUCHAREST-REGION.zip) and the [Mobility Database snapshot](https://files.mobilitydatabase.org/mdb-2098/latest.zip?generation=1798591625197221) for `mdb-2098`, examined 1 January 2027. Redistribution terms could not be confirmed. This packet reports aggregate results, attribution and file hashes. It omits Bucharest input rows, pathway and station IDs, coordinates, native traces and validator samples. Optional reproduction requires an independently authorized local copy. Keep all locally generated files subject to the applicable terms.

## Metadata and software

* The [Mobility Database catalogue](https://files.mobilitydatabase.org/feeds_v2.csv) supplied metadata and feed references. Its [catalogue terms](https://github.com/MobilityData/mobility-database-catalogs/blob/02e9e0f88b741841563ff0a2043e2079fb698474/README.md#license) designate the metadata [CC0](https://creativecommons.org/publicdomain/zero/1.0/). The individual feeds have separate conditions.
* [OpenTripPlanner](https://github.com/opentripplanner/OpenTripPlanner/commit/127720170ecc3486057053b4146a1c3be82bbdc0) uses the GNU Lesser General Public License, version 3 or later. The source transformations in [control.py](control.py) create temporary copies of the upstream graph builder and pathway edge to test two isolated changes. The graph probe draws on the local station replay harness used in the related elevator review. These modifications and the Java probe follow the upstream license. See the [upstream notice](licenses/OpenTripPlanner.txt), [LGPL](licenses/COPYING.LESSER), [GPL](licenses/COPYING) and [Apache License](licenses/Apache-2.0).
* [MobilityData’s GTFS Schedule Validator 9.0.1](https://github.com/MobilityData/gtfs-validator/releases/tag/v9.0.1) supplied validation findings. The [GTFS Schedule specification](https://github.com/MobilityData/gtfs/blob/68a4380eff479acf29f8feaa48eb002706f1868c/gtfs/spec/en/reference.md#L752-L780) defines the pathway fields. No validator, JDK or compiled OpenTripPlanner code is included.
* The small [control tables](inputs/controls.zip) describe fictional locations made for this study.
