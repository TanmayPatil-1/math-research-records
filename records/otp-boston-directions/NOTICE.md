# Sources, rights and attribution

Macedon engineering review, 1 January 2027. Tanmay Patil directed the work. OpenAI Codex generated the local level patch, test fixtures, replay harnesses, analysis and writing. Independent human review is pending. Upstream contributors and providers retain credit and rights in their work. No project or agency endorsement is implied.

## OpenTripPlanner

The [release sources](otp/source.json) come from [2.10.0 at 521cd5d](https://github.com/opentripplanner/OpenTripPlanner/tree/521cd5d8acaae628878f43bf5946f4942c118548). The [later source](otp/prior/source.json) pins [PathwayEdge at 1277201](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/model/edge/PathwayEdge.java#L200-L202). It documents the existing signed-count predicate and is excluded from compilation. The original [notice](otp/OpenTripPlanner.txt), [LGPL](otp/COPYING.LESSER), [GPL](otp/COPYING) and [Apache License](otp/Apache-2.0) accompany the selected sources.

The [directions-only patch](otp/directions.patch) dated 1 January 2027 and the [level experiment](otp/release.patch) and [stair control](otp/stair-control.patch) dated 31 December 2026 follow OTP’s LGPL 3 or later terms. The stair correction belongs to [VillePihlava’s #8027](https://github.com/opentripplanner/OpenTripPlanner/pull/8027), based on [ricardovargasri’s #7965](https://github.com/opentripplanner/OpenTripPlanner/pull/7965). The control adapts just the predicate to the release API. The OTP binary is an external dependency.

## Digitransit

[HSLdevcom/digitransit-ui](https://github.com/HSLdevcom/digitransit-ui/tree/8544467cff0fdbd55569f872a3db4b7ac1c09541) supplies [17 unchanged files](client-source.json) including components and English, Finnish and Swedish translations. Its [package](digitransit-ui/package.json) lists [AGPL 3](digitransit-ui/LICENSE-AGPL.txt) or [EUPL 1.2](digitransit-ui/LICENSE-EUPL.txt). The [local adapter](client/render.mjs) and [locked dependencies](client/package-lock.json) are separate. No installed dependencies or compiled client are included.

## Transit

**Data provided by the Massachusetts Department of Transportation (MassDOT).** Use is subject to the [Developers License Agreement](https://github.com/mbta/gtfs-documentation/blob/02da961b963ba3d3a66042ca4d5bd19e21ce5c0a/developers-license-agreement.pdf) ([text](fixture/MassDOT.txt)). The [21 December 2026 MBTA archive](https://cdn.mbtace.com/archive/20261221.zip) has SHA-256 `a21264e080294e9515cc8ef5a1953a3534eec7c5cae65d8843ea6f27c379efde`. The [subset](fixture/orange.zip) retains the 459 Orange Line trips active on 31 December 2026, 9,180 approximate stop times, 815 station elements and 3,013 pathways. The [extraction code](checks/field.py) also creates a separate diagnostic version with sign text replaced by IDs on non-elevator rows.

All retained agency, level, stop and pathway rows matched four separately archived source tables field by field. The full schedule ZIP and original map XML are outside this packet. With those originals, `python3 -IB checks/field.py --mbta "$MBTA_ARCHIVE"` and `python3 -IB checks/field.py --osm "$HAYMARKET_XML" "$JACKSON_XML"` check the source hashes and transformations.

The two synthetic GTFS feeds and pedestrian grid are fictional. Archived [explicit](evidence/validator_explicit.json) and [competing-lift](evidence/validator.json) summaries came from [MobilityData GTFS Validator 9.0.1](https://github.com/MobilityData/gtfs-validator/releases/tag/v9.0.1). The timed example had no notices. The competing-lift example lacked one recommended traversal time.

## Streets

© [OpenStreetMap contributors](https://www.openstreetmap.org/copyright). The [derived highway database](fixture/highways.json) and generated PBF are available under [ODbL 1.0](fixture/ODbL-1.0.txt). The [converter](checks/field.py) pins both original XML digests and bounding boxes from the 31 December 2026 API v0.6 snapshots near Haymarket and Jackson Square. It retains highway ways, referenced nodes and selected routing tags. Relations and editor account metadata are excluded. Live snapshots may differ.

## Privacy

The review uses public station coordinates and synthetic requests. It includes no passenger records, private communications, credentials, request headers or server logs. Public attribution in upstream notices, institutional contacts in package and feed metadata, and fictional example contacts remain intact.
