# Attribution and licenses

## Public timetable data

Source: [Fintraffic / digitraffic.fi](https://www.digitraffic.fi/en/railway-traffic/#gtfs), license [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See the [Digitraffic terms of service](https://www.digitraffic.fi/en/terms-of-service/) and [NeTEx documentation](https://www.digitraffic.fi/en/railway-traffic/#netex). The files are supplied as available, without warranty of accuracy or fitness. Use of the data does not imply endorsement.

The data was obtained on 29 December 2026. [Source metadata](evidence/sources.json) lists the source addresses, timestamps, sizes and checksums. The following changes were made for distribution.

- [GTFS passenger timetable](https://rata.digitraffic.fi/api/v1/trains/gtfs-passenger-stops.zip?on_date=2026-12-29). Six original text files were selected and recompressed as [schedule.zip](evidence/schedule.zip). The table contents are unchanged. This is an extract for analysis.
- [GTFS Realtime TripUpdates](https://rata.digitraffic.fi/api/v1/trains/gtfs-rt-updates). Three complete unmodified protobuf messages were named after their UTC header times. The offline checker embeds these messages and the matching `stops.txt` as base64.
- [Train histories](https://rata.digitraffic.fi/swagger/). Nine selected versions from six responses were projected onto fetch and service date, version, train number and selected public fields of commercial timetable rows. The [history extract](evidence/history.json) excludes unrelated data. Raw URLs are in [sources.json](evidence/sources.json).
- [NeTEx](https://rata.digitraffic.fi/api/v1/netex/FTR-netex.zip). The shared catalogue and line L timetable were selected and repackaged as [netex.zip](evidence/netex.zip) with original XML bytes.
- The [observations](evidence/observations.json), [call comparison](evidence/calls.csv), [static validator summary](evidence/validator.json) and example reports are derived. They preserve this attribution. Please keep this notice with redistributed evidence. [MobilityData's static validator](https://github.com/MobilityData/gtfs-validator/releases/tag/v9.0.1) was used separately and is not bundled.

## Code and writing

Tanmay Patil directed the project. OpenAI Codex generated the analysis, code, tests and documentation, and ran the reported checks. No independent human review or deployment is claimed.

- The original Railcheck Python and browser code is under the [MIT license](LICENSE-CODE). Redistribution of the standalone browser application also includes the [licenses for fflate, Papa Parse and pbf](web/THIRD_PARTY.txt), embedded in the file. The distribution includes no installed dependency folders.
- The [patch directory](patch/README.md) contains work based on [digitraffic-rail](https://github.com/tmfg/digitraffic-rail/blob/241312b28b89f7107ad73fe196d0404cc1e6fde1/LICENSE.txt), licensed under the [EUPL v. 1.2](patch/LICENSE.txt). The original license text is preserved. Changes to the source and additional tests were made on 29 December 2026.
- Original analysis and documentation use [CC BY 4.0](LICENSE-NOTES). All third-party material retains its own terms.
