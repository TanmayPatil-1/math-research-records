# Sources, rights and credit

Tanmay Patil directed this work. OpenAI Codex produced the code, tests, analysis, proofs and writing. This is an independent technical record. It has not been peer reviewed or endorsed by MobilityData.

The upstream source, tests, generated code and Gradle files are from [MobilityData/gtfs-validator, commit 037da04](https://github.com/MobilityData/gtfs-validator/tree/037da041e995dd27fff6851a74a964bd205cc610). Copyright in the original work remains with its contributors. Upstream material and changes to it are distributed under the [Apache License 2.0](upstream/LICENSE). Patch files identify the proposed changes. The [loopback test fixture](upstream/2294.patch) comes separately from davidgamez’s [PR #2294](https://github.com/MobilityData/gtfs-validator/pull/2294) at [0c5ee8a](https://github.com/MobilityData/gtfs-validator/commit/0c5ee8ac2ea9844eaf788ffa2eb67da02369f5b1).

The archive’s [original code license](../../LICENSE-CODE) and [notes license](../../LICENSE-NOTES) apply to original standalone tools and notes, subject to the upstream terms above. Third-party rights are unchanged.

The synthetic fixtures are controlled examples for testing. They are unsuitable for travel planning. The [zone](evidence/zone-sources.csv) and [group](evidence/group-sources.csv) lists identify archived Mobility Database and transport.data.gouv.fr resources by provider, URL and digest. The original feeds remain under provider terms and are excluded. Several snapshot URLs may now serve different files. The [GTFS Schedule reference](https://github.com/MobilityData/gtfs.org/blob/ff9a8b3c65c811c23ef7534282c15b9438d7f8ee/docs/en/documentation/schedule/reference.md#L802-L826) describes the location geometry.

The notice catalogue includes a separate [description of the runtime instrumentation](notice-catalogue/REPLAY.md). The reader is an experimental local tool. Opening a file reads its contents into browser memory. No server is required.
