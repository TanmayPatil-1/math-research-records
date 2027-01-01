# Reproduce the service-day check

[Findings](README.md) · [GraphQL](plan.graphql) · [Request variants](query.py) · [Recorded responses](evidence/matrix.csv)

## Trace one passenger request

1. From this directory run `python3 -IB replay.py verify` with Python 3.12. This checks file hashes and tests the recorded results without starting Java. In the complete packet it also checks the shared map and configuration files.
2. Run `python3 -IB replay.py request platform.chair.standard`. The JSON asks for three itineraries departing at or after 09:13 CET, 28 December 2026. The platform IDs are `1:de:11000:900100020:2:52` and `1:de:11000:900003102:1:51`. OTP adds the feed prefix `1:`.
3. In [row 100 of the matrix](evidence/matrix.csv#L100), find `pair,platform.chair.standard`. Follow the IDs under `cost_before` and `cost_after` into [responses](evidence/responses.csv). The original entry `R023` has a window error. The patched entry `R042` identifies journey `J055`.
4. Find `J055` in the [leg table, rows 164–166](evidence/legs.csv#L164-L166). Trip `315044776` reaches platform 6 at 09:17. The `WALK` leg reports `F.PA6|F.PA1` in order and ends at 09:25:18 on platform 16. Trip `314923237` departs at 09:29:42 and arrives at Bellevue at 09:31:48.
5. Compare `platform.chair.slack114` and `platform.chair.slack115` under `pair`. The first switches to S7 trip `314875766` in journey `J058`. The second agrees with the [default 120 seconds](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/routing/api/request/preference/TransferPreferences.java#L37). These probes explain the boundary. They give no guidance on a safe physical transfer time.

For the bus alternative, `pair,bus-origin.chair.standard` gives response `R040` and journeys `J051` and `J052`. For the additional trip-cost policy, `pair,parent.chair.standard` gives `R038` before and `R056` after. The latter adds `J055` ahead of the same FEX → S5 itinerary `J037`. The three-lift detour is `J063`.

The list comparison uses each request’s earliest returned arrival. Thirty of the 31 lists missing a previous option are regular searches. The remaining case is `pair,parent.chair.automatic` under the permissive policy. With three results requested, RE3 → S9 enters first and an RB10 journey arriving at 09:59:18 drops out. That RB10 journey still appears in `parent.chair.extended`.

## Rebuild locally

Use the [main patch](../patches/closures.patch), the shared [map](../fixture/berlin.osm.pbf), [build](../fixture/build-config.json) and [router](../fixture/router-config.json) files, and two complete OTP classpaths from the [main build helper](../checks/classpath.py). Set `VBB_ZIP` to a local copy of the archive below. Set `BEFORE_FILE` and `AFTER_FILE` to text files containing one expanded classpath each, with absolute entries separated by colons on Linux. Set `JAVA_HOME` to JDK 25 and `WORKDIR` to an existing private workspace. The output directory must be new.

```sh
python3 -IB replay.py run \
  --vbb "$VBB_ZIP" --java "$JAVA_HOME/bin/java" \
  --before-cp-file "$BEFORE_FILE" --after-cp-file "$AFTER_FILE" \
  --out "$WORKDIR/berlin-service"
```

The optional `--fixture DIR` changes the shared input directory. Use `--before-cp` and `--after-cp` for literal classpaths. The script runs four graph builds and six servers sequentially. It binds to loopback and uses a local SIRI-FM source. No external data fetch or production endpoint is required. Keep generated archives, graphs, logs and HTTP replies private.

The [runner](engine.py) checks the input hashes and distinguishes the first transfer implementation on each classpath. It checks the Java source hashes for adjacent Maven source trees. With only binaries, verify source provenance separately. The [normalizer](records.py) checks transit times, stop order and permissions against the selected GTFS. It matches each reported `ElevatorUse` location to a lift reference on the [pinned PBF](lifts.py). A fresh run compares all four normalized tables byte for byte. The tables retain journey order, trip and stop IDs, scheduled times, walking durations, feature sequences, window lengths and routing errors.

The shared stop-cost builds logged 269 extra transfer searches and 1,113 stored alternative paths before, compared with 557 searches and 1,574 paths after. The proposal requires more work when building this graph. These counts do not measure latency in production.

## What was held constant

- [Selection](project.py) applies the Monday calendar and date exceptions. It keeps every trip calling at a member of the three groups in either direction. The Berlin stop identifiers begin with `de:11000:` and use `900100020`, `900003102`, `900003200` or `900003201`. The last two belong to Hauptbahnhof. Parent membership also qualifies. Of 51 source boarding stops in these groups, 39 have calls on the selected day. No previous-day spill into 08:00–11:00 was found. The frequency table was empty.
- [Scope](evidence/scope.json) covers all 151,494 calls on 5,747 trips, original stop and trip flags, shapes, referenced levels, parent stops and 1,763 applicable transfer rows. All retained calls allow regular pickup and drop-off. The projection deliberately omits GTFS pathways so the shared OSM station map supplies the transfer geometry. The source contains pathway records at all three groups. Of 1,737 boarding stops, 1,733 trigger OTP’s [ten-minute walk coverage check](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/graph_builder/module/stopconnectivity/StopConnectivityModule.java#L85-L115). A flagged stop can still have some walking links. Connections elsewhere can still use same-stop changes. We added no connecting streets or boarding flags.
- Both builds enable walk and wheelchair transfers and [elevator alternatives](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/standalone/config/buildconfig/TransferProfilesConfigMapper.java#L104-L122). That switch defaults to false and is needed for regular transfers to follow real-time closures. `strict` uses [OTP’s stop and trip defaults](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/routing/api/request/preference/WheelchairPreferences.java#L67-L72). `cost` sets `unknownCost=600` and `inaccessibleCost=3600` for stops in build and routing. `permissive` uses that graph and also sets those trip costs at routing time. Unknown accessibility remains unverified.
- Each configuration receives `open → four → pair → triple → reopen` in order. Of F.PA1 through F.PA6, the numbers marked unavailable are respectively none, 4, 4+5, 4+5+6 and none. F.A 9 and F.A 10 have no simulated outage. The harness waits for two polls per state and checks application logs for the changes. Each state has 49 requests, giving 1,470 recorded answers. The [checks](check.py) include restoration, reported lift exclusions, direct searches, reverse service and a one-transfer scan from each of the 14 active origin stops.
- `standard` uses a 20-minute departure search and at most three results. `direct` and `one` limit transfers to zero and one. `extended` requests 12 results over 60 minutes. `automatic` lets OTP choose the window. A blank `window_used` means the field was null. `chair` and `regular` switch the wheelchair request on and off. An absent result only describes the specified request.

## Sources and credits

**Powered by VBB: [www.vbb.de](https://www.vbb.de/)**. Verkehrsverbund Berlin-Brandenburg (VBB) supplied the [schedule via Mobility Database](https://files.mobilitydatabase.org/mdb-3233/latest.zip), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The rotating link was retrieved 1 January 2027. Its ZIP SHA-256 was `5bf0855623e20722ce5a87fa1c152a92591dff4c3488c8afcb6fb31d55a789cd`. A newer file cannot reproduce the pinned run. The archive stays external. The projected ZIP SHA-256 in the recorded Python 3.12 run was `f209084cb52ad8ecf1ca3f1ce6821b113e3d681120e029e42db28e73980e68f5`. ZIP compression can vary across systems. Filtering, repacking and normalized itinerary summaries are local changes.

Station data © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright), [ODbL 1.0](../licenses/ODbL-1.0.txt). The shared map and licenses accompany the main packet. The before build uses [OpenTripPlanner 1277201](https://github.com/opentripplanner/OpenTripPlanner/tree/127720170ecc3486057053b4146a1c3be82bbdc0). The after build adds the local proposal. Tanmay Patil directed the work. OpenAI Codex generated the supplemental tests, analysis and writing. Independent human review is pending. No operator or project endorsement is implied.
