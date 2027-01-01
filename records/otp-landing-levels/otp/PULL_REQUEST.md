# Preserve GTFS elevator landing levels in walking directions

### Summary

GTFS elevators between pathway nodes can produce `ElevatorUse` with two null levels and `UNKNOWN` direction, even when both endpoints have valid levels. Fill in missing boarding and alighting metadata from the mapped pathway endpoints after computing the existing hop count.

### Issue

The graph builder looks up each endpoint through the regular-stop index. Entrances, generic nodes and boarding areas can carry a `StopLevel` while being absent from that index. The existing step resolver already handles levels on the board and alight edges, including reversed trips.

The fallback reuses OTP’s numeric name for an unnamed level. A missing level stays missing. Equal indices still give an unknown direction. Hop count and explicit travel time stay unchanged. GTFS level indices encode relative order, and applying large index gaps to untimed rides can change route selection.

### Unit tests

Two new cases in `AddTransitEntitiesToGraphTest` build a bidirectional lift between generic nodes at −1 and 2.5. They check both board and alight edges, the named lower level, the numeric upper label, the one-level fallback and a supplied 45-second duration. Both tests fail on the original implementation. All five tests in the class pass with the change.

The local application and dependency build with one Surefire fork reported 10,341 passed, 20 skipped and no failures or errors. This includes 704 selected tests run separately with Checkstyle. A separate station replay exercised the GTFS reader, wheelchair request mapper, street search, walking instructions and GraphQL step mapping. No performance benchmark or hosted CI result is claimed.

### Documentation

The graph builder explains why the annotation fallback follows the hop calculation. No configuration or API changes are required. Rebuild the graph to populate the additional metadata.

### Bumping the serialization version id

The change populates existing edge metadata. It adds no serialized fields or types.

Tanmay Patil directed the work. OpenAI Codex produced the software, tests and writing.
