# Review note for OpenTripPlanner maintainers

[The patch](patches/closures.patch) targets [dev-2.x at 12772017](https://github.com/opentripplanner/OpenTripPlanner/commit/127720170ecc3486057053b4146a1c3be82bbdc0). It extends the build-time logic introduced in [#8258](https://github.com/opentripplanner/OpenTripPlanner/pull/8258), which documented the original limitation. The contribution here is a reproducible Berlin case, a bounded search change and tests for the tradeoff. This is a local review draft.

## Reproduce the failure

1. Build with `transfers.elevatorAlternatives` enabled and OSM elevator `ref` mapped to the facility ID. Use [these settings](fixture/build-config.json) and [this wheelchair policy](fixture/router-config.json).
2. With lifts open, the preferred path from Hauptbahnhof platform 6 to 16 uses `F.PA4`. Removing that lift gives a new path using `F.PA5` and `F.PA1`. No subset of the original path’s lift IDs includes PA5.
3. Report both PA4 and PA5 unavailable through SIRI-FM. The original lookup exhausts its two candidates. A fresh street search with the closures enforced takes 498 seconds via `F.PA6` and `F.PA1`. That path reaches the scheduled train. The [API check](checks/outages.py) closes PA6 too, then restores it and finally reopens all the lifts.

## Change and cost

For each source, destination and transfer profile, retain all searches for nonempty subsets of the preferred path’s lift IDs. Process closure sets in rounds of increasing size. At the start of each round, form candidates from the union of IDs on the paths found so far. For any *additional* candidate, skip it if an existing path stays open or an earlier unsuccessful search used a subset of the same closures. Share a search across targets with the same source, profile and closure set.

The primary path comes first. Original alternatives retain priority over added detours, even if a new route happens to cost less. Sort additional groups by closure count, then use profile cost, duration and sorted IDs. Deduplicate by IDs and cost criteria. Different paths with equal keys can represent a tie. The general ordering guarantee concerns those classes. The Berlin test separately checks the actual ordered edges within each graph.

| Fixture, shared cost policy | Original extra searches | Patched extra searches | Original stored paths | Patched stored paths |
|---|---:|---:|---:|---:|
| Two trips | 2 | 7 | 4 | 7 |
| Fourteen platforms | 189 | 369 | 539 | 821 |
| [Service day](service/VERIFICATION.md) | 269 | 557 | 1,113 | 1,574 |

Path totals in the table cover transfers with tracked facilities. The platform fixture also has 103 plain paths. The serialized platform graph grew from 308,642 to 349,002 bytes in these builds. Both independent rebuilds gave those sizes. The map is tiny and concentrated on this station. Relative sizes and durations need a network-scale benchmark before operational use.

**Limit.** For a preferred path with more than eight tracked IDs, keep the existing single all-IDs avoidance fallback. Otherwise, once the union exceeds eight distinct IDs, finish the already queued round. Later rounds keep only the original subsets. A transfer can thus store paths referencing more than eight distinct lifts. Before overflow, the candidate sets are nested within at most eight IDs. Subsequent original subsets fit within that same set. This gives at most 255 distinct extra searches per transfer before sharing. The platform sample’s largest union was six. Its largest searched closure had four IDs.

## Evidence and limits of the proof

[Coverage.lean](proof/Coverage.lean) treats any fixed family of valid paths for one transfer. Each path uses a set of lift IDs. Closing lifts only removes paths. The theorem assumes a valid seed, preservation of the used-ID sets, a complete search for a valid route, storage of a representative of every successful answer, and at most eight distinct IDs across the final stored routes when instantiated with limit 8.

Why consider only known IDs? After round `k−1`, if a feasible closure of size `k` blocks every stored path, removing one closed ID must expose a stored path. That path has to use the removed ID. Repeating for each ID shows they are all already known. A successful next search then covers the closure. To handle an arbitrary closure at the end, intersect it with the final known IDs. Unknown IDs cannot block stored routes. [The proof transcript](proof/checked.txt) records the axioms and fresh kernel check.

This establishes existence under the stated assumptions. It does not establish cost optimality, completeness of Java’s search, or that a particular train can be boarded. [OTP’s duration strategy](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/astar/src/main/java/org/opentripplanner/astar/strategy/DurationSkipEdgeStrategy.java#L8-L12) optimizes generalized cost and warns of incomplete results under a duration limit. [The pattern filter](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/place/nearbystopfinder/PatternNearbyStopFilter.java#L31-L38) also discusses stops newly reachable after a closure. A miss on a smaller closure can make pruning unsound if the search fails that assumption. The matrix checked the implication on every one-bit extension of every no-path case in this sample.

The street reference uses the two-argument provider with all sources and targets eligible. It bypasses transit-pattern filtering, checks profile acceptance and uses the same routing engine as the build. Request-specific recalculation can still reject a transfer. Real-time updates, filtering, the train schedule and loss of individual itinerary alternatives are tested separately in [the passenger comparison](service/README.md).
