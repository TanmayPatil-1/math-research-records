# Why the proposed fix leaves elevator timing alone

**The [timing diff](patches/experimental-timing.patch) is a rejected alternative.** It starts from the same clean source revision as the [proposed diff](patches/upstream.patch). Never stack the two. The offline replay compares both. The live replay runs this alternative only with `--experimental`.

GTFS [levels.txt](https://gtfs.org/documentation/schedule/reference/#levelstxt) specifies relative elevation. A higher index supports an `UP` instruction. The size of a gap cannot establish the number of physical floors, elevator speed or waiting time. OTP uses a level multiplier for elevators without a positive `traversal_time`. Moving the new lookup ahead of the hop calculation would also change that multiplier.

## A route switches to stairs

[The five-metre fixture](shortStairs.zip) puts an untimed elevator and a staircase between the same two generic nodes, at indices 0 and 8. The staircase has `pathway_mode=2` and no `stair_count`. The application’s wheelchair [request mapper](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/streetadapter/StreetSearchRequestMapper.java#L46-L84) sets walking speed to 1.0 m/s. The `none` filter adds no exclusions. The following [mapped results](evidence/mapped/changes.csv) cover both directions.

| Movement | Original | Proposed | Timing experiment |
| --- | --- | --- | --- |
| Lift alone, including boarding reserve | 110 s | 110 s | 250 s |
| Lift cost | 236 | 236 | 516 |
| Stair cost | 250 | 250 | 250 |
| Selected G0 → G8 | Lift, 110 s | Lift, 110 s | **Stairs, 5 s** |
| Selected G8 → G0 | Lift, 110 s | Lift, 110 s | **Stairs, 5 s** |
| Entrance → platform | Lift, 123 s | Lift, 123 s | **Stairs, 18 s** |
| Platform → exit | Lift, 125 s | Lift, 125 s | **Stairs, 20 s** |

The untimed lift receives 90 seconds of boarding reserve and 20 seconds per hop level. Weighted lift cost is twice that total in seconds plus 16. The experiment charges eight levels. The stair cost at 1.0 m/s is 5 × 2 × 25, which gives 250. Routing minimizes weighted cost. A shorter selected time can indicate loss of the lift choice.

## The same input under two request profiles

The [direct street request](evidence/changes.csv) enables wheelchair routing without the application mapper. It retains a walking speed of 1.33 m/s. This affects where a switch occurs. In particular, a 12 m staircase triggers a switch in the direct profile only. A five-metre staircase triggers a switch in the application profile only.

| Fixture | Speed | Stair cost | Original and proposed | Timing experiment |
| --- | ---: | ---: | --- | --- |
| [5 m, blank count](shortStairs.zip) | 1.0 m/s | 250 | Lift | Stairs |
| 5 m, blank count | 1.33 m/s | 187.95 | Stairs | Stairs |
| [12 m, blank count](sparseLevels.zip) | 1.0 m/s | 600 | Lift | Lift |
| 12 m, blank count | 1.33 m/s | 451.1 | Lift | Stairs |
| [12 m, 24 steps](countedStairs.zip) | 1.0 m/s | 60,000 | Lift | Lift |
| 12 m, 24 steps | 1.33 m/s | 45,110 | Lift | Lift |

The costs in this table are calculated from the input records and request parameters. The Java traces contain the chosen link and its actual weight. At 1.33 m/s the router truncates the 12 m link to 9,022 ms and the 5 m link to 3,759 ms. The latter is cheap enough for all three direct-profile builds to choose stairs. That is pre-existing behavior. The proposed label change leaves it intact.

Adding a count of 24 is the only change between the two 12 m fixtures. [PathwayEdge.isStairs()](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/model/edge/PathwayEdge.java#L200-L202) tests for a nonzero count. [Wheelchair reluctance](https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/model/edge/StreetEdgeReluctanceCalculator.java#L43-L69) then applies an additional factor of 100.

The `stepFree` test filter explicitly excludes GTFS modes 2 and 4. Every synthetic stair case then retains the elevator, at 110 seconds per movement in the proposed build and 250 seconds in the experiment. This filter is a diagnostic. It does not establish accessibility. MobilityData Validator 9.0.1 reported missing recommended fields in these fixtures, with no errors. The omissions are deliberate [test inputs](evidence/validator.json).

## Observed effects in the station samples

* **Edmonton.** Under both profiles, the experiment changes 22 of 54 untimed directed elevator traversals. Under each filter, 34 of 432 search requests become longer, 22 by 20 seconds and 12 by 40 seconds. Both filters produce the same set of 34 affected directions. No station link sequence changes. For example, the entrance-to-platform query `E180 → 78301` at Belvedere follows `Belv-01` up and `Belv-04` down. Both original and proposed builds take 220 seconds. The experiment takes 260 seconds.
* **MBTA and VBB.** All 2,050 movements have a supplied time. None change duration. For VBB pathway `219490`, the supplied 263 seconds remain in force and the total with reserve is 353 seconds. Only the separate `stationVBBTest` counterfactual removes this value. In that test the experiment changes the estimate from 110 to 170 seconds.
* **Parallel lifts.** In the synthetic `base` fixture the experiment changes the selected elevator from the untimed local to a timed express for four requests. Together with four staircase switches in the relevant fixture, these account for all eight experimental link-sequence changes per profile.

These checks test fixed station graphs at a pinned software revision. There is no measured elevator travel time against which to score the estimates. The only proposed change restores wayfinding fields. [Source terms](NOTICE.md) apply.

Contains information licensed under the Open Government Licence – City of Edmonton. Data provided by the Massachusetts Department of Transportation (MassDOT). **Powered by VBB: [www.vbb.de](https://www.vbb.de/)**.
