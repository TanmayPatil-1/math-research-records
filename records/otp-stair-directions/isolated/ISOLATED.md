# Do the step instructions mark station stairs?

The production mapper reported `StairsUse` on **all 5,552 directed stair links** after the instruction patch. It marked none of them on the build with the routing patch alone. The 129,834 other tested links kept identical results. These counts apply separately to each of the two request profiles.

| Feed | Directed stairs | Up | Down | Unknown | Signs retained | Other directions tested |
|---|---:|---:|---:|---:|---:|---:|
| VBB | 4,458 | 0 | 0 | 4,458 | 0 | 121,694 |
| MBTA | 910 | 455 | 455 | 0 | 313 | 7,940 |
| Edmonton | 184 | 86 | 86 | 12 | 147 | 200 |
| **Total** | **5,552** | **541** | **541** | **4,470** | **460** | **129,834** |

Each test traverses **one isolated directed edge** with real source fields. A bidirectional record contributes two tests per profile. The 5,460 stair records include 92 bidirectional Edmonton records. With walking and wheelchair preferences on both builds, the experiment covers 541,544 traversals. It measures instruction generation. It cannot establish how often passengers would encounter these links.

## Repeat the check

Set `LANDING` to the extracted [LandingLevels folder](https://github.com/TanmayPatil-1/math-research-records/tree/23302956344a492f1f05a04c85185228cabe9a1c/records/otp-landing-levels). Run here with Python 3.12.

```sh
python3 -IB scope.py --landing "$LANDING"
python3 -IB isolated.py --landing "$LANDING"
```

The [inventory](scope.py) checks source hashes and counts. The [independent reconstruction](isolated.py) generates every input, predicts all fields of both output tables and checks three SHA-256 digests against the [saved measurements](isolated.json). Add `--out new-folder` to materialize the three reconstructed tables, about 42 MB. A normal replay requires no network or Java installation.

To execute the [production probe](IsolatedSteps.java) again, supply JDK 25 and two classpath files. Use the build with `mode.patch` alone for `BEFORE` and the same build plus the instruction patch for `AFTER`. Each file contains a single expanded classpath with absolute paths. The two runs use separate JVMs in sequence. The checker compares every returned field with its predicted value.

```sh
python3 -IB isolated.py --landing "$LANDING" --jdk "$JAVA_HOME" \
  --before-cp-file "$BEFORE" --after-cp-file "$AFTER"
```

## What the probe exercises

The probe takes the two endpoints of a pathway and creates fresh `TransitPathwayNodeVertex` objects. It calls `PathwayEdge.createPathwayEdge` with the directed length, time, signed count, slope, sign text and stair-mode flag. The sign for the reverse traversal comes from `reversed_signposted_as`. The count and slope change sign. Modes 4 and 5 have separate graph builders and are excluded, including the 47 escalator records and one elevator record with counts in Edmonton. The controls consist of 129,560 walkway, 122 fare-gate and 152 exit-gate directions.

Both profiles use a direct `StreetSearchRequest` at 1.33 m/s, varying the wheelchair setting. Each edge traversal passes its initial and final states to `StatesToStreetStepsMapper`. The application’s `VerticalTransportationUseMapper` turns an individual stair step into `StairsUse`. The probe checks for exactly one step with the original distance and name source. It rejects invented floor labels. It bypasses GTFS import, station topology, route selection, entrance-step merging and GraphQL. The separate S5 experiment covers a multi-edge journey.

* **Direction.** A positive [GTFS stair count](https://gtfs.org/documentation/schedule/reference/#pathwaystxt) implies up, a negative one implies down. A missing count leaves the direction unknown. For the 460 signed stair links, the text and `FOLLOW_SIGNS` instruction survive. Unsigned stairs now use the existing street stair convention `CONTINUE` in place of the isolated first step’s `DEPART`.
* **Distance.** Only 421 stair directions have a positive supplied length. For others, a missing endpoint coordinate uses its parent station’s coordinate, then the spherical distance supplies the fallback length. The independent calculation uses haversine distance, a 6,371,010 m radius and coordinates rounded to seven decimals. Of the stairs, 240 display 0.00 m even though all have positive modeled travel time. The value describes horizontal distance.
* **Time and cost.** A positive traversal time takes precedence. Otherwise the probe uses length divided by walking speed, falling back to 0.4 m per counted step for a zero-length link. The direct walking profile multiplies seconds by 4 on counted stairs and 2 elsewhere. The wheelchair profile multiplies seconds by 5,000 on these stairs and 2 on controls. No tested slope exceeds 0.083 in magnitude. A zero-duration traversal has weight 1. Both builds agree on time, weight and displayed distance for every trial.

## Reading the reconstructed tables

The files are UTF-8 TSVs without headers. Their common key is feed, pathway ID and reverse flag (0 or 1).

* `links.tsv` adds mode, origin ID and latitude/longitude, destination ID and latitude/longitude, length, seconds, signed count, slope and sign text. Numeric defaults are zero.
* `before.tsv` and `after.tsv` add six fields for walking, then the same six for wheelchair routing. They give milliseconds, exact hexadecimal floating-point weight, displayed metres, step text, relative direction and stair direction. A dash in the final field of either group means no vertical feature. Use Python `float.fromhex` to read a weight.

Tanmay Patil directed this work. OpenAI Codex produced the code, tests and analysis. Independent human review is pending.

**Powered by VBB: [www.vbb.de](https://www.vbb.de/)** · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Data provided by the Massachusetts Department of Transportation (MassDOT). See the [MassDOT Developers License Agreement](https://github.com/mbta/gtfs-documentation/blob/02da961b963ba3d3a66042ca4d5bd19e21ce5c0a/developers-license-agreement.pdf). Contains information licensed under the Open Government Licence – City of Edmonton. [City licence](https://data.edmonton.ca/stories/s/City-of-Edmonton-Open-Data-Terms-of-Use/msh8-if28/).
