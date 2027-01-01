# What the wheelchair settings change

The [original accessibility guide][manual] includes a sample for allowing stops and trips with unknown status. Copying it also cuts the wheelchair stair multiplier from **100 to 25**. On a five-second stair link, that changes the routing weight from **25,000 to 6,250**. The time remains five seconds.

The [guide patch](patches/accessibility-guide.patch) removes the unrelated street settings and empty updater list. The [revised sample](evidence/config/revised.json) still allows stops and trips explicitly marked inaccessible, with a higher cost. Merge only the intended fields under `routingDefaults.wheelchairAccessibility`. A finite penalty can still leave an inaccessible option in the results.

## Seven settings checks

The [probe](checks/Defaults.java) explicitly enables wheelchair routing for each request. The table shows the settings parsed by OpenTripPlanner [at revision 12772017][revision]. **Strict** requires an accessible status. Each numeric pair gives the extra generalized cost in seconds for **unknown / inaccessible** status. These are preference values. The probe traverses synthetic station links and makes no journey queries.

| Input | Stops | Trips | Elevators | Stair multiplier | Stair weight |
| --- | --- | --- | --- | ---: | ---: |
| `RouterConfig.DEFAULT` | Strict | Strict | 20 / 3,600 | 100 | 25,000 |
| [Empty object](evidence/config/empty.json) | Strict | Strict | 20 / 3,600 | 100 | 25,000 |
| [Original guide](evidence/config/manual.json) | 600 / 3,600 | 600 / 3,600 | 20 / 3,600 | 25 | 6,250 |
| [Revised guide](evidence/config/revised.json) | 600 / 3,600 | 600 / 3,600 | 20 / 3,600 | 100 | 25,000 |
| [All set to false](evidence/config/costs.json) | 600 / 3,600 | 600 / 3,600 | 20 / 3,600 | 100 | 25,000 |
| [Only costs supplied](evidence/config/specified.json) | 600 / 840 | 160 / 3,600 | 23 / 3,600 | 100 | 25,000 |
| [All set to true](evidence/config/strict.json) | Strict | Strict | Strict | 100 | 25,000 |

The [configuration parser][parser] handles each entity type separately. Setting `onlyConsiderAccessible` to `false` enables costs. Supplying either cost alone also enables costs and leaves the other at its default. Pairing `true` with a cost is a configuration error. See the [request reference][request] and [default values][defaults]. Other filters still apply. For example, [an out-of-service elevator][lift] is excluded before its accessibility cost is considered.

## Check the arithmetic

Each setting is tested on three [station links][edge]. All have a supplied time of 5 seconds and length of 7 metres. The [wheelchair request mapping][mapping] gives a base weight of 5 × 2 = 10. The [cost calculation][calculation] then applies the relevant factors.

* **Stairs.** The link has 19 steps, zero slope and an inaccessible flag. Both builds recognize the nonzero count. The flag contributes a factor of 25 in every case. The extra stair factor yields 10 × 25 × 100 = 25,000, or 10 × 25 × 25 = 6,250 with the original example. This test isolates the configuration effect on a counted staircase.
* **Slope.** Two accessible links without stairs exceed the configured slope limit by one and two percentage points. With `slopeExceededReluctance` at 1, the multiplier is 1 plus the number of excess percentage points. The two weights are **20 and 30**. Both the default 0.083 and the original sample’s 0.08333 [round to 0.083][ratio]. The tested slopes are therefore 9.3% and 10.3%.

## Reproduce offline

From the extracted directory, run the [Python 3.12 verifier](checks/defaults.py). Only the standard library is needed.

```sh
python3 -IB checks/defaults.py
```

It reconstructs the revised page from the supplied patch, compares both JSON examples byte for byte, and verifies all six configuration files plus the built-in default. It checks every field of [the seven saved rows](evidence/defaults.tsv), allowing an absolute error of 0.000000001 only for the two floating-point slope weights. A dash indicates that the cost is inactive under strict filtering.

### Repeat the Java measurements

Use a trusted JDK 25 and a local build from [the build instructions](NOTE.md#build-the-eight-variants). The original and combined builds gave the same results. For each one, set `CHECKOUT` to its root, `JDK25` to the JDK home and `CP_FILE` to a new file outside the study. The [classpath helper](checks/classpath.py) reads the Maven report for `DefaultTransferSearchTest`. Skip the first command if the classpath file already exists for that build.

```sh
python3 -IB checks/classpath.py "$CHECKOUT" "$CP_FILE"
python3 -IB checks/defaults.py --jdk "$JDK25" --classpath-file "$CP_FILE"
```

The second command compiles just the probe in a temporary directory. It uses the actual router configuration parser and compares all seven fresh rows to the same expectations. No server, map, schedule or network connection is needed for the replay.

### Check the slope limits separately

On the original build, a factor of **0** removed the extra slope cost. Both links had weight 10. A factor of **−1** caused `IllegalArgumentException` during [preference construction][range], before either link was traversed for that input. The [nonnegative range][units] makes the old advice to supply a negative value unsafe. See the [help correction](patches/slope-help.patch) and [regeneration steps](NOTE.md#regenerate-the-slope-help).

To repeat this additional check on a POSIX system, use the same `JDK25` and `CP_FILE`. These two inputs are separate from the seven saved scenarios. The final command is expected to fail on the negative input. The first two data rows of `bounds.tsv` in the temporary directory contain the default and zero results.

```sh
trial=$(mktemp -d)
printf '%s\n' '{"routingDefaults":{"wheelchairAccessibility":{"slopeExceededReluctance":0}}}' > "$trial/zero.json"
printf '%s\n' '{"routingDefaults":{"wheelchairAccessibility":{"slopeExceededReluctance":-1}}}' > "$trial/negative.json"
"$JDK25/bin/java" -Xmx256m -XX:ActiveProcessorCount=1 -cp "$(cat "$CP_FILE")" \
  --source 25 checks/Defaults.java "$trial/bounds.tsv" "$trial/zero.json" "$trial/negative.json"
```

[revision]: https://github.com/opentripplanner/OpenTripPlanner/commit/127720170ecc3486057053b4146a1c3be82bbdc0
[manual]: https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/doc/user/Accessibility.md#L23-L79
[request]: https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/doc/user/RouteRequest.md#L180-L201
[defaults]: https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/routing/api/request/preference/WheelchairPreferences.java#L18-L81
[parser]: https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/standalone/config/routerequest/WheelchairConfig.java#L154-L199
[mapping]: https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/streetadapter/StreetSearchRequestMapper.java#L110-L136
[edge]: https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/model/edge/PathwayEdge.java#L90-L135
[calculation]: https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/model/edge/StreetEdgeReluctanceCalculator.java#L47-L72
[lift]: https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/street/src/main/java/org/opentripplanner/street/model/edge/ElevatorHopEdge.java#L164-L184
[ratio]: https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/core/utils/src/main/java/org/opentripplanner/utils/lang/Units.java#L160-L162
[range]: https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/application/src/main/java/org/opentripplanner/routing/api/request/preference/WheelchairPreferences.java#L121-L132
[units]: https://github.com/opentripplanner/OpenTripPlanner/blob/127720170ecc3486057053b4146a1c3be82bbdc0/core/utils/src/main/java/org/opentripplanner/utils/lang/Units.java#L30-L60
