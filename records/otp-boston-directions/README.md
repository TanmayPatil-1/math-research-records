# Where does the elevator go?

[Worked example](NOTE.md) · [Verification](VERIFICATION.md) · [Sources and terms](NOTICE.md)

**At Haymarket, an elevator instruction lacked the name of the platform it served.** A [local OpenTripPlanner 2.10.0 patch](otp/directions.patch) restores the missing landing names and direction while keeping the original travel time calculation. In an isolated Digitransit client, “Elevator” became “Elevator to floor Orange Line platforms”. Across 30 paired Boston requests the directions change restored destination text in all 26 wheelchair comparisons. The four regular comparisons were unchanged. The first train stayed the same in all 30.

**An existing upstream stair correction changed the train.** We adapted [VillePihlava’s merged #8027](https://github.com/opentripplanner/OpenTripPlanner/pull/8027), based on [ricardovargasri’s #7965](https://github.com/opentripplanner/OpenTripPlanner/pull/7965), to the older release as a [one-line control](otp/stair-control.patch).

[**Open the offline viewer**](Viewer.html) after extracting the ZIP. Choose English, Finnish or Swedish, then move the clock across the one-second boundary between 09:00:44 and 09:00:45.

**Which patch to review.** Start with [directions.patch](otp/directions.patch). The earlier [timing experiment](otp/release.patch) also changed routes in a two-lift control and removed a public helper. The directions patch keeps that helper. In the control it restores “Ground” and “Fourth” while keeping the original 140-second approach. It reproduces the same 40 Boston response bodies and 602 timing hashes as the timing experiment. [Check the comparison](VERIFICATION.md#directions-only-replay).

## One wheelchair request, four configurations

For an earliest departure of 09:02 EST on 31 December 2026, the model returned the following first subway options from Haymarket to Jackson Square. The two rightmost columns give the client’s exact English elevator rows.

| Configuration | Approach | First train | Trip end | Haymarket | Jackson Square |
| --- | ---: | ---: | ---: | --- | --- |
| Release | 42 s | 09:04 | 09:21 | No row | Elevator |
| Directions only | 42 s | 09:04 | 09:21 | No row | Elevator to floor Street |
| Stair correction | 196 s | 09:11 | 09:28 | Elevator | Elevator |
| Both | 196 s | 09:11 | 09:28 | Elevator to floor Orange Line platforms | Elevator to floor Street |

[Read the exact rows in English, Finnish and Swedish](evidence/0902.csv). Feed names keep their original language.

In a separate sweep of **301 consecutive start times** from 08:59:30 to 09:04:30, the stair correction moved the first train seven minutes later for [154 starts](evidence/window.csv), 09:00:45 through 09:03:18 inclusive. These are adjacent inputs to one model. They give no estimate of passenger impact.

## Check it offline

Run from this folder with Python 3.12. [Optional Java and React reruns](VERIFICATION.md) reproduce the original responses and the one-second comparison.

```sh
python3 -IB directions.py
python3 -IB replay.py --example
python3 -IB viewer.py
```

**Scope.** Local engineering test only. The timetable includes just the Orange Line, all stop times are approximate, and the street graph covers two clipped areas. The experiment excludes live outages, other routes and physical accessibility checks. Agency deployment and endorsement are outside this review. These results are unsuitable for travel advice.

Data provided by the Massachusetts Department of Transportation (MassDOT). Street data © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright), [ODbL 1.0](fixture/ODbL-1.0.txt).
