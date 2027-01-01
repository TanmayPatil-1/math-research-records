# How to check the 09:02 result

**Status** · EXACT COMPUTATION (finite cases). The transfer times and dates come from local models. No rider behavior or operator deployment was measured.

[Results](README.md) · [Replay](VERIFICATION.md) · [Credit and terms](NOTICE.md)

Run `python3 -IB replay.py --example` or open the [eight walking legs](evidence/0902.csv). Each pair of rows is the first returned subway option under one configuration. Times are EST on 31 December 2026. Data provided by MassDOT. Street data © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright).

1. **Hold the route fixed.** Compare `signed` and `both`. Both approaches begin at 09:07:44 and take 196 seconds to platform 70024. Both board trip 79950014 at 09:11 and reach the final street point at 09:28. Only `both` supplies the two level names. The API reports DOWN from Street to Orange Line platforms and UP from Platform to Street. The [client](digitransit-ui/src/client/utils/indoorUtils.js) uses the destination name for elevator wording. An unknown direction with a supplied name still gives the full text.
2. **Hold the graph fixed.** Compare `release` and `signed`. At 09:02 there are 120 seconds left before trip 79950013 at 09:04. A 42-second approach fits. A 196-second approach misses it. The [subway boarding allowance](evidence/defaults.txt) is zero. The 120-second transfer allowance applies between transit legs, and this trip has one transit leg. The [one-second checks](evidence/window.csv) place the last eligible starts for 09:04 at 09:03:18 and 09:00:44 respectively.
3. **Identify the steps.** Ordinary responses omit pathway IDs. In the [separate labelled run](evidence/trace.csv) the release crosses `haecl-020` and `haecl-030`, each with `stair_count=-19`. They have no supplied length or time and zero graph distance. [Tested individually](evidence/edges.csv), each adds 0 ms on release and 5,629 ms with the upstream predicate. The corrected route instead uses elevator `haecl-016`. Its 60-second ride and 90-second elevator boarding reserve contribute 150 seconds. Wheelchair mode penalizes stairs without guaranteeing exclusion.

The [graph probe](checks/GraphProbe.java) found 128 descending stair links. Of these, 48 gained elapsed time and 80 with positive distance changed routing weight alone.

All 120 labelled walks agree with ordinary runs on non-step leg fields and entrance and elevator objects. Tied routes can follow different links, so the precise ordinary path remains uncertain. [Independent shortest-path searches](checks/graph.py) show that every encoded elevator-free walk from `door-haecl-congress` to 70024 descends at least two links and 36 steps. The traced release path descends 38.

## Why the two patches differ

The [directions-only patch](otp/directions.patch) fills absent endpoint levels **after** computing the number of levels used for timing. It preserves the public lookup method. The field names `patched` and `both` originally referred to the earlier experiment in [replay.py](replay.py). For Boston, [directions.py](directions.py) reproduced the same 30 ordinary response bodies, 10 labelled controls and 602 one-second response hashes in those slots. The matching client output follows from the identical input bodies.

The comparison is different for an untimed lift. In the two-lift example, the directions-only approach still takes 140 seconds and the exit 153 seconds. All four responses differ from the release only in the elevator endpoint names, levels and direction. Changing timing would cause a different lift to be selected.

### Earlier experiment

The [builder](otp/AddTransitEntitiesToGraph.java) looks up regular stops by vertex ID. Generic landings and entrances can already carry levels. [Reading the actual endpoints](otp/release.patch) restored 256 labels on 128 directed Boston lift movements. All had times. Eight computed index gaps changed from 1 to 0.5 with no timing change. This experimental patch replaces a public helper with a private one. It is retained to reproduce the timing difference.

In the [fictional two-lift feed](fixture/elevator-levels.zip), the untimed lift changes from 110 to 170 seconds including boarding. The timed lift stays at 135. The full approach changes from 140 to 165 seconds and exit from 153 to 178. In the [single timed lift control](fixture/elevator-explicit.zip), access stays at 193 seconds and exit at 206. GTFS [level indices](https://github.com/MobilityData/gtfs/blob/68a4380eff479acf29f8feaa48eb002706f1868c/gtfs/spec/en/reference.md) describe relative positions. OTP supplies the timing rule.
