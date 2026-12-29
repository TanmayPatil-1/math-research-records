# Four platforms appeared in live updates despite an unused-stop warning

The Massachusetts Department of Transportation (MassDOT) provides the schedule and real-time data used here. This independent audit covers one MBTA bulletin at **8:39:56 p.m. Eastern on December 28, 2026**.

At Forest Hills the timetable names a general stop, `70001`, for two Orange Line trips. The live feed gives a different platform for each one. Both platforms carry the validator's `stop_without_stop_time` warning because the static timetable never names them directly.

| Trip ID | Route | Scheduled stop | Live stop at sequence 1 |
| --- | --- | --- | --- |
| 79951504 | Orange | 70001 | Forest Hills-01 |
| 79951505 | Orange | 70001 | Forest Hills-02 |
| 80072546 | Green-D | 70504 | Union Square-02 |
| 80151661 | Red | 70061 | Alewife-02 |

**What this means for a feed editor.** Check whether the live feed uses a platform before deleting it in response to a static warning. A stop ID can appear in trip predictions even when the schedule only names another stop at the same station. Static data alone cannot tell you which platforms play that role.

The [official validator](https://github.com/MobilityData/gtfs-validator/releases/tag/v9.0.1) warned on 142 stop IDs. Of 22,723 stop updates, six named a warned ID. One was for an added trip and one was for a canceled trip with a skipped stop. The four above matched ordinary scheduled trips. All four used the direct `stop_id` field. The bulletin contained **zero** uses of `stop_time_properties.assigned_stop_id`. A prediction cannot establish actual boarding, arrival, a confirmed operational assignment or compliance with every GTFS rule.

## Try it

From this folder, use Python 3.11 or newer. No network, Java or additional packages are needed for the quick replay.

```sh
python3 -IB check.py
python3 -IB test_check.py
```

The first command scans the saved JSON bulletin and uses the [saved schedule rows](evidence/schedule-extract.json) and [complete warning group](evidence/warnings.json). It prints the six cases with reasons. Use `--json` for structured output. The [full replay](VERIFICATION.md) verifies the complete schedule, reruns the validator, and compares separate Protocol Buffer and JSON encodings.

For a new fixed schedule and its matching full report, supply your own files.

```sh
python3 -IB check.py --schedule feed.zip --warnings report.json --updates TripUpdates.json --json
```

This command expects MBTA-style snake_case JSON and a complete, error-free validator report containing the warning group. It rejects truncated warnings and unsupported frequencies or location groups. It is a diagnostic for a particular pattern. It never edits the feed.

## Would a sibling exemption be safe?

[MobilityData issue #2262](https://github.com/MobilityData/gtfs-validator/issues/2262) discusses two rules that could suppress these warnings. In a [separate comparison of four archived schedules](static/README.md), a narrower rule would still suppress warnings for ten rail platforms where all qualifying siblings served other modes. At Lynn a scheduled bus bay alone would exempt two rail tracks. That is a reason to keep the evidence visible when the mode is unclear. The four live matches above are distinct from those ten rail platforms.

[One-page summary](brief.pdf) · [Claim and limits](NOTE.md) · [Reproduce the result](VERIFICATION.md) · [Sources and terms](NOTICE.md) · [Release inventory](FREEZE.md)

Tanmay Patil directed this project. OpenAI Codex generated the code and documentation and ran the checks. Independent human review is welcome. No endorsement or adoption by the operator, regulator or validator project is claimed.
