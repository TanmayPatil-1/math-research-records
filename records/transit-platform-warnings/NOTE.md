**Status: EXACT COMPUTATION and INDEPENDENT CROSS-VALIDATION**

# A timetable warning can coexist with a live prediction

In one Massachusetts Department of Transportation (MassDOT) bulletin, four different platform IDs flagged for having no scheduled stop times appeared in predictions for four scheduled trips. This establishes that the warning alone cannot tell an editor whether a real-time feed uses an ID. Both the timetable warning and the live reference can be accurate.

## Domain

- One [schedule](https://cdn.mbtace.com/archive/20261221.zip), archived with start date December 21, 2026. Its SHA-256 is `a21264e080294e9515cc8ef5a1953a3534eec7c5cae65d8843ea6f27c379efde`.
- All 142 distinct `stop_without_stop_time` IDs from GTFS Schedule Validator 9.0.1 on that schedule. The full check reconstructs the set from 3,251,303 stop-time rows.
- All 22,723 stop updates in 1,690 entities in the saved TripUpdates bulletin. Its header time is 2026-12-29 01:39:56 UTC, or December 28 at 8:39:56 p.m. in Boston. We selected the first pair of JSON and Protocol Buffer downloads with a shared header time during an exploratory check. The two formats describe one observation.

## Result

Six stop updates contain a flagged ID. One belongs to an added trip at Oak Grove. A second belongs to a canceled trip at North Station with a skipped stop. The [other four](README.md) have a time prediction, scheduled trip and stop status, an active service date, matching trip metadata and the same stop sequence as the timetable entry. All four predictions name a coded platform that shares a parent station and known mode with a different, uncoded stop in the timetable.

The two Orange Line trips scheduled five minutes apart at Forest Hills illustrate the risk. Both use `70001` in the timetable. Their predictions use `Forest Hills-01` and `Forest Hills-02`. Removing these from the stops table without changing the live feed would break those references.

## What was cross-checked

[The primary scan](check.py) processes the JSON feed. [The separate SQL calculation](crosscheck.py) reads the binary bulletin and the full schedule, reconstructs the warning set and repeats the join. It checks the format agreement on [specified fields](VERIFICATION.md), the six hits, the trip-status split and the four exact transitions. The implementations share the research question, data provider, selection criteria and authoring system. This is an implementation cross-check. It supplies no independent human review.

All four records reference a platform directly in `stop_id`. No update in this bulletin uses `stop_time_properties.assigned_stop_id`. This audit cannot establish conformance of that encoding, where people boarded, why the IDs were chosen, how often this happens or whether every warning should be retained. Absence in one bulletin says little about other times.

A [separate static study](static/README.md) examines two possible warning exemptions on four earlier archives. It covers a different question. None of these four predicted platform IDs is among the ten rail IDs with only other-mode qualifying siblings in that study.

[Reproduction](VERIFICATION.md) · [Evidence](evidence/expected.json) · [Provenance and terms](NOTICE.md)
