# Review station pathways in a browser

Open [Review.html](Review.html) locally in a recent Chrome or Chromium browser. The viewer and fictional example are in that one file. JavaScript and local web workers must be available. No server, account or Python installation is needed to use the viewer.

## Try the sample

1. Select **Try the sample**. The fictional Paper Harbor schedule produces eight findings across seven pathways. One elevator has two findings.
2. Search for `#5` to isolate the fifth logical record in `pathways.txt`. Select **Level gap**. The gallery lift joins indices `-0.5` and `-4` without a supplied time. Their difference is 3.5. The indices alone cannot tell you how long the ride takes. **Also flagged** opens the landing finding on that same row.
3. Select **All** and search for `#2`. Open `arcade-stairs`, then **Mapped detour**. The stair count is blank. An omitted count can be valid. MobilityData’s GTFS Schedule Validator 9.0.1 flags an explicit zero as an error.
4. Choose **Check for a detour**. The direct mapped alternative from `001` to `002` is `arcade-lift`. Try **Reverse this stair**, then switch it back. For a different destination select `004` or type it with both leading zeros. Check again to see `arcade-lift → gallery-lift → quay-walk`.
5. **Save full JSON** downloads [the complete sample report](fixtures/demo.expected.json), even with a search or filter active. **Reset** clears the current review. Any downloads remain on your device.

## Check your own schedule

Choose or drop one GTFS Schedule ZIP. You can also select the unzipped tables together. The app reads only `stops.txt`, `pathways.txt` and `levels.txt`. Its partial-input rules and [limits](CLI.md) are for review. Successful loading cannot establish GTFS compliance. A missing pathways table prevents pathway assessment. A missing levels table prevents both elevator checks.

Search by name or ID, or enter `#` followed by a record number. The header is record 1. Empty physical lines are skipped and quoted multiline values stay in one record. Use the arrow keys in the list, Enter for details and Escape to return. On a phone, tap a row and use **Findings** to go back. Very long display names may be shortened. Plain decimal lengths hide trailing fractional zeros. Hover over a length to see the supplied value. IDs and exported level indices retain their text.

## What a detour means

The optional check starts at the selected stair’s recorded origin. It defaults to the opposite endpoint. Reversing a bidirectional stair swaps the endpoints and restores the default destination. Enter an exact, single-line stop ID from the feed to check a different destination. The app suggests up to 80 stops using explicit parent relationships, with platforms first. Suggestions create no additional links.

The local worker follows directed pathway rows. It skips stairs and escalators (modes 2 and 4), keeps elevators and gates, and adds a reverse link only for `is_bidirectional=1`. A missing or unsupported direction on any pathway makes this check unavailable. The main report still works.

Breadth-first search returns one chain with the fewest links. File order breaks ties at each step. Choosing the start as the destination gives zero links. A search can find no chain between stair endpoints even if another route branches earlier or rejoins later. Check the actual destination and station evidence. A chain cannot establish accessibility, equipment status, journey feasibility or travel time.

## Privacy and comparison

The app processes data in this tab. It sends no external requests and writes no report automatically. The [JSON format](CLI.md) excludes display names, filenames, searches and detours. It includes identifiers. Review them before sharing.

For an optional independent check, use Python 3.12 with an existing Playwright installation and local Chromium. Run from this kit. The script uses an offline browser context, loads the HTML directly, checks the accepted and rejected examples, compares actual downloads, and exercises the sample, mobile layout, filters and directed detours. No feed path is needed for these tests.

```sh
python3 -IB checks/browser.py
```

For the companion studies, set `CHROMIUM` to a local executable and `LANDING` and `STAIRS` to the extracted LandingLevels and StairMode directories. The test compares each reported stair and permitted reverse direction in the live JavaScript worker with [the independent Python search](detour.py). The optional export directory must be new.

```sh
python3 -IB checks/browser.py --chromium "$CHROMIUM" \
  --landing "$LANDING" --stairs "$STAIRS" --exports browser-results
python3 -IB checks/field.py --landing "$LANDING" --stairs "$STAIRS" \
  --exports browser-results
```

Add `--vbb "$VBB"` to include a local full VBB ZIP. When both versions are supplied, their reports must agree. Omit `--exports` to discard temporary downloads. No companion data is fetched. The viewer and tests were prepared under Tanmay Patil’s direction by OpenAI Codex. Independent human review is pending.
