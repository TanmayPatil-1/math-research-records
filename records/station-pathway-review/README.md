# Station pathways · offline GTFS review

**Find a staircase with no step count, check for a mapped detour and trace an elevator warning back to the exact source row.** This is a local review tool for transit data producers, routing developers and accessibility reviewers.

[Download the kit](https://github.com/TanmayPatil-1/math-research-records/raw/refs/heads/main/downloads/StationReview.zip) and extract it. Open [Review.html](Review.html) in a recent desktop browser. You can also [save just the HTML file](https://github.com/TanmayPatil-1/math-research-records/raw/refs/heads/main/records/station-pathway-review/Review.html). It works offline with no account, server, install or data upload.

## Try a review in a minute

1. Choose **Try the sample**. The fictional [Paper Harbor schedule](fixtures/README.md) produces **eight findings across seven pathways**. Select `arcade-stairs` and choose **Check for a detour**. The parallel `arcade-lift` appears as a one-link alternative.
2. Look up `gallery-lift`. Two rules flag it. An elevator landing could lose a label in the tested router, and using the index gap to estimate travel time could change the result. Check the original data before assigning a time.
3. Choose **Reset** and open a GTFS Schedule ZIP or select its station tables together. Review the unavailable checks as well as the findings. **Save full JSON** exports the whole report even when a filter is active. Keep it local until you know the sharing terms for the underlying IDs.

The [browser guide](BROWSER.md) covers the controls and supported formats. The [Python CLI](CLI.md) produces the same report from a ZIP with only Python 3.12 and its standard library.

```sh
python3 -IB station_review.py fixtures/demo.zip
python3 -IB detour.py fixtures/demo.zip --record 2
python3 -IB verify.py
```

## What to do with a finding

| Rule | First question | Useful next check |
| --- | --- | --- |
| `STAIR_COUNT` | Does this staircase have a missing or zero count? | Check whether a routing engine applies the intended wheelchair penalty. Look for an alternative from the entrance to the actual platform. Use a measured count if available. |
| `LANDING` | Is a level attached to an entrance, generic node or boarding area? | Compare the source level with the boarding and alighting labels in the itinerary. Equal indices cannot establish up or down. |
| `GAP` | Does a flagged elevator span more than one index unit without a positive time? | Check how the router estimates duration. Level indices alone cannot establish the travel time. |

A missing count can be valid. A report with zero findings gives no accessibility guarantee. This tool checks selected fields and directed links. It does not inspect physical conditions, run a journey planner, check current closures or replace a GTFS validator.

## Try an actual passenger example

Download and extract [StairMode.zip](https://github.com/TanmayPatil-1/math-research-records/raw/refs/heads/main/downloads/StairMode.zip). Open its **field/inputs/s5.zip** inside the review tool. Select pathway `139053` at record 19. Set the destination to platform `de:12064:900320007:1:50` and check for a detour. The result is **265342 → 265347 → 138994**. Those three walkways are also the links chosen by the [patched S5 router](https://github.com/TanmayPatil-1/math-research-records/tree/main/records/otp-stair-mode) in the controlled 10:01:20 request.

The [evidence and reproduction guide](NOTE.md) compares the tool with three agency datasets, 2,162 directed elevator movements and a separate timetable experiment. It explains why the 20-minute train change cannot be inferred from this tool alone.

Tanmay Patil directed the work. OpenAI Codex prepared the software, examples, tests and analysis. [MIT license for original code](LICENSE-CODE) · [CC BY 4.0 for original notes](LICENSE-NOTES). Independent review is welcome. No agency endorsement is implied.

**Powered by VBB: [www.vbb.de](https://www.vbb.de/)** · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [data credits](NOTE.md#sources-and-credits).
