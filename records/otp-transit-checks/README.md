# Testing wheelchair directions in OpenTripPlanner

**Why can a wheelchair search miss a train four metres from the gate?** At Neuenhagen, a search from the gate returns an S5. Two squares west it reports `NO_STOPS_IN_RANGE`. Giving it a longer timetable window makes no difference. Raising the time limit for reaching the stop finds a train, but the approach still uses stairs.

[Download the offline toolkit](https://github.com/TanmayPatil-1/math-research-records/raw/refs/heads/main/downloads/TransitDesk.zip) and extract it. Open **Start.html** in a browser. No installation or account is required. Choose **Review my feed** to inspect a local GTFS schedule or explore the examples. The interactive files work without a network connection.

| What you want to see | File inside TransitDesk |
| --- | --- |
| Check a schedule for stair counts, level names and possible detours | `StationReview/Review.html` |
| Move the start, change the search limit and compare seven runs | `TransitChecks/Access.html` |
| Find the last second when a stair penalty changes the S5 train | `StairMode/field/view.html` |
| Close two Berlin lifts and inspect the alternative transfer | `BerlinLifts/Viewer.html` |
| See which lift rides gain a direction and endpoint names | `LandingLevels/Viewer.html` |
| Compare Boston elevator instructions in three languages | `BostonDirections/Viewer.html` |

## What the tests found

* **A longer search can return stairs.** In the [81-point comparison](diagnostic/README.md), 47 starts found a journey under the development defaults. A 90-minute timetable search still found 47. Raising only the access limit to 90 minutes found 59. A six-hour stress test found 81. All 34 recovered approaches showed street stairs. At the gate itself both stair flags were absent even though the matched station path used staircase 139053.
* **A router can penalize stairs and still choose them.** In [20 Edmonton station directions](evidence/edmonton.csv), recognizing the staircase by its GTFS type increased the cost. The chosen path and time stayed fixed. Removing stairs and escalators left no directed chain between those endpoints in the station data. At a different station, Neuenhagen, three walkways provided an alternative and the traveler caught an S5 twenty minutes later in the model.
* **Restoring a transfer has trade-offs.** A proposed change recovered 6,176 missing transfers across 93,184 Berlin test cases. Of 735 paired passenger searches, 29 gained a journey and 59 gained an earlier first arrival. In 31 comparisons the list lost at least one previous option. The best arrival never got worse in this sample. Preparing the alternatives took 369 additional street searches beyond the primary searches, up from 189.
* **A configuration example changes route weights.** The [wheelchair guide test](GUIDE.md) shows why copying the original sample cut a five-second stair’s routing weight from 25,000 to 6,250. The [revised example](evidence/config/revised.json) separates accessibility status preferences from stair costs.

## For developers

[Download the smaller verification kit](https://github.com/TanmayPatil-1/math-research-records/raw/refs/heads/main/downloads/TransitChecks.zip) for the grid, patches, configuration study and build summaries alone. In the extracted `TransitChecks` directory, Python 3.12 with the standard library can check those files offline.

```sh
python3 -IB verify.py
```

For the full replay, extract **TransitDesk** and run this from the directory containing `Start.html`.

```sh
python3 -IB TransitChecks/verify.py --kits . --all
```

The [reproduction guide](NOTE.md) covers the [three routing changes](patches/integrated.patch), [manual correction](patches/accessibility-guide.patch), [generated help and tests](patches/slope-help.patch) and how to rebuild all eight routing combinations. The complete application test run recorded **10,356 passes, 20 skips and zero failures or errors**. These counts describe the specified Maven run. The offline commands check its evidence without rerunning Maven.

## Scope and credit

These are experiments on fixed inputs. The schedules and street networks are cropped, the closure messages are synthetic, and the grid starts are artificial. No public routing service was changed. A path in the data cannot establish that a route is step-free, open or usable in person. Do not use the examples for travel planning.

Tanmay Patil directed the work. OpenAI Codex wrote the software, ran the tests and prepared the analysis and text. Independent human review is pending. See [sources, modifications and licensing](NOTICE.md).

**Powered by VBB: [www.vbb.de](https://www.vbb.de/)** · © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright) · Data provided by the Massachusetts Department of Transportation (MassDOT). Contains information licensed under the Open Government Licence – City of Edmonton.
