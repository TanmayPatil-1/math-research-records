# math-research-records

A public archive of standalone formal proofs, computational records,
verifications, and negative results produced by Tanmay Patil's
mathematical research program (2026). Each record links to its proof or code, the results
and verification files, and any earlier record it requires.

This repository is an archive of records, **not** a journal: nothing
here has been peer-reviewed, and no record should be cited as a proof
of anything beyond what its own note and label state. See
[AI_USE_DISCLOSURE.md](AI_USE_DISCLOSURE.md) for how this work was
produced and [ATTRIBUTION.md](ATTRIBUTION.md) for who did what.

## Start here

- **Essential quartets and partial splits.** [Seven papers and proof packages](records/quartet-systems/NOTE.md) on minimal contradictions in trees, including the formal limit I(n)/n² → 1/2. The [verification guide](records/quartet-systems/VERIFICATION.md) identifies the written extensions awaiting review.
- **Five-state perfect phylogeny.** [Formal reduction and proof proposal](records/perfect-phylogeny-five/NOTE.md) for the local threshold of seven, awaiting independent review. [Sharp partial-split bounds](records/perfect-phylogeny-five/Sharp-local-tests.pdf) and [four rigid eight-taxon examples](records/perfect-phylogeny-five/Four-rigid-cores.pdf).
- **Where are the stairs?** A [161-metre station instruction](records/otp-stair-directions/README.md) hid three stairways. [Compare the directions](https://github.com/TanmayPatil-1/math-research-records/raw/refs/heads/main/downloads/StairDirections.zip) before and after a proposed fix, or inspect the [exact request](records/otp-stair-directions/comparison/example/request.json).
- **Explore the transit toolkit.** [Download TransitDesk](https://github.com/TanmayPatil-1/math-research-records/raw/refs/heads/main/downloads/TransitDesk.zip), extract the folder and open `Start.html`. Check your own GTFS feed, replay a lift closure or see why a four-metre move hides a train. [Findings and developer checks](records/otp-transit-checks/README.md).
- **Check your own transit data.** [Station pathways](records/station-pathway-review/README.md) flags stair counts and elevator levels, then lets you trace a detour using mapped links. [Save the standalone browser tool](https://github.com/TanmayPatil-1/math-research-records/raw/refs/heads/main/records/station-pathway-review/Review.html) or [download the full kit](https://github.com/TanmayPatil-1/math-research-records/raw/refs/heads/main/downloads/StationReview.zip). Try the built-in sample. Files stay on your device.
- **When does a blank step count change a train?** A [Neuenhagen wheelchair routing test](records/otp-stair-mode/README.md) compares a short stair with three walkways. [Download the viewer, patch and checks](https://github.com/TanmayPatil-1/math-research-records/raw/refs/heads/main/downloads/StairMode.zip) to step through 1,200 possible start times. Powered by VBB: [www.vbb.de](https://www.vbb.de/). Map © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright).
- **What if the backup lift is closed?** In a [Berlin Hauptbahnhof replay](records/otp-berlin-lifts/README.md), an OTP patch recovered the RE3 → S9 connection during two simulated outages. [Download the interactive map and proof](https://github.com/TanmayPatil-1/math-research-records/raw/refs/heads/main/downloads/BerlinLifts.zip) to explore all 182 platform pairs. Powered by VBB: [www.vbb.de](https://www.vbb.de/). Map © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright).
- **Which way does the elevator go?** A [two-file OTP patch](records/otp-landing-levels/README.md) recovered 2,148 missing directions across MBTA, VBB and Edmonton station data. [Download the searchable comparison](https://github.com/TanmayPatil-1/math-research-records/raw/refs/heads/main/downloads/LandingLevels.zip) and inspect each movement. Data provided by MassDOT. Powered by VBB: [www.vbb.de](https://www.vbb.de/). Contains information licensed under the Open Government Licence – City of Edmonton.
- **Which floor does the elevator reach?** A [Boston routing test](records/otp-boston-directions/README.md) restores the missing destination in 26 paired wheelchair queries. [Download the offline viewer and patch](https://github.com/TanmayPatil-1/math-research-records/raw/refs/heads/main/downloads/BostonDirections.zip) to compare three languages and 301 start times. Data provided by MassDOT. Street data © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright).
- **Which train clears the cutoff?** [Compare scheduled departures at Haymarket](records/haymarket-departures/README.md). Adding one second to a modeled transfer moves the first qualifying train from 07:10 to 07:14. [Download the viewer, original alerts, SQL and proof](https://github.com/TanmayPatil-1/math-research-records/raw/refs/heads/main/downloads/Departures.zip). Data provided by MassDOT.
- **Elevator closures at Haymarket.** [Try a three-minute transfer](records/haymarket-transfer/README.md) that needs at least 230 seconds in elevators when one is closed in the model. [Download the offline viewer, 256 test cases and Lean proofs](https://github.com/TanmayPatil-1/math-research-records/raw/refs/heads/main/downloads/Haymarket.zip). Data provided by MassDOT.
- **GTFS check coverage.** [Explore eight examples](records/gtfs-check-coverage/README.md) of how transit data errors can hide other problems. A proposed fix revealed nine additional notices on 31 synthetic schedules. The [archive replay](records/gtfs-check-coverage/NOTE.md) covered 87 schedules. [Download both GTFS experiments](https://github.com/TanmayPatil-1/math-research-records/raw/refs/heads/main/downloads/Macedon-GTFS.zip), including the build check below.
- **A green build missed 62 tests.** A [one-line Gradle fix](records/gtfs-test-aggregation/README.md) made an intentionally failing test visible. The [standalone check](records/gtfs-test-aggregation/check-aggregation.gradle) can flag the same problem in other builds.
- **Railcheck.** [Check real-time stop IDs offline](records/digitraffic-platforms/README.md) or inspect [11 train visits](records/digitraffic-platforms/NOTE.md) with platform IDs missing from the timetable. A separate [tested Java patch](records/digitraffic-platforms/patch/README.md) preserves assignments when a train leaves early or a delay stays the same.
- **Eurostar platform assignments.** [Seven visits changed platform IDs](records/eurostar-platforms/README.md) at Paris-Nord. Five carried no time prediction throughout the sample. [Replay all 94 bulletins offline](records/eurostar-platforms/VERIFICATION.md).
- **Transit data.** [Four platforms in live predictions](records/transit-platform-warnings/README.md) had no scheduled stop times. The [one-page example](records/transit-platform-warnings/brief.pdf) shows why a feed editor should check real-time references before removing a stop ID.
- **Short labels.** [Try the browser checker](https://macedon-labels.shimmeringdahlia6.chatgpt.site/) or [verify the repair of a 28-label list](records/short-label-audit/README.md). The [overlap study](records/short-label-audit/replacement/replace/README.md) rules out keeping seven labels from either of two known examples in any 21-label solution.
- **Erdős #963.** [Exact threshold of 41 for eight elements with distinct four-term sums](records/erdos-963-finite/Forty.md). [All 50 extremizers](records/erdos-963-finite/Fifty.md), [finite bounds through 511](records/erdos-963-finite/README.md) and a Lean proof of the unique 86-point example inside 1 through 91.
- **Erdős #963.** [The unique 45-point obstruction in 1 through 47](records/erdos-963-seven/README.md). Lean verifies the seventh positive threshold is at least 46 and constructs real examples of every size through 91.
- **Erdős #774.** [Complete Lean proof](records/erdos-774-complete/README.md), [guide](records/erdos-774-complete/GUIDE.md) and [kernel replay](records/erdos-774-complete/verified.json). [Earlier proofs and attribution](records/erdos-774-prior-work.md) cover Mark Lewko’s general theorem and JenW1N’s integer solution.
- **Erdős #774 in abelian groups.** [Explicit color bound and indexed weights](records/erdos-774-uniform/README.md). Open Math Agents [merged the reduction](https://github.com/lefttosolve2/open-math-agents/pull/328519). [The two finite steps](https://github.com/lefttosolve2/open-math-agents/pull/335890) have their own submission.
- **Erdős #579.** [Octahedron-free graphs at the 1/16 threshold](records/erdos-579-mask-optimum/README.md). The [base construction](records/erdos-579-octahedron/README.md) and its Lean extension give at least $(1/16+c/208)n^2$ edges with independence number below $cn$ for $0<c\le 1$. The limiting coefficient is sharp for the stated masking method. [Jordan with OpenAI Codex](https://conjectures.io/results/e4934265-aa96-4bf5-a3c0-d01153dfcfaa) gave the original disproof at $3/2048$. The general upper bound is $1/8$.
- **Erdős #642.** [Few chords at fixed degeneracy](records/erdos-642-fractional-chords/FIXED.md). One graph can have fractional chromatic number above 100 and degeneracy at most 459 while every cycle has fewer than one chord per hundred edges. The [general construction](records/erdos-642-fractional-chords/NOTE.md) extends the setting of the [earlier disproof by Phal and Gemini](https://github.com/lefttosolve2/open-math-agents/pull/200886).
- **Erdős #640.** [Four-colorable unions of paths](records/erdos-640-fractional-paths/FOUR.md) with arbitrarily large fractional chromatic number and odd girth. Lean verifies the result for any prescribed number of overlapping paths. [Phal with Gemini](https://github.com/lefttosolve2/open-math-agents/pull/192872) solved the original ordinary-coloring problem. Open Math Agents [merged our shorter six-color disproof](https://github.com/lefttosolve2/open-math-agents/pull/327485).
- **Erdős #614.** [The first three savings](records/erdos-614-local-stars/THREE.md) and [a sharp bound on the 2-core](records/erdos-614-local-stars/NOTE.md). Lean verifies the minimum for $k+2\le n\le 2k$ and, for $k\ge57$, through $n=3k-1$. The general problem remains open.
- **Erdős #781:** [Palomar registry entry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-12-000067&version=1) for the earlier Lean-checked cubic bound; [stronger 512-row bound and replay files](records/erdos-781-restart-certificates/NOTE.md) in this archive. The finite inequalities are checked in Lean; neither result solves the full problem.
- **December 12 research release:** [Three checked research packages](records/december-12-2026-release.md) covering #781, #1052, and #470, plus [two scoped Lean helper files](records/lean-helpers-december-12/NOTE.md).
- **OEIS A304081:** [Search coverage ledger](records/sun-a304081-exclusion/README.md), with exact scope, verification files, and the Zenodo archive link.
- **Upstream contributions.** Open Math Agents merged the reductions for [#132](https://github.com/lefttosolve2/open-math-agents/pull/9268) and [#19](https://github.com/lefttosolve2/open-math-agents/pull/74740), and a [reduction](https://github.com/lefttosolve2/open-math-agents/pull/292634) and [lemma](https://github.com/lefttosolve2/open-math-agents/pull/303800) for #949.

## What lives elsewhere

This repo deliberately does **not** house the program's platform-tree
Lean work. That work goes through the fork
[`TanmayPatil-1/open-math-agents`](https://github.com/TanmayPatil-1/open-math-agents)
as pull requests into the Left to Solve platform repository — e.g. the
Erdős #132 counting/multiplicity reduction, merged upstream as
[PR #9268](https://github.com/lefttosolve2/open-math-agents/pull/9268)
and since built on and cited by other contributors. Substantial
standalone notes go to Zenodo instead — e.g. *Root spacing in 6 × 6
magic squares of cubes*, DOI
[10.5281/zenodo.24633192](https://doi.org/10.5281/zenodo.24633192).
This archive also includes standalone Lean packages. A local or registry check is not an upstream merge.

## Verification-status legend

Every record carries one or more of the status labels below, printed
at the top of its `NOTE.md`, indexed in [STATUS.md](STATUS.md), and
backed by a `VERIFICATION.md` (or equivalent results file) in the
record's folder. Where a record has several components with
different epistemic strength, the labels are assigned per component
and the note says exactly which part carries which label. A record
whose honest label would be "unverified claim" does not enter this
repository at all.

| Label | Meaning |
|---|---|
| `PROOF` | A self-contained mathematical argument, checkable by hand, for the stated component. No computation is involved in that component, and none is claimed. |
| `LEAN-VERIFIED` | A Lean kernel / platform checker accepted the formalized statement. |
| `EXACT COMPUTATION` | An exhaustive, exact enumeration or computation over an explicitly stated finite domain, by a single implementation, with the method fully described. All claims are bounded by the stated domain. |
| `INDEPENDENTLY REPRODUCED` | The result was reproduced by an independently developed implementation (or by independent implementations within the record that agree), where "independent" means developed from the primary statement, not derived from the original code. |
| `INDEPENDENT CROSS-VALIDATION` | A second, independent implementation re-checked specified portions of a result produced by a primary implementation. The cross-validated portions are stated exactly; the remainder rests on the primary implementation alone. |
| `HEURISTIC-NEGATIVE SCREEN` | A computational screen that looked for an obstruction, counterexample, or pattern under stated conditions and found none. This is a negative computational result only: it does not prove that no obstruction/counterexample exists outside the screened conditions. |

**Freeze manifests.** Formal freeze manifests (FREEZE.md) were introduced with records 6-9. Earlier records retain their original verification documentation. The repository integrity manifest (MANIFEST.sha256) covers the files it lists; later packages may carry their own SHA256SUMS.

## Licensing

- Notes and data: CC BY 4.0 — see [LICENSE-NOTES](LICENSE-NOTES).
- The [Erdős #642 code](records/erdos-642-fractional-chords/NOTICE) uses [Apache 2.0](records/erdos-642-fractional-chords/LICENSE). Other original code uses the [MIT license](LICENSE-CODE) unless specified in the record.
- **Third-party material:** the licenses above cover only this
  repository's original material (our notes, code, and data). They
  do not relicense anyone else's material. Conjecture statements,
  sequence data, and other third-party content quoted or referenced
  here (e.g. Z.-W. Sun's conjectures, OEIS entries) remain under
  their original terms and ownership; see [REFERENCES.md](REFERENCES.md)
  and [ATTRIBUTION.md](ATTRIBUTION.md) for sources and credit.

## Layout

- `records/` — one folder per record (see [STATUS.md](STATUS.md) for
  the index).
- `zenodo/` — frozen deposit packages mirroring Zenodo records.
- [REFERENCES.md](REFERENCES.md) — primary sources for each record.
- [CITATION.cff](CITATION.cff) — citation metadata for this archive.
- [MANIFEST.sha256](MANIFEST.sha256) — SHA-256 integrity manifest
  over the record files in this release.
