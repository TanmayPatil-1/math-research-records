# Reproduce the station routing checks

**EXACT COMPUTATION (finite cases)** · Fixed sources, schedules, requests and graph settings. The results concern software behavior on these fixtures. Field accessibility and general performance across networks remain unverified.

[Overview](README.md) · [Wheelchair configuration](GUIDE.md) · [S5 access limits](diagnostic/README.md) · [Sources and credits](NOTICE.md)

## Start with the saved evidence

Use Python 3.12 with its standard library, including LZMA. From `TransitChecks`, run the first command on either download. Use the second inside the fully extracted `TransitDesk`.

```sh
python3 -IB verify.py
python3 -IB verify.py --kits .. --all
```

The small kit checks the listed file digests, source diffs, tests by suite, sample configurations, seven recorded settings profiles, 21 link costs and the interactive [access grid](Access.html). The grid comes from [81 rows](diagnostic/evidence/points.csv) and the [development responses](diagnostic/evidence/replies.json.gz). The release column supplies just walk seconds, trip ID and the street stair flag. The [diagnostic replay](diagnostic/replay.py) uses StairMode to check those fields against the saved release replies.

With `--kits`, the verifier checks the [five pinned editions](evidence/kits.json), their manifests, the original routing patches, the reconstructed station comparisons, the combined results and the S5 diagnostic. For a combined download it checks the outer manifest and the local destinations on `Start.html`. The optional `--all` runs each earlier kit’s standard offline verifier as well. No Java process, Lean compiler, browser or download is required for these commands. An integrity check guards against accidental changes. It does not establish that the archived observations or the model are correct.

For an optional browser test, use locally installed Playwright for Python and Chromium. This tests all 567 selections, walk columns, keyboard moves, direct jumps, offline operation and 36 layout combinations. Omit `--chromium` to use an existing Playwright Chromium installation.

```sh
python3 -IB checks/browser.py --chromium /usr/bin/chromium
```

## What each change does

| Key | File | Experimental scope |
| --- | --- | --- |
| L | [Landing labels](patches/landing.patch) | Use GTFS level information for elevator endpoints and up or down direction. The separate ride-time experiment is excluded. |
| C | [Lift closures](patches/closures.patch) | Expand the search for alternative transfer paths when lifts can close. The number of lift choices explored is bounded. |
| S | [Stair mode](patches/mode.patch) | Apply the existing wheelchair stair cost when the pathway type is stairs, including when the optional count is blank. A finite cost still permits stairs. |

The [integrated diff](patches/integrated.patch) is the union of these three changes. Apply it once or use the individual diffs. The [source checker](checks/sources.py) verifies the Git blob IDs, hunk positions and SHA-256 hashes, applies the hunks to the bundled originals in memory, and compares all eight combinations to their [source receipts](evidence/arms.json). It also checks the [accessibility manual](patches/accessibility-guide.patch). The [help checker](checks/help_patch.py) covers the [separate slope text, generated page and tests](patches/slope-help.patch). The complete set touches 17 paths.

**Graph compatibility.** S adds a stored flag and advances the serialization ID from 302 to 303 on the pinned revision. Rebuild the graph for each variant. A later branch may already use that ID.

## Which outputs move?

The [station runner](checks/landings.py) uses two profiles. The direct one walks at 1.33 m/s and the application-mapped one at 1.0 m/s. Each profile has 1,012 requests per build, including 874 from agency station data and 138 controls. Test results count requests, including unsuccessful ones. For every build and profile, 682 of 874 agency requests found a path. All eight builds agreed on agency paths and elapsed times within each profile.

* **L** determines the elevator output. Of 2,162 directed movements in the three agency samples, 2,148 gained direction and 4,262 endpoint labels were recovered. The other 14 movements connect equal indices. The VBB station projection here contains elevator links only.
* **S** increased weights for the same 20 Edmonton requests in each profile. In the mapped run, `E198 → 19851` still took 188 seconds via `Bay-05 → Bay-11 → Bay-09`. Its weight rose from 2,360 to 205,310. The [directed graph check](checks/arms.py) removed stair and escalator links and respected the bidirectional flags. None of the [20 pairs](evidence/edmonton.csv) remained connected. The six uncounted stair records all appeared. This calculation is confined to the supplied pathway table.
* Four synthetic direct requests changed path with S. For `shortStairs`, `G0 → G8` switched from a 3.759-second stair to a 110-second lift. The mapped profile already chose the lift. This illustrates why the test must hold the request profile fixed.
* **C** left the station-only files identical. The separate Berlin fixture exercises inter-platform transfers under simulated lift closures.

The [64 station outputs](evidence/arms.json) comprise four CSVs per profile and build. To avoid shipping duplicates, the [reconstructor](checks/arms.py) starts with LandingLevels’ original or L-only file and applies the [changed row intervals](evidence/changes.json). Its check covers the resulting row counts, full file hashes and route and cost comparisons. Supply `--arms` to compare independent fresh files as well.

The [combined comparison](checks/combined.py) checks [20 recorded digests](evidence/combined.json) against BerlinLifts and StairMode. It covers both sets of 93,184 street cases, the two-trip outage timelines, the projected service day, four normalized service tables from 1,470 responses, and 2,283 S5 responses. Fresh comparisons use decompressed bytes for compressed data and canonical JSON where the original kit specifies it. Matching a retained projection only establishes agreement on the fields that projection keeps.

On the Berlin timetable, 29 of 735 paired searches gained a journey, 59 had an earlier first arrival and 647 had no change in best outcome. **31 lost a previous alternative**. The experiment used cropped data and varied how unknown accessibility is treated. Strict settings can return no journey even with every lift open. Preparing alternatives required 369 additional street searches beyond primary searches, up from 189. The bounded algorithm can miss a route beyond its search limit. The separate Lean result in BerlinLifts assumes a complete street search and a bound on lifts per stored path. It establishes no general optimality or performance claim for OpenTripPlanner.

## Build the eight variants

Fresh execution is optional. The following shell examples assume Linux, Git, a local copy of the [OTP source revision](https://github.com/opentripplanner/OpenTripPlanner/commit/127720170ecc3486057053b4146a1c3be82bbdc0), Maven 3.9.11 and JDK 25. We used Corretto 25 and Python 3.12. Maven may require dependency downloads unless the local repository is populated. Use a private working directory with space for multiple builds. The fresh passenger checks start local servers on loopback. They run serially.

Set `OTP` to a Git checkout containing the revision, and `JAVA_HOME` to the JDK. Start inside `TransitDesk/TransitChecks`. These examples use fresh detached worktrees and leave the calling checkout untouched. Our local build used the same source tree imported from the upstream archive under a synthetic local Git commit. A version banner may differ. The tree and selected file contents are the relevant inputs.

```sh
set -eu
K=$PWD
WORK=$(mktemp -d)
KITS=$(cd .. && pwd)
LANDING="$KITS/LandingLevels"
BERLIN="$KITS/BerlinLifts"
STAIRS="$KITS/StairMode"
REV=127720170ecc3486057053b4146a1c3be82bbdc0
test "$(git -C "$OTP" rev-parse "$REV^{tree}")" = 91be9bb3d38139f6497eddfff994cd0d1ef34fb6
export PATH="$JAVA_HOME/bin:$PATH" TZ=UTC LANG=C.UTF-8
export JAVA_TOOL_OPTIONS="-XX:ActiveProcessorCount=2"
export MAVEN_OPTS="-Xmx2100m -Dfile.encoding=UTF-8 -Duser.timezone=UTC"

application_tests() {
  mvn -B -ntp -Dplugin.frontend.skip=true -Dps -Dcs -pl application -am test "$@"
}
mkdir "$WORK/arms"
for a in base L C S LC LS CS LCS
do
  tree="$WORK/src-$a"
  git -C "$OTP" worktree add --detach "$tree" "$REV"
  case "$a" in *L*) git -C "$tree" apply "$K/patches/landing.patch" ;; esac
  case "$a" in *C*) git -C "$tree" apply "$K/patches/closures.patch" ;; esac
  case "$a" in *S*) git -C "$tree" apply "$K/patches/mode.patch" ;; esac
  python3 -IB checks/sources.py --checkout "$tree" --arm "$a"
  (cd "$tree" && application_tests \
    -Dtest=DefaultTransferSearchTest,AddTransitEntitiesToGraphTest,StairPathwayTest,PathwayEdgeTest,DefaultRegularTransferGeneratorAlternativesTest \
    -Dsurefire.failIfNoSpecifiedTests=false)
  python3 -IB checks/classpath.py "$tree" "$WORK/cp-$a"
  python3 -IB checks/landings.py --jdk "$JAVA_HOME" \
    --classpath-file "$WORK/cp-$a" --landing "$LANDING" --out "$WORK/arms/$a"
done
python3 -IB checks/arms.py --landing "$LANDING" --fresh "$WORK/arms"
```

The [classpath helper](checks/classpath.py) extracts absolute production entries from the local `DefaultTransferSearchTest` report and drops test class directories. Keep the source trees and built classes in place while using them. For the [access-limit experiment](diagnostic/METHOD.md#fresh-run), use the unmodified build.

```sh
python3 -IB diagnostic/replay.py --stairs "$STAIRS" \
  --jdk "$JAVA_HOME" --classpath-file "$WORK/cp-base"
python3 -IB checks/defaults.py --jdk "$JAVA_HOME" --classpath-file "$WORK/cp-base"
```

## Regenerate the slope help

The configuration reference is generated from Java descriptions. The [first test run](evidence/stale-help.csv) with the new description but the old generated page gave 78 passes and one error in `RouteRequestDocTest`. That test rewrote `doc/user/RouteRequest.md`. Including the generated output made the same 79 tests pass. The two new tests cover slope factors 0 and −1. See [the calculation and exact settings](GUIDE.md).

Use the same shell and helper from above. For a direct replay with the corrected files, use both documentation patches. To observe the expected stale-page error in a separate scratch worktree, apply the slope patch there with `git apply --exclude=doc/user/RouteRequest.md` and run the focused test command. Compare the resulting generated page with the fully patched copy.

```sh
docs="$WORK/docs"
git -C "$OTP" worktree add --detach "$docs" "$REV"
git -C "$docs" apply "$K/patches/accessibility-guide.patch"
git -C "$docs" apply "$K/patches/slope-help.patch"
python3 -IB checks/help_patch.py --checkout "$docs"
(cd "$docs" && application_tests \
  -Dtest=WheelchairConfigTest,RouteRequestDocTest,RouterConfigurationDocTest,WheelchairPreferencesTest,StreetEdgeWheelchairCostTest,DefaultTransferSearchTest \
  -Dsurefire.failIfNoSpecifiedTests=false)
python3 -IB checks/junit.py "$docs" --compare evidence/guide-tests.csv
python3 -IB checks/classpath.py "$docs" "$WORK/cp-help"
python3 -IB checks/defaults.py --jdk "$JAVA_HOME" --classpath-file "$WORK/cp-help"
```

## Full application runs

These builds used the application and its Maven dependencies, 17 projects in all. They skipped the front end and the style gates in the test command. Maven’s usual exclusions still apply. We checked both routing alone and routing plus the documentation changes. Each run began with a separate clean tree to avoid stale Surefire XML. The [suite checker](checks/junit.py) compares class names and counts and does not retain individual assertion traces.

| Source set | Passed | Skipped | Errors | Failures |
| --- | ---: | ---: | ---: | ---: |
| [Corrected guide and help, focused suite](evidence/guide-tests.csv) | 79 | 0 | 0 | 0 |
| [Three routing changes](evidence/reactor.csv) | 10,354 | 20 | 0 | 0 |
| [Routing plus both guide changes](evidence/complete-stack.csv) | 10,356 | 20 | 0 | 0 |

```sh
for label in reactor complete-stack
do
  full="$WORK/$label"
  git -C "$OTP" worktree add --detach "$full" "$REV"
  git -C "$full" apply "$K/patches/integrated.patch"
  if test "$label" = complete-stack
  then
    git -C "$full" apply "$K/patches/accessibility-guide.patch"
    git -C "$full" apply "$K/patches/slope-help.patch"
    python3 -IB checks/help_patch.py --checkout "$full" --with-routing
  else
    python3 -IB checks/sources.py --checkout "$full" --arm LCS
  fi
  (cd "$full" && application_tests)
  python3 -IB checks/junit.py "$full" --compare "evidence/$label.csv"
  python3 -IB checks/classpath.py "$full" "$WORK/cp-$label"
  python3 -IB checks/defaults.py --jdk "$JAVA_HOME" --classpath-file "$WORK/cp-$label"
done
```

## Rebuild the passenger comparisons

Set `VBB_ZIP` to the pinned full VBB schedule described in [NOTICE.md](NOTICE.md). The rotating public address may already have changed. Only this fresh service-day projection requires the large original archive. The saved comparison works without it. Use the same variables and a fresh output tree. You can substitute `"$WORK/cp-complete-stack"` for `"$WORK/cp-LCS"` in the following commands to exercise the guide changes too.

```sh
python3 -IB "$BERLIN/checks/engine.py" --java "$JAVA_HOME/bin/java" \
  --before-cp "$(cat "$WORK/cp-base")" --after-cp "$(cat "$WORK/cp-LCS")" \
  --out "$WORK/combined-matrix"
python3 -IB "$BERLIN/checks/outages.py" --java "$JAVA_HOME/bin/java" \
  --before-cp "$(cat "$WORK/cp-base")" --after-cp "$(cat "$WORK/cp-LCS")" \
  --out "$WORK/combined-outages"
python3 -IB "$BERLIN/service/replay.py" run --vbb "$VBB_ZIP" \
  --java "$JAVA_HOME/bin/java" --before-cp-file "$WORK/cp-base" \
  --after-cp-file "$WORK/cp-LCS" --out "$WORK/combined-service"
python3 -IB "$STAIRS/tests/native.py" --variant patched --jdk "$JAVA_HOME" \
  --classpath-file "$WORK/cp-LCS" --out "$WORK/combined-stairs"
python3 -IB verify.py --kits "$KITS" --arms "$WORK/arms" --fresh "$WORK"
```

## Rebuild the combined download

Start with the extracted `TransitChecks` kit containing its top-level `SHA256SUMS` and the five original ZIPs in a separate folder named by `DOWNLOADS`. The [pinned list](evidence/kits.json) gives the commit, file size, ZIP digest and manifest digest for each. For example, download `StairMode.zip` at the commit listed under `StairMode`. Use the other four keys the same way. The script refuses a different edition and requires a new output path.

```sh
python3 -IB bundle.py --downloads "$DOWNLOADS" --out "$WORK/TransitDesk.zip"
```

The archive is assembled in sorted order with fixed timestamps. Different zlib versions can compress identical contents to different ZIP bytes. Compare the extracted manifests if needed.

Tanmay Patil directed this work. OpenAI Codex produced the code, tests, analysis and text. Independent human review is pending. [Attribution and terms](NOTICE.md)
