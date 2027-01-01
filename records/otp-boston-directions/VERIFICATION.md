# Reproduce the comparison

[Results](README.md) · [Worked example](NOTE.md) · [Source pins and licenses](NOTICE.md)

## Directions-only replay

Use Python 3.12 for offline verification. With the JDK and pinned JAR described below, the second command builds four graphs and starts six sequential servers on loopback. No Node installation is needed for these two commands.

```sh
python3 -IB directions.py
python3 -IB directions.py --jdk "$JDK25" --jar "$OTP_JAR"
```

[The dedicated driver](directions.py) uses [directions.patch](otp/directions.patch). It repeats the `patched` and `both` slots with the conservative change. The 48 requests use the same inputs as the earlier experiment. [All 48 response hashes](evidence/directions.csv) cover 30 ordinary Boston bodies, ten sign-labelled controls, four explicit-time controls and four competing-lift cases. The first 44 bodies match the corresponding earlier [saved responses](evidence/responses.json.gz) byte for byte. The [other four](evidence/directions.json.gz) are independently reconstructed from the unmodified replies by changing just three elevator fields. The live rerun checks all bytes and a further 602 body hashes against the `patched` and `both` rows in [the start-time comparison](evidence/window.csv). Offline mode checks the saved responses and timing samples without running the servers.

## 1. Verify the package offline

Use Python 3.12 from this folder. The first command checks [SHA-256](SHA256SUMS), source blobs, inputs, stored responses, graph edges, three-language output and the timetable. The second also expands the evidence to a new sibling directory. Both leave this folder unchanged.

```sh
python3 -IB replay.py --example
python3 -IB replay.py --out ../saved
```

To inspect one pair directly, open `../saved/http/boston-signed-access-chair-090200.json` and `../saved/http/boston-both-access-chair-090200.json`. In `data.planConnection.edges[0].node.legs[0].steps`, find `feature.__typename` equal to `ElevatorUse`. Compare `feature.to`, then the corresponding `en.defaultText` values under `captures` in `../saved/rendered.json`. The [worked example](NOTE.md) connects those values to GTFS.

## 2. Repeat the earlier timing experiment and client runs

Use Git, JDK 25, Node 24 and npm. Set `JDK25` to the JDK directory and `OTP_JAR` to the [2.10.0 shaded JAR](https://repo.maven.apache.org/maven2/org/opentripplanner/otp-shaded/2.10.0/otp-shaded-2.10.0.jar). The driver requires its SHA-256 to be `5a5d1efd30b19295418ac49ad048c5f5cac341af63dd41d5e2ae5ad9e7b37885`.

```sh
mkdir ../client-deps
cp client/package*.json ../client-deps/
npm ci --prefix ../client-deps --ignore-scripts --no-audit --no-fund
python3 -IB replay.py --jdk "$JDK25" --jar "$OTP_JAR" \
  --modules ../client-deps/node_modules --out ../fresh
```

Only npm needs downloads if the packages are uncached. Add `--offline` to npm for a populated cache. Omit `--modules` to rerun only OTP, or omit both Java arguments to render the saved responses. Omit `--out` for temporary output. Keep local server logs private because they can include machine paths.

For this earlier experiment, the [server driver](checks/server.py) applies [release.patch](otp/release.patch) and the stair correction to separate source copies. It builds eight graphs, then runs twelve sequential HTTP servers on `127.0.0.1`. Each Java process sees one CPU with a heap of at most 768 MiB. The [query](fixture/plan.graphql) asks for three options within 20 minutes. [Cases](fixture/cases.json) include both directions and both wheelchair settings. The [Boston build](fixture/ma-build.json) uses `adaptivePruningFactor=1` because default pruning disconnected part of the clipped street network.

| Case | Graph builds | Server loads | Original queries |
| --- | ---: | ---: | ---: |
| Synthetic explicit time and competing lifts | 4 | 4 | 16 |
| Boston | 2 | 4 | 60 |
| Boston with pathway IDs on non-lift signs | 2 | 4 | 20 |

`release` and `signed` use the original graph. `patched` and `both` use the level change at build time. Only `signed` and `both` use the upstream stair predicate at query time. The release executable reads both graphs. The [build summaries](evidence/builds.csv) show 94 isolated stops and 90 stops unlinked for transfers in each Boston graph. Their date-dependent `NoFutureDates` warning is excluded from the equality check.

## 3. Compare the evidence

- [Request and body hashes](evidence/receipts.csv) cover all 96 original exchanges. [First options](evidence/first.csv) retain the earliest subway departure. Synthetic cases also contain a walk-only alternative.
- The four Boston servers each repeat 301 starts one second apart, including the 11 original samples. The [eight intervals](evidence/window.csv) group identical response hashes. [Timetable lookup](checks/budget.py) uses measured approach durations as inputs. These 1,204 checks add no client renders.
- [GraphProbe](checks/GraphProbe.java) reads each serialized graph and traverses links separately. [Raw release](evidence/release.tsv.gz) and [signed](evidence/signed.tsv.gz) rows are checked against GTFS by [graph.py](checks/graph.py). [Selected edges](evidence/edges.csv) use milliseconds for elapsed time. Routing weights are separate, rounded to three decimals there.
- The [client query](digitransit-ui/src/client/component/itinerary/queries/PlanConnection.js) requests the destination name. The [React harness](client/render.mjs) isolates layout, alerts, analytics and surrounding services. [Tests](client/app.jsx) cover 256 subway itineraries × two walking legs × three languages. Five controls edit the entrance, destination, name, direction or number of rides. The tests exclude the complete application, browser styles, assistive technology and production query.

The raw tab-separated rows begin with type and graph. Lift columns then give pathway, endpoint IDs, index gap, both level and name pairs, supplied seconds and total milliseconds. Stair columns give endpoint IDs, signed count, distance in metres, elapsed milliseconds and weight.

The fresh run requires byte equality of the 96 response bodies, graph dumps and render file, plus all 1,204 timing digests. Verified on Linux with Python 3.12.14, Corretto 25.0.5.1.2, Git 2.56.1, Node 24.22.3 and npm 11.19.1. The archived validator summaries were checked against fixture hashes. This replay does not run the validator.

## Offline viewer

Open [Viewer.html](Viewer.html) from the extracted folder. Its first comparison uses the fixed 09:02 sample in [0902.csv](evidence/0902.csv). The time slider reads [the four build windows](evidence/window.csv), with matching times grouped under each stair rule. Run `python3 -IB viewer.py` to compare the embedded values with those tables. All data and scripts are local. Only the source links lead to external websites.
