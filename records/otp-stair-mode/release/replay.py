"""Compare two stock OTP builds, with optional loopback replay of 2.10.0."""

import argparse
import csv
import gzip
import hashlib
import http.client
import io
import json
import math
import os
import shutil
import socket
import subprocess
import time
from collections import Counter, defaultdict
from datetime import datetime, timedelta
from pathlib import Path
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
JAR = "5a5d1efd30b19295418ac49ad048c5f5cac341af63dd41d5e2ae5ad9e7b37885"
PARAMS = "4ff68bb75a1137680bd5edbec07c884094f237bec8e182cc08e8df6433f0635a"
FIELD = {
    "inputs/s5.zip": "6af6e01e9d0fa49e4227061713382accae944a981f8091ecac92117c4ca123ea",
    "inputs/roads.osm.pbf": "f8f5bc7805f204b6d03a7e14cb081dac55204c3251ee4db74ddb30020664e39f",
    "inputs/build-config.json": "c340f5a8ea97ba2741c33e8084e50d78f2660b553cd1064b195b60abddf80e38",
    "inputs/variables.json": "c0ed8a299f192dc49c607cd8c95b743ff0a12e8fa512e73079daded811f1716f",
    "request.graphql": "364f94bb5ef34e358b51781056c519d3a6cb5d7ed53e1dc00a5f8b1478674ade",
    "evidence/original.json.gz": "9b3c8e9137ed704ba1cf5f6afc211050ca961538b7fc01bb9e5d1168ce3ae008",
}
GATE, MID = "000300817002", "000300817007"
PLAT, DEST, RETURN = "de:12064:900320007:1:50", "de:12064:900320006:1:50", "de:12064:900320006:1:51"
GEOMETRY = ("gate-chair", "gate-walk", "reverse-chair", "reverse-walk")


def check(ok, message):
    if not ok:
        raise ValueError(message)


def pin(path, expected):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        while block := stream.read(1024 * 1024):
            h.update(block)
    check(h.hexdigest() == expected, f"SHA-256 mismatch for {path.name}")


def canonical(obj):
    return (json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n").encode()


def table(archive, name):
    with archive.open(name + ".txt") as raw, io.TextIOWrapper(raw, "utf-8-sig", newline="") as text:
        return list(csv.DictReader(text, strict=True))


def requests(field, calls):
    """Recreate the field variables using only the twelve controls and the service-day projection."""
    cases = json.loads((field / "inputs/variables.json").read_bytes())
    gate, reverse = cases["gate-chair"], cases["reverse-chair"]
    midnight = datetime.fromisoformat("2026-12-28T00:00:00+01:00")
    for t in range(1200):
        d = midnight + timedelta(hours=9, minutes=50, seconds=t)
        cases[f"time-{d:%H:%M:%S}"] = dict(gate, departure=d.isoformat())

    journeys = defaultdict(dict)
    for call in calls:
        if call["stop_id"] in (PLAT, DEST, RETURN):
            journeys[call["trip_id"]][call["stop_id"]] = call
    check(
        journeys["314853916"][PLAT]["departure_time"] == "10:02:54"
        and journeys["314853916"][DEST]["arrival_time"] == "10:06:48",
        "published S5 times",
    )
    for trip, stops in sorted(journeys.items()):
        for start, end, req in [(PLAT, DEST, gate), (RETURN, PLAT, reverse)]:
            if start not in stops or end not in stops:
                continue
            a, b = stops[start], stops[end]
            if (
                int(a["stop_sequence"]) >= int(b["stop_sequence"])
                or a["pickup_type"] != "0"
                or b["drop_off_type"] != "0"
            ):
                continue
            h, m, s = map(int, a["departure_time"].split(":"))
            if 6 <= h < 22:
                d = midnight + timedelta(hours=h, minutes=m - 1, seconds=s)
                cases["day-" + trip] = dict(req, departure=d.isoformat())
    xy = gate["origin"]["location"]["coordinate"]
    for i in range(-4, 5):
        for j in range(-4, 5):
            coord = {
                "latitude": round(xy["latitude"] + i * 0.00002, 7),
                "longitude": round(xy["longitude"] + j * 0.00003, 7),
            }
            cases[f"grid-{i:+d}{j:+d}"] = dict(gate, origin={"location": {"coordinate": coord}})
    check(hashlib.sha256(canonical(cases)).hexdigest() == PARAMS, "field request variables changed")
    return cases


def decode(encoded):
    """Decode integer coordinate pairs from the encoded polyline."""
    last = [0, 0]
    values = []
    n = shift = 0
    for c in encoded["points"]:
        digit = ord(c) - 63
        n |= (digit & 31) << shift
        if digit & 32:
            shift += 5
            continue
        axis = len(values) % 2
        last[axis] += ~(n >> 1) if n & 1 else n >> 1
        values.append(last[axis])
        n = shift = 0
    check(not shift and len(values) == 2 * encoded["length"], "invalid legGeometry")
    return list(zip(values[::2], values[1::2], strict=True))


def inspect_paths(archive, release, extra):
    """Identify the station links by geometry and exhaustive positive-time directed paths."""
    stops = {r["stop_id"]: r for r in table(archive, "stops")}
    check(all(stops[k]["wheelchair_boarding"] == "1" for k in (GATE, PLAT, DEST)), "GTFS access flags")
    positions = [
        tuple(math.floor(float(stops[k][field]) * 1e5) for field in ("stop_lat", "stop_lon"))
        for k in (GATE, GATE, MID, PLAT)
    ]
    links = defaultdict(list)
    for row in table(archive, "pathways"):
        check(
            row["is_bidirectional"] == "0" and int(row["traversal_time"]) > 0,
            "directed positive weights required",
        )
        links[row["from_stop_id"]].append(row)

    def paths(node, target, seconds, metres):
        if seconds < 0 or metres < 0:
            return
        if seconds == 0 and metres == 0 and node == target:
            yield []
        for link in links[node]:
            for suffix in paths(
                link["to_stop_id"],
                target,
                seconds - int(link["traversal_time"]),
                metres - float(link["length"]),
            ):
                yield [link] + suffix

    alternatives = list(paths(GATE, PLAT, 161, 224))
    check(
        any(
            [e["pathway_id"] for e in route] == ["265342", "265347", "138994"]
            and all(e["pathway_mode"] == "1" for e in route)
            for route in alternatives
        ),
        "walkway alternative",
    )
    check(set(extra) == set(GEOMETRY), "geometry cases")
    for key in GEOMETRY:
        reverse = key.startswith("reverse")
        source, target = (PLAT, GATE) if reverse else (GATE, PLAT)
        found = list(paths(source, target, 30, 42))
        check(len(found) == 1, "expected one station path")
        stair, walk = found[0][::-1] if reverse else found[0]
        check(
            (stair["pathway_id"], walk["pathway_id"])
            == (("139059", "138990") if reverse else ("139053", "138988")),
            "station links",
        )
        check(
            (
                stair["pathway_mode"],
                stair["stair_count"],
                stair["traversal_time"],
                float(stair["length"]),
                walk["pathway_mode"],
            )
            == ("2", "", "5", 7, "1"),
            "GTFS stair",
        )
        data = json.loads(canonical(extra[key]))
        for edge in data["edges"]:
            for leg in edge["node"]["legs"]:
                geo = leg.pop("legGeometry")
                if leg["mode"] == "WALK":
                    check(decode(geo) == (positions[::-1] if reverse else positions), "station geometry")
        check(data == release[key], "adding legGeometry changed another field")
    print("Matched the 30 s, 42 m station path in both directions, including 5 s on stairs.")


def compare(cases, release, dev):
    check(len(cases) == 1389 and cases.keys() == release.keys() == dev.keys(), "paired requests")

    def legs(reply):
        return [leg for e in reply["edges"] for leg in e["node"]["legs"]]

    def trains(reply):
        return tuple(leg["trip"]["gtfsId"] for leg in legs(reply) if leg["trip"])

    def has_stairs(reply):
        return any(
            (s["feature"] or {}).get("__typename") == "StairsUse" for leg in legs(reply) for s in leg["steps"]
        )

    def skip_steps(reply):
        clone = json.loads(canonical(reply))
        for leg in legs(clone):
            del leg["steps"]
        return clone

    differences = Counter()
    grid = Counter()
    for k, r in release.items():
        d = dev[k]
        same_other = r == d or skip_steps(r) == skip_steps(d)
        if r != d:
            differences["steps only" if same_other else "other"] += 1
        else:
            differences["same"] += 1
        if k.startswith("grid-"):
            check(same_other == (k == "grid-+0+0"), k)
            if trains(r) != trains(d):
                features = [s["feature"]["__typename"] for s in legs(r)[0]["steps"] if s["feature"]]
                check(features == ["StairsUse", "Entrance"], k)
            if d["edges"]:
                check((trains(r)[0] == trains(d)[0]) == (trains(r) == trains(d)), k)
            if not d["edges"]:
                check(d["routingErrors"] == [{"code": "NO_STOPS_IN_RANGE"}], k)
            check(len(r["edges"]) == 2, k)
            grid[len(d["edges"]), trains(r) == trains(d), has_stairs(r), has_stairs(d)] += 1
            continue
        if k != "north-chair":
            check(same_other, k)
        else:
            check(
                trains(r) == trains(d) and legs(r)[0]["duration"] == 172 and legs(d)[0]["duration"] == 183, k
            )
        if k.startswith("gate-id-"):
            check(not r["edges"] and r["routingErrors"] == [{"code": "LOCATION_NOT_FOUND"}], k)
        if k in GEOMETRY or k.startswith(("time-", "day-")):
            expected_cost = 302 if cases[k]["chair"] else 62
            for reply in (r, d):
                check(len(reply["edges"]) == 2 and not reply["routingErrors"] and not has_stairs(reply), k)
                walks = [leg for leg in legs(reply) if leg["mode"] == "WALK"]
                check(len(walks) == 2, k)
                for walk in walks:
                    check(
                        (walk["duration"], walk["distance"], walk["generalizedCost"])
                        == (30, 42, expected_cost),
                        k,
                    )
                    check(
                        any((s["feature"] or {}).get("entranceId") == "1:" + GATE for s in walk["steps"]), k
                    )
        if k.startswith("day-"):
            check(trains(r)[0] == "1:" + k[4:], k)
        if k.startswith("time-"):
            check(trains(r)[0] == ("1:314853916" if k <= "time-10:02:24" else "1:314853876"), k)
    check(differences == {"same": 56, "steps only": 1252, "other": 81}, "differences")
    check(
        grid
        == {
            (0, False, True, False): 34,
            (2, False, True, True): 6,
            (2, True, True, True): 2,
            (2, True, False, False): 39,
        },
        "grid",
    )
    for label, series in [("release", release), ("dev", dev)]:
        check(series["grid-+0+0"] == series["gate-chair"], label)
        west = legs(series["grid-+0-1"])[0]
        check(
            west["duration"] == (35 if label == "release" else 2041) and west["steps"][0]["distance"] == 2.01,
            "west of gate",
        )
    for source, steps in [
        (release, [("ENTER_STATION", 0), ("CONTINUE", 42)]),
        (dev, [("ENTER_STATION", 7), ("LEFT", 35)]),
    ]:
        walk, ride = source["gate-chair"]["edges"][0]["node"]["legs"]
        check([(s["relativeDirection"], s["distance"]) for s in walk["steps"]] == steps, "gate steps")
        check(
            ride["from"]["stop"]["gtfsId"] == "1:" + PLAT and ride["to"]["stop"]["gtfsId"] == "1:" + DEST,
            "platforms",
        )
        check(
            walk["steps"][0]["feature"]["wheelchairAccessible"] == "POSSIBLE"
            and ride["from"]["stop"]["wheelchairBoarding"]
            == ride["to"]["stop"]["wheelchairBoarding"]
            == "POSSIBLE",
            "reported accessibility",
        )
        check(ride["start"] == walk["end"], "boarding")
        check(ride["trip"] == {"gtfsId": "1:314853916", "wheelchairAccessible": "POSSIBLE"}, "first S5")
        check(
            (walk["start"]["scheduledTime"], walk["end"]["scheduledTime"], ride["end"]["scheduledTime"])
            == ("2026-12-28T10:02:24+01:00", "2026-12-28T10:02:54+01:00", "2026-12-28T10:06:48+01:00"),
            "timing",
        )
    print("Both builds return S5 314853916 at 10:02:54 CET. No StairsUse appears at the gate.")
    print("1,389 paired replies. 56 identical, 1,252 differ only in steps, 81 differ elsewhere.")
    print("Grid only. 41 same train lists, 34 dev NO_STOPS_IN_RANGE, 6 different train lists.")


def ask(proc, port, query, variables):
    body = canonical({"query": query, "variables": variables})
    deadline = time.monotonic() + 120
    while time.monotonic() < deadline:
        check(proc.poll() is None, "OTP exited, inspect the API log")
        conn = http.client.HTTPConnection("127.0.0.1", port, timeout=45)
        try:
            conn.request("POST", "/otp/gtfs/v1", body, {"Content-Type": "application/json"})
            response = conn.getresponse()
            result = json.loads(response.read())
            check(response.status == 200 and not result.get("errors"), str(result.get("errors"))[:500])
            return result["data"]["planConnection"]
        except ConnectionRefusedError:
            time.sleep(0.2)
        finally:
            conn.close()
    raise TimeoutError("OTP failed to start")


def run(args, cases, release, extra, native):
    root = args.out / ("without-transfers" if native else "unchanged")
    graph = root / "graph"
    graph.mkdir(parents=True)
    inputs = args.field / "inputs"
    shutil.copyfile(inputs / "s5.zip", graph / "s5.gtfs.zip")
    shutil.copyfile(inputs / "roads.osm.pbf", graph / "roads.osm.pbf")
    config = (inputs / "build-config.json").read_bytes()
    if native:
        cfg = json.loads(config)
        del cfg["transfers"]
        config = canonical(cfg)
    (graph / "build-config.json").write_bytes(config)
    command = [
        str(args.java),
        "-XX:ActiveProcessorCount=1",
        "-Xms32m",
        "-Xmx640m",
        f"-Duser.home={root}",
        f"-Djava.io.tmpdir={root}",
        "-Dfile.encoding=UTF-8",
        "-Duser.language=en",
        "-Duser.country=US",
        "-Djava.net.preferIPv4Stack=true",
        "-cp",
        str(args.jar),
        "org.opentripplanner.standalone.OTPMain",
    ]
    env = {"HOME": str(root), "TMPDIR": str(root), "TZ": "UTC", "LC_ALL": "C", "PATH": os.defpath}
    kw = dict(cwd=root, env=env, stdin=subprocess.DEVNULL, stderr=subprocess.STDOUT)
    print("Building", root.name, flush=True)
    with (root / "build.log").open("wb") as log:
        subprocess.run([*command, "--build", "--save", str(graph)], **kw, stdout=log, check=True, timeout=300)
    logbytes = (root / "build.log").read_bytes()
    check((b"Unexpected config parameter: 'transfers:" in logbytes) == (not native), "config warning")
    check(b"Created a total of 0 transfers from 0 stops" in logbytes, "transfer build changed")
    query = (args.field / "request.graphql").read_text(encoding="utf-8")
    geometry = query.replace("legs {", "legs { legGeometry { length points }")
    with socket.socket() as reserved:
        reserved.bind(("127.0.0.1", 0))
        port = reserved.getsockname()[1]
    with (root / "api.log").open("wb") as log:
        proc = subprocess.Popen(
            [
                *command,
                "--load",
                "--bindAddress",
                "127.0.0.1",
                "--port",
                str(port),
                "--maxThreads",
                "2",
                str(graph),
            ],
            **kw,
            stdout=log,
        )
        try:
            for group, q, keys, archive in [
                ("release", query, cases if args.full else GEOMETRY, release),
                ("geometry", geometry, GEOMETRY, extra),
            ]:
                actual = {}
                for k in keys:
                    actual[k] = ask(proc, port, q, cases[k])
                    if len(actual) % 400 == 0:
                        print("Completed", len(actual), flush=True)
                (root / (group + ".json.gz")).write_bytes(gzip.compress(canonical(actual), mtime=0))
                mismatches = [k for k, v in actual.items() if archive[k] != v]
                check(
                    not mismatches,
                    f"{len(mismatches)} different replies in {group}, starting with {mismatches[:3]}",
                )
                print(root.name, group, len(actual), "matched", flush=True)
        finally:
            proc.terminate()
            try:
                proc.wait(timeout=15)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait(timeout=10)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("verify", "run"))
    parser.add_argument("--field", type=Path, default=HERE.parent / "field")
    parser.add_argument("--java", type=Path)
    parser.add_argument("--jar", type=Path)
    parser.add_argument("--out", type=Path)
    parser.add_argument(
        "--full", action="store_true", help="rebuild both configs and run all 1,389 cases each"
    )
    args = parser.parse_args()
    if args.action == "run" and not (args.java and args.jar and args.out):
        parser.error("run requires --java, --jar and --out")
    if args.action == "verify" and any((args.java, args.jar, args.out, args.full)):
        parser.error("verify accepts only --field")
    for path, digest in FIELD.items():
        pin(args.field / path, digest)
    pin(HERE / "evidence/release.json.gz", "14ce6b445098041533b0723bd6dac21b5b678c29eb35830e45602c3c732faafd")
    pin(
        HERE / "evidence/geometry.json.gz", "dc94aa37973638e22597d8493c9c2950a1ed18da28e0227ed834de29543c64da"
    )
    release, extra, dev = [
        json.loads(gzip.decompress(p.read_bytes()))
        for p in (
            HERE / "evidence/release.json.gz",
            HERE / "evidence/geometry.json.gz",
            args.field / "evidence/original.json.gz",
        )
    ]
    with ZipFile(args.field / "inputs/s5.zip") as archive:
        cases = requests(args.field, table(archive, "stop_times"))
        inspect_paths(archive, release, extra)
    compare(cases, release, dev)
    if args.action == "run":
        args.java, args.jar, args.out = args.java.resolve(), args.jar.resolve(), args.out.resolve()
        pin(args.jar, JAR)
        args.out.mkdir(mode=0o700)
        run(args, cases, release, extra, False)
        if args.full:
            run(args, cases, release, extra, True)


if __name__ == "__main__":
    main()
