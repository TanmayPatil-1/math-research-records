"""Build the isolated S5 graph and make local-only OTP requests."""
from datetime import datetime, timedelta
import gzip
import http.client
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import time
from zipfile import ZipFile

from control import compile_sources, local_env
from project import DEST, GATE, PLATFORM, RAMP, check, pack, rows

HERE = Path(__file__).resolve().parent
INPUTS = HERE / "inputs"
QUERY = (HERE / "request.graphql").read_text(encoding="utf-8")
MAIN = "org.opentripplanner.standalone.OTPMain"
TIME = "10:01:20"
DATE = "2026-12-28"
REVERSE = DEST[:-1] + "1"
SCENARIOS = ("original", "mode", "positive")


def point(key):
    return {"location": {"stopLocation": {"stopLocationId": "1:" + key}}}


def xy(lat, lon):
    return {"location": {"coordinate": {"latitude": round(lat, 7), "longitude": round(lon, 7)}}}


def vars_for(source, target=point(DEST), chair=True, clock=TIME):
    return {
        "origin": source, "destination": target, "chair": chair,
        "departure": DATE + "T" + clock + "+01:00",
    }


def tests(extended):
    with ZipFile(INPUTS / "s5.zip") as z:
        stops = {s["stop_id"]: s for s in rows(z, "stops")}
    (lat, lon), ramp = [
        tuple(float(stops[s][k]) for k in ("stop_lat", "stop_lon")) for s in (GATE, RAMP)
    ]
    exact = xy(lat, lon)
    for chair in [True, False]:
        mode = "chair" if chair else "walk"
        for name, origin in (
            ("gate", exact), ("platform", point(PLATFORM)), ("gate-id", point(GATE)),
            ("ramp", xy(*ramp)), ("north", xy(lat + 0.00006, lon)),
        ):
            yield name + "-" + mode, vars_for(origin, chair=chair)
        yield "reverse-" + mode, vars_for(point(REVERSE), exact, chair)
    if extended:
        start = datetime.fromisoformat("2026-12-28T09:50:00")
        for tick in range(1200):
            clock = (start + timedelta(seconds=tick)).strftime("%H:%M:%S")
            yield "time-" + clock, vars_for(exact, clock=clock)
        # Use one minute before each advertised trip during the selected daytime interval.
        from schedules import s5
        _, trips = s5(INPUTS / "s5.zip")
        for trip, route in sorted(trips.items()):
            if 21600 <= route["departure"] < 79200:
                time_of_day = datetime.fromisoformat(DATE) + timedelta(seconds=route["departure"] - 60)
                a, b = (exact, point(DEST)) if route["origin"] == PLATFORM else (point(REVERSE), exact)
                yield "day-" + trip, vars_for(a, b, clock=time_of_day.strftime("%H:%M:%S"))
        # A small grid of hypothetical starting points, some off a street.
        for i in range(-4, 5):
            for j in range(-4, 5):
                yield f"grid-{i:+d}{j:+d}", vars_for(xy(lat + i * 0.00002, lon + j * 0.00003))


def labeled():
    """Set only signposted_as to the source ID, never a cost or access field."""
    with ZipFile(INPUTS / "s5.zip") as z:
        tables = {n[:-4]: list(rows(z, n[:-4])) for n in z.namelist()}
    for p in tables["pathways"]:
        check(p["is_bidirectional"] == "0", "unexpected reversible VBB edge")
        p["signposted_as"] = "trace-" + p["pathway_id"]
    return pack(tables)


def canonical(result):
    return (json.dumps(result, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n").encode()


def request(proc, port, data):
    deadline = time.monotonic() + 120
    body = canonical({"query": QUERY, "variables": data})
    while time.monotonic() < deadline:
        check(proc.poll() is None, "OTP exited before returning the queries")
        conn = http.client.HTTPConnection("127.0.0.1", port, timeout=50)
        try:
            conn.request("POST", "/otp/gtfs/v1", body, {"Content-Type": "application/json"})
            response = conn.getresponse()
            payload = response.read(2_000_001)
            check(response.status == 200 and len(payload) <= 2_000_000, "invalid local reply")
            result = json.loads(payload)
            check("errors" not in result, str(result.get("errors"))[:750])
            return result["data"]["planConnection"]
        except ConnectionRefusedError:
            time.sleep(0.1)
        finally:
            conn.close()
    raise TimeoutError("local OTP startup")


def buildserve(root, variant, jdk, cp, trace=False, extended=True, reuse=False):
    label = variant + ("-trace" if trace else "")
    graph = root / label
    cmd = [
        str(jdk / "bin/java"), "-XX:ActiveProcessorCount=1", "-Xmx768m", "-Xms32m",
        "-Duser.home=" + str(root), "-Djava.io.tmpdir=" + str(root),
        "-Djava.net.preferIPv4Stack=true", "-Dfile.encoding=UTF-8",
        "-Duser.language=en", "-Duser.country=US", "-cp", cp, MAIN,
    ]
    kw = dict(cwd=root, env=local_env(root), stdin=subprocess.DEVNULL, stderr=subprocess.STDOUT)
    if not reuse or not (graph / "graph.obj").exists():
        graph.mkdir()
        if trace:
            (graph / "s5.gtfs.zip").write_bytes(labeled())
        else:
            shutil.copyfile(INPUTS / "s5.zip", graph / "s5.gtfs.zip")
        for f in ["roads.osm.pbf", "build-config.json"]:
            shutil.copyfile(INPUTS / f, graph / f)
        with (root / (label + "-build.log")).open("wb") as log:
            subprocess.run([*cmd, "--build", "--save", str(graph)], **kw, stdout=log, check=True, timeout=180)
    check((graph / "graph.obj").is_file(), "missing local graph")
    print("Graph ready", label, flush=True)
    with socket.socket() as temp:
        temp.bind(("127.0.0.1", 0))
        port = temp.getsockname()[1]
    output = {}
    with (root / (label + "-api.log")).open("wb") as log:
        proc = subprocess.Popen([
            *cmd, "--load", "--bindAddress", "127.0.0.1", "--port", str(port),
            "--maxThreads", "2", str(graph),
        ], **kw, stdout=log)
        try:
            for idx, (name, config) in enumerate(tests(extended and not trace), 1):
                output[name] = request(proc, port, config)
                if idx % 100 == 0:
                    print("Completed", label, idx, flush=True)
        finally:
            proc.terminate()
            try:
                proc.wait(timeout=20)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait(timeout=10)
    print("Queries complete", label, len(output), flush=True)
    return output


def compact(output):
    return gzip.compress(canonical(output), compresslevel=9, mtime=0)
