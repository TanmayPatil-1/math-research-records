"""Serve local synthetic SIRI-FM states and issue fixture-specific OTP queries."""

import http.client
import json
import re
import socket
import subprocess
import threading
import time
from datetime import datetime, timezone
from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path

from project import require

QUERY = Path(__file__).with_name("plan.graphql").read_text(encoding="utf-8")
ORIGIN = "de:11000:900100020"
DEST = "de:11000:900003102"
A = ORIGIN + ":2:52"
B = DEST + ":1:51"
CASES = {
    "platform": (A, B),
    "parent": (ORIGIN, DEST),
    "parent-origin": (ORIGIN, B),
    "parent-destination": (A, DEST),
    "reverse": (DEST + ":1:50", ORIGIN + ":1:50"),
    "reverse-parent": (DEST, ORIGIN),
    "other-platform": (ORIGIN + ":2:53", DEST),
    "bus-origin": (ORIGIN + "::5", DEST),
}
# One independent request per physical origin, including four stops outside the parent.
ORIGINS = (
    "1:50",
    "1:51",
    "2:52",
    "2:53",
    "3:54",
    "3:55",
    "4:56",
    "4:57",
    ":1",
    ":3",
    ":4",
    ":5",
    ":7",
    ":8",
)
STATES = [
    ("open", ""),
    ("four", "4"),
    ("pair", "45"),
    ("triple", "456"),
    ("reopen", ""),
]


def point(key):
    return {"location": {"stopLocation": {"stopLocationId": "1:" + key}}}


def parameters(pair, wheelchair, clock="09:13:00"):
    return {
        "origin": point(pair[0]),
        "destination": point(pair[1]),
        "departure": "2026-12-28T" + clock + "+01:00",
        "wheelchair": wheelchair,
    }


def transfer_query(constraint):
    fragment = "preferences: {accessibility:"
    require(QUERY.count(fragment) == 1, "GraphQL preference block changed")
    return QUERY.replace(
        fragment,
        "preferences: {transit: {transfer: {" + constraint + "}}, accessibility:",
    )


def requests():
    one = transfer_query("maximumTransfers: 1")
    direct = transfer_query("maximumTransfers: 0")
    extended = QUERY.replace("first: 3", "first: 12").replace("PT20M", "PT60M")
    automatic = QUERY.replace('    searchWindow: "PT20M"\n', "")
    require(automatic != QUERY and extended != QUERY, "search window not found")
    for name, pair in CASES.items():
        for wheelchair in (True, False):
            suffix = "chair" if wheelchair else "regular"
            vals = parameters(pair, wheelchair)
            yield f"{name}.{suffix}.standard", QUERY, vals
            if name in ("platform", "parent"):
                yield f"{name}.{suffix}.direct", direct, vals
                yield f"{name}.{suffix}.one", one, vals
                yield f"{name}.{suffix}.extended", extended, vals
                yield f"{name}.{suffix}.automatic", automatic, vals
                if wheelchair and name == "platform":
                    for slack in [114, 115, 120]:
                        diagnostic = transfer_query(f'slack: "PT{slack}S"')
                        yield f"{name}.{suffix}.slack{slack}", diagnostic, vals
    for i, suffix in enumerate(ORIGINS, 1):
        vals = parameters((ORIGIN + ":" + suffix, DEST), True)
        yield f"origin-{i:02}.chair.one", one, vals


def post(port, query, variables):
    conn = http.client.HTTPConnection("127.0.0.1", port, timeout=45)
    try:
        payload = json.dumps({"query": query, "variables": variables}).encode()
        conn.request(
            "POST", "/otp/gtfs/v1", payload, {"Content-Type": "application/json"}
        )
        response = conn.getresponse()
        raw = response.read()
        require(response.status == 200, (response.status, raw[:320]))
        data = json.loads(raw)
        require("errors" not in data, str(data.get("errors"))[:500])
        return raw
    finally:
        conn.close()


def siri(closed):
    stamp = (
        datetime.now(timezone.utc)
        .isoformat(timespec="milliseconds")
        .replace("+00:00", "Z")
    )

    def facility(i):
        state = "notAvailable" if str(i) in closed else "available"
        return (
            f"<FacilityCondition><FacilityRef>F.PA{i}</FacilityRef>"
            f"<FacilityStatus><Status>{state}</Status></FacilityStatus></FacilityCondition>"
        )

    return (
        '<?xml version="1.0" encoding="UTF-8"?><Siri xmlns="http://www.siri.org.uk/siri">'
        f"<ServiceDelivery><ResponseTimestamp>{stamp}</ResponseTimestamp>"
        "<ProducerRef>otp-regression</ProducerRef>"
        f"<FacilityMonitoringDelivery><ResponseTimestamp>{stamp}</ResponseTimestamp>"
        + "".join(facility(i) for i in range(1, 7))
        + "</FacilityMonitoringDelivery></ServiceDelivery></Siri>"
    ).encode()


class Status(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def do_GET(self):
        if self.path != "/status.xml":
            self.send_error(404)
            return
        closed = self.server.closed
        raw = siri(closed)
        self.send_response(200)
        self.send_header("Content-Type", "application/xml")
        self.send_header("Content-Length", str(len(raw)))
        self.end_headers()
        self.wfile.write(raw)
        self.server.calls.append(closed)


def run(
    engine, variant, graph, cases=requests, states=STATES, label=None, allow_trips=False
):
    tag = label or graph.name
    captures = engine.work / (tag + "-http")
    captures.mkdir()
    config = graph / "router-config.json"
    initial = config.read_bytes()
    router = json.loads(initial)
    if allow_trips:
        access = router["routingDefaults"]["wheelchairAccessibility"]
        access["trip"] = access["stop"]
    logpath = engine.logs / (tag + "-serve.log")
    with HTTPServer(("127.0.0.1", 0), Status) as status, logpath.open("wb") as output:
        status.calls = []
        status.closed = states[0][1]
        router["updaters"] = [
            {
                "type": "siri-fm-elevator",
                "frequency": "1s",
                "unknownStatus": "keep-previous",
                "url": f"http://127.0.0.1:{status.server_port}/status.xml",
            }
        ]
        config.write_text(json.dumps(router, indent=2) + "\n")
        serving = threading.Thread(target=status.serve_forever, daemon=True)
        serving.start()
        with socket.socket() as sock:
            sock.bind(("127.0.0.1", 0))
            port = sock.getsockname()[1]
        proc = subprocess.Popen(
            engine.command(
                variant,
                "--load",
                "--bindAddress",
                "127.0.0.1",
                "--port",
                port,
                "--maxThreads",
                2,
                graph,
            ),
            cwd=engine.work,
            env=engine.env,
            stdout=output,
            stderr=subprocess.STDOUT,
            stdin=subprocess.DEVNULL,
        )
        try:
            start = time.monotonic()
            while True:
                try:
                    post(port, "query { __typename }", {})
                    break
                except (ConnectionRefusedError, ConnectionResetError):
                    require(
                        proc.poll() is None and time.monotonic() - start < 110,
                        "server startup",
                    )
                    time.sleep(0.20)
            observed = []
            for name, ids in states:
                status.closed = ids
                offset = len(status.calls)
                start = time.monotonic()
                while status.calls[offset:].count(ids) < 2:
                    require(
                        proc.poll() is None and time.monotonic() - start < 35,
                        "SIRI polls",
                    )
                    time.sleep(0.1)
                if observed or ids:
                    observed.append(str(len(ids)))
                    logged = re.findall(
                        r"(\d+) elevators are out of service",
                        logpath.read_text(encoding="utf-8"),
                    )
                    require(
                        logged[-len(observed) :] == observed,
                        ("SIRI application", observed, logged),
                    )
                for case, q, v in cases():
                    filename = captures / (name + "." + case + ".json")
                    filename.write_bytes(post(port, q, v))
                print("HTTP", tag, name, flush=True)
        finally:
            proc.terminate()
            try:
                proc.wait(timeout=12)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()
            status.shutdown()
            serving.join()
            config.write_bytes(initial)
    return captures
