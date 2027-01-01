"""Rebuild both miniature graphs and send the same synthetic SIRI-FM timeline to each.

Only the two local OTP processes and a loopback-only fixture server are contacted.
The first poll transmits each change. Wait for a second poll and the transit
writer acknowledgement before asking planConnection for either profile.
"""

import gzip
import json
import http.client
from pathlib import Path
import re
import socket
import subprocess
import sys
import threading
import time
from datetime import datetime, timezone
from http.server import BaseHTTPRequestHandler, HTTPServer

sys.path.insert(0, str(Path(__file__).resolve().parent))
import engine  # noqa: E402

P = engine.FIX / "plan.graphql"
# Every change has a different active count for unambiguous acknowledgements.
STATES = ("", "4", "45", "456", "45", "5", "", "6", "46", "4", "")
QUERY = P.read_text()


def post(port, q, variables):
    conn = http.client.HTTPConnection("127.0.0.1", port, timeout=15)
    try:
        conn.request(
            "POST",
            "/otp/gtfs/v1",
            json.dumps({"query": q, "variables": variables}),
            {"Content-Type": "application/json"},
        )
        res = conn.getresponse()
        raw = res.read()
        if res.status != 200:
            raise RuntimeError(res.status, raw[:240])
        return json.loads(raw)
    finally:
        conn.close()


def location(i):
    return {"location": {"stopLocation": {"stopLocationId": "1:de:11000:" + i}}}


def variables(wheel):
    return {
        "origin": location("900100020:2:52"),
        "destination": location("900003102:1:51"),
        "departure": "2026-12-28T09:13:00+01:00",
        "wheelchair": wheel,
    }


def snapshot(state):
    def record(i):
        status = "notAvailable" if str(i) in state else "available"
        return f"<FacilityCondition><FacilityRef>F.PA{i}</FacilityRef><FacilityStatus><Status>{status}</Status></FacilityStatus></FacilityCondition>"

    time = (
        datetime.now(timezone.utc)
        .isoformat(timespec="milliseconds")
        .replace("+00:00", "Z")
    )
    return (
        f'<?xml version="1.0" encoding="UTF-8"?><Siri xmlns="http://www.siri.org.uk/siri"><ServiceDelivery><ResponseTimestamp>{time}</ResponseTimestamp><ProducerRef>otp-regression</ProducerRef><FacilityMonitoringDelivery><ResponseTimestamp>{time}</ResponseTimestamp>'
        + "".join(record(i) for i in range(1, 7))
        + "</FacilityMonitoringDelivery></ServiceDelivery></Siri>"
    ).encode()


class Status(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def do_GET(self):
        if self.path != "/status.xml":
            self.send_error(404)
            return
        state = self.server.state
        data = snapshot(state)
        self.send_response(200)
        self.send_header("Content-Type", "application/xml")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)
        self.server.calls.append(state)


def test(r):
    graph = r.build("connection")
    fn = graph / "router-config.json"
    old = fn.read_bytes()
    routing = json.loads(old)
    logfile = r.path / "serve.log"
    with HTTPServer(("127.0.0.1", 0), Status) as srv, logfile.open("xb") as log:
        srv.calls = []
        srv.state = STATES[0]
        routing["updaters"] = [
            {
                "type": "siri-fm-elevator",
                "url": f"http://127.0.0.1:{srv.server_port}/status.xml",
                "frequency": "1s",
                "unknownStatus": "keep-previous",
            }
        ]
        fn.write_text(json.dumps(routing, indent=2) + "\n")
        threading.Thread(target=srv.serve_forever, daemon=True).start()
        with socket.socket() as s:
            s.bind(("127.0.0.1", 0))
            port = s.getsockname()[1]

        proc = subprocess.Popen(
            r.command(
                "--load",
                "--bindAddress",
                "127.0.0.1",
                "--port",
                str(port),
                "--maxThreads",
                "2",
                graph,
            ),
            cwd=r.path,
            env=r.env,
            stdout=log,
            stderr=subprocess.STDOUT,
            stdin=subprocess.DEVNULL,
        )
        try:
            start = time.monotonic()
            while True:
                try:
                    info = post(port, "query {stops {gtfsId name}}", {})
                    engine.require(
                        any(
                            s["gtfsId"] == "1:de:11000:900100020:2:52"
                            for s in info["data"]["stops"]
                        ),
                        "origin missing",
                    )
                    break
                except (ConnectionRefusedError, ConnectionResetError):
                    if proc.poll() is not None or time.monotonic() > start + 130:
                        raise RuntimeError("startup", proc.poll())
                    time.sleep(0.2)
            rows = []
            for j, state in enumerate(STATES):
                n = len(srv.calls)
                srv.state = state
                start = time.monotonic()
                while True:
                    text = logfile.read_text(encoding="utf-8", errors="replace")
                    acks = [
                        int(v)
                        for v in re.findall(r"(\d+) elevators are out of service", text)
                    ]
                    if srv.calls[n:].count(state) >= 2 and acks == list(
                        map(len, STATES[1 : j + 1])
                    ):
                        break
                    if proc.poll() is not None or time.monotonic() > start + 30:
                        raise RuntimeError("status polls", srv.calls, acks)
                    time.sleep(0.1)
                for wheel in (True, False):
                    v = variables(wheel)
                    res = post(port, QUERY, v)
                    engine.require("errors" not in res, res)
                    rows.append(
                        dict(
                            index=j,
                            unavailable=["F.PA" + i for i in state],
                            variables=v,
                            response=res,
                        )
                    )
                    d = [
                        leg["duration"]
                        for e in res["data"]["planConnection"]["edges"]
                        for leg in e["node"]["legs"]
                        if leg["mode"] == "WALK"
                    ]
                    print(
                        r.path.name,
                        j,
                        state or "open",
                        "wheelchair" if wheel else "walk",
                        d,
                        flush=True,
                    )
            payload = (
                json.dumps(rows, sort_keys=True, ensure_ascii=False, indent=2) + "\n"
            ).encode("utf-8")
            (r.path / "outages.json.gz").write_bytes(gzip.compress(payload, mtime=0))
        finally:
            proc.terminate()
            try:
                proc.wait(timeout=12)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()
            srv.shutdown()
            fn.write_bytes(old)


if __name__ == "__main__":
    for r in engine.arguments(__doc__):
        test(r)
