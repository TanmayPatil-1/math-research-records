"""Build one local graph. Run the selected OTP configurations serially over loopback."""
import http.client
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import time

MAIN = "org.opentripplanner.standalone.OTPMain"
ANCHORS = ("+0+0", "+0-1", "+0-2", "-2-1")
LIMITS = (2684, 2685, 2752, 2753, 4027, 4028)


def check(ok, message):
    if not ok:
        raise ValueError(message)


def compact(data):
    return (json.dumps(data, sort_keys=True, ensure_ascii=False, separators=(",", ":")) + "\n").encode()


def queries(stairs):
    base = json.loads((stairs / "field/inputs/variables.json").read_bytes())["gate-chair"]
    gate = base["origin"]["location"]["coordinate"]
    output = {}
    for north in range(-4, 5):
        for east in range(-4, 5):
            coord = dict(
                latitude=round(gate["latitude"] + north * 0.00002, 7),
                longitude=round(gate["longitude"] + east * 0.00003, 7),
            )
            output[f"{north:+d}{east:+d}"] = dict(base, origin={"location": {"coordinate": coord}})
    return output


def _request(proc, port, query, variables):
    deadline = time.monotonic() + 120
    payload = compact({"query": query, "variables": variables})
    while time.monotonic() < deadline:
        check(proc.poll() is None, "Local OTP exited before responding.")
        connection = http.client.HTTPConnection("127.0.0.1", port, timeout=45)
        try:
            connection.request("POST", "/otp/gtfs/v1", payload, {"Content-Type": "application/json"})
            response = connection.getresponse()
            data = response.read(1_000_001)
            check(response.status == 200 and len(data) <= 1_000_000, "Invalid local HTTP response.")
            result = json.loads(data)
            check(not result.get("errors"), "Local GraphQL error. " + str(result.get("errors"))[:500])
            return result["data"]["planConnection"]
        except ConnectionRefusedError:
            time.sleep(0.15)
        finally:
            connection.close()
    raise TimeoutError("Local OTP startup timed out.")


class Runner:
    """Only read the supplied classpath and source files. Write to a disposable directory."""

    def __init__(self, root, stairs, jdk, classpath_file):
        self.root = root.resolve()
        self.stairs = stairs
        self.graph = self.root / "graph"
        self.query = (stairs / "field/request.graphql").read_text(encoding="utf-8")
        check(self.query.count("routingErrors { code }") == 1, "Unexpected field query.")
        self.query = self.query.replace("routingErrors { code }", "routingErrors { code inputField }")
        check(self.query.count("steps {") == 1 and "PT40M" in self.query, "Expected field options.")
        self.query = self.query.replace("steps {", "legGeometry { length points }\n          steps {")
        self.variables = queries(stairs)
        cp = classpath_file.read_text(encoding="utf-8").strip()
        entries = [Path(item) for item in cp.split(os.pathsep)]
        check(all(p.is_absolute() and p.exists() for p in entries), "Use existing absolute classpath entries.")
        check(not any(p.name == "test-classes" for p in entries), "Use a production classpath.")
        for module in ("application", "street", "astar"):
            suffix = "/" + module + "/target/classes"
            check(
                any(p.as_posix().endswith(suffix) and p.is_dir() for p in entries),
                f"Missing {module} production classes.",
            )
        self.command = [
            str(jdk.resolve() / "bin/java"), "-XX:ActiveProcessorCount=1", "-Xms32m", "-Xmx768m",
            "-Dfile.encoding=UTF-8", "-Djava.net.preferIPv4Stack=true",
            "-Duser.language=en", "-Duser.country=US", "-Duser.home=" + str(self.root),
            "-Djava.io.tmpdir=" + str(self.root), "-cp", cp, MAIN,
        ]
        env = {"HOME": str(self.root), "TMPDIR": str(self.root), "TZ": "UTC", "PATH": os.defpath, "LC_ALL": "C"}
        self.options = dict(cwd=self.root, env=env, stdin=subprocess.DEVNULL, stderr=subprocess.STDOUT)

    def build(self):
        self.graph.mkdir()
        for source, target in (
            ("s5.zip", "s5.gtfs.zip"),
            ("roads.osm.pbf", "roads.osm.pbf"),
            ("build-config.json", "build-config.json"),
        ):
            shutil.copyfile(self.stairs / "field/inputs" / source, self.graph / target)
        with (self.root / "build.log").open("wb") as log:
            subprocess.run(
                [*self.command, "--build", "--save", str(self.graph)], **self.options,
                stdout=log, check=True, timeout=180,
            )
        check((self.graph / "graph.obj").is_file(), "Missing graph after local build.")
        print("Built one graph.", flush=True)

    def serve(self, label, defaults, keys, controls=False):
        config = self.graph / "router-config.json"
        if defaults:
            config.write_bytes(compact({"routingDefaults": defaults}))
        else:
            check(not config.exists(), "Expected a clean default configuration.")
        with socket.socket() as sock:
            sock.bind(("127.0.0.1", 0))
            port = sock.getsockname()[1]
        replies = {}
        with (self.root / (label + ".log")).open("wb") as log:
            proc = subprocess.Popen(
                [
                    *self.command, "--load", "--bindAddress", "127.0.0.1", "--port", str(port),
                    "--maxThreads", "2", str(self.graph),
                ],
                **self.options, stdout=log,
            )
            try:
                for key in keys:
                    req = self.variables[key]
                    replies[key] = _request(proc, port, self.query, req)
                    if controls:
                        replies["walk" + key] = _request(proc, port, self.query, dict(req, chair=False))
                        query = self.query.replace("PT40M", "PT90M")
                        replies["window" + key] = _request(proc, port, query, req)
            finally:
                proc.terminate()
                try:
                    proc.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait(timeout=10)
        print(f"{label} completed {len(replies)} requests.", flush=True)
        return replies

    def run(self):
        """One serialized graph, six full grids and six four-point boundary checks."""
        self.build()
        keys = list(self.variables)
        stock = self.serve("default", {}, keys, controls=True)
        records = {
            name: {key: stock[prefix + key] for key in keys}
            for name, prefix in (("default", ""), ("walk", "walk"), ("window", "window"))
        }
        for label, defaults in (
            ("wide", {"accessEgress": {"maxDuration": "PT6H"}}),
            ("factor", {"wheelchairAccessibility": {"stairsTimeFactor": 1.0}}),
            ("ninety", {"accessEgress": {"maxDuration": "PT90M"}}),
        ):
            records[label] = self.serve(label, defaults, keys)
        for seconds in LIMITS:
            label = f"s{seconds}"
            defaults = {"accessEgress": {"maxDuration": f"PT{seconds}S"}}
            records[label] = self.serve(label, defaults, ANCHORS)
        return records
