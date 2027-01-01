"""Rebuild isolated OpenTripPlanner graphs and query the released GraphQL server."""

import hashlib
import http.client
import json
import os
import shutil
import socket
import subprocess
import time
from datetime import datetime, timedelta
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
CHECKS = HERE / "checks"
FIX = HERE / "fixture"
OTP = HERE / "otp"
JAR_SHA = "5a5d1efd30b19295418ac49ad048c5f5cac341af63dd41d5e2ae5ad9e7b37885"
MAIN = "org.opentripplanner.standalone.OTPMain"


def check(result, why):
    if not result:
        raise ValueError(why)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as source:
        for buf in iter(lambda: source.read(2**20), b""):
            h.update(buf)
    return h.hexdigest()


def java(jdk, work, classpath, main=MAIN):
    return [
        str(jdk / "bin/java"),
        "-XX:ActiveProcessorCount=1",
        "-Xmx768m",
        "-Xms32m",
        f"-Duser.home={work}",
        f"-Djava.io.tmpdir={work}",
        "-Djava.net.preferIPv4Stack=true",
        "-Dfile.encoding=UTF-8",
        "-cp",
        os.pathsep.join(str(p) for p in classpath),
        str(main),
    ]


def env(work):
    return {
        "HOME": str(work),
        "TMPDIR": str(work),
        "PATH": os.defpath,
        "GIT_CEILING_DIRECTORIES": str(work.parent),
        "GIT_CONFIG_NOSYSTEM": "1",
        "TZ": "UTC",
        "LC_ALL": "C",
    }


def compile_patch(jdk, jar, work, stairs=False, directions=False):
    """Compile the timing experiment, directions fix or upstream stair control."""
    meta = json.loads((OTP / "source.json").read_bytes())
    path = "application/src/main/java/org/opentripplanner/graph_builder/module/AddTransitEntitiesToGraph.java"
    if stairs:
        path = "street/src/main/java/org/opentripplanner/street/model/edge/PathwayEdge.java"
    patch = "stair-control.patch" if stairs else "release.patch"
    if directions:
        check(not stairs, "choose one source file")
        patch = "directions.patch"
    source = OTP / Path(path).name
    check(digest(source) == meta["files"][path]["sha256"], "unexpected OTP source " + path)
    dest = work / path
    dest.parent.mkdir(parents=True)
    shutil.copyfile(source, dest)
    git = shutil.which("git")
    check(git, "Git must be on PATH")
    for flags in (["--check"], []):
        subprocess.run(
            [git, "apply", *flags, "--whitespace=error", str(OTP / patch)],
            cwd=work,
            env=env(work),
            check=True,
            timeout=30,
        )
    cls = work / ("stairs" if stairs else "levels")
    cls.mkdir()
    subprocess.run(
        [
            str(jdk / "bin/javac"),
            "-proc:none",
            "-J-XX:ActiveProcessorCount=1",
            "-J-Xmx512m",
            f"-J-Djava.io.tmpdir={work}",
            f"-J-Duser.home={work}",
            "-encoding",
            "UTF-8",
            "-cp",
            str(jar),
            "-d",
            str(cls),
            str(dest),
        ],
        env=env(work),
        cwd=work,
        check=True,
        timeout=90,
    )
    check(
        list(cls.rglob("*.class"))
        == [cls / (path.split("/src/main/java/")[1].removesuffix(".java") + ".class")],
        "unexpected compiled classes",
    )
    return cls


def cases(case):
    coords = case["coordinates"]
    a, b = [
        {"location": {"coordinate": {"latitude": lat, "longitude": lon}}}
        for lat, lon in coords
    ]
    for direction, origin, destination, t in [
        ("access", a, b, "08:55:00"),
        ("egress", b, a, "09:05:00"),
    ]:
        for wheelchair in (True, False):
            name = direction + ("-chair" if wheelchair else "-regular")
            yield (
                name,
                {
                    "origin": origin,
                    "destination": destination,
                    "departure": f"2026-12-31T{t}-05:00",
                    "wheelchair": wheelchair,
                },
            )

    for t in case.get("southbound", []):
        stamp = t.replace(":", "")
        yield (
            f"access-chair-{stamp}",
            {
                "origin": a,
                "destination": b,
                "departure": f"2026-12-31T{t}-05:00",
                "wheelchair": True,
            },
        )


def sweep(case):
    """Repeat this route once per whole second, including the original eleven starts."""
    start, end = [
        datetime.fromisoformat("2026-12-31T" + t)
        for t in (case["southbound"][0], case["southbound"][-1])
    ]
    check((end - start).total_seconds() == 300, "five-minute window")
    clocks = [(start + timedelta(seconds=i)).strftime("%H:%M:%S") for i in range(301)]
    for suffix, variables in cases(dict(case, southbound=clocks)):
        if suffix.startswith("access-chair-"):
            yield suffix, variables


def request_body(variables):
    return json.dumps(
        {
            "query": (FIX / "plan.graphql").read_text(encoding="utf-8"),
            "variables": variables,
        }
    ).encode("utf-8")


def query(port, proc, variables):
    content = request_body(variables)
    deadline = time.monotonic() + 110
    while time.monotonic() < deadline:
        check(proc.poll() is None, f"OTP exited early with status {proc.returncode}")
        connection = http.client.HTTPConnection("127.0.0.1", port, timeout=60)
        try:
            connection.request(
                "POST", "/otp/gtfs/v1", content, {"Content-Type": "application/json"}
            )
            response = connection.getresponse()
            body = response.read()
            check(response.status == 200, f"HTTP {response.status} {body[:240]}")
            result = json.loads(body)
            check("errors" not in result, str(result.get("errors"))[:360])
            check(
                result["data"]["planConnection"]["routingErrors"] == [],
                str(result["data"]["planConnection"]["routingErrors"]),
            )
            return body
        except ConnectionRefusedError:
            time.sleep(0.1)
        finally:
            connection.close()
    raise TimeoutError("OTP did not start")


def capture(jdk, jar, work, build_classpath, name, case):
    graph = work / name
    graph.mkdir()
    for src, target in [
        (FIX / case["feed"], "feed.gtfs.zip"),
        (FIX / case["street"], "streets.osm.pbf"),
        (FIX / case.get("config", "build-config.json"), "build-config.json"),
    ]:
        actual = src if src.is_file() else work / "derived" / src.name
        shutil.copyfile(actual, graph / target)
    with (work / (name + "-build.log")).open("wb") as log:
        subprocess.run(
            [*java(jdk, work, build_classpath), "--build", "--save", str(graph)],
            cwd=work,
            env=env(work),
            stdout=log,
            stderr=subprocess.STDOUT,
            check=True,
            timeout=150,
        )
    check((graph / "graph.obj").is_file(), "no graph")
    return graph


def serve(jdk, work, graph, name, case, run_classpath):
    # The baseline and level-patched graphs are read with the original binary.
    # A second read, marked signed or both, changes the stair predicate only.
    with socket.socket() as local:
        local.bind(("127.0.0.1", 0))
        port = local.getsockname()[1]
    with (work / (name + "-serve.log")).open("wb") as log:
        proc = subprocess.Popen(
            [
                *java(jdk, work, run_classpath),
                "--load",
                "--bindAddress",
                "127.0.0.1",
                "--port",
                str(port),
                "--maxThreads",
                "2",
                str(graph),
            ],
            cwd=work,
            env=env(work),
            stdin=subprocess.DEVNULL,
            stdout=log,
            stderr=subprocess.STDOUT,
        )
        try:
            for suffix, variables in cases(case):
                path = work / "http" / f"{name}-{suffix}.json"
                path.write_bytes(query(port, proc, variables))
            print(f"HTTP 200 {name} · {len(list(cases(case)))} original queries", flush=True)
            if name.startswith("boston-"):
                with (work / (name + "-window.csv")).open("x", encoding="utf-8") as file:
                    for suffix, variables in sweep(case):
                        raw = query(port, proc, variables)
                        file.write(f"{suffix[-6:]},{hashlib.sha256(raw).hexdigest()}\n")
                print(f"HTTP 200 {name} · 301 whole-second starts", flush=True)
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=12)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def inspect_graphs(jdk, jar, work, stairs):
    # Neither helper changes graph construction, graph data or routing code.
    helpers = work / "helpers"
    helpers.mkdir()
    subprocess.run(
        [
            str(jdk / "bin/javac"),
            "-proc:none",
            "-J-XX:ActiveProcessorCount=1",
            "-J-Xmx512m",
            f"-J-Djava.io.tmpdir={work}",
            f"-J-Duser.home={work}",
            "-encoding",
            "UTF-8",
            "-cp",
            str(jar),
            "-d",
            str(helpers),
            str(CHECKS / "Defaults.java"),
            str(CHECKS / "GraphProbe.java"),
        ],
        env=env(work),
        cwd=work,
        check=True,
        timeout=90,
    )
    with (work / "defaults.txt").open("xb") as out:
        subprocess.run(
            java(jdk, work, [helpers, jar], "Defaults"),
            cwd=work,
            env=env(work),
            check=True,
            timeout=90,
            stdout=out,
        )
    field = ["boston-release", "boston-patched", "trace-release", "trace-patched"]
    extras = ["explicit-release", "explicit-patched", "choice-release", "choice-patched"]
    for tag, graphs, cp in [
        ("release", field + extras, [helpers, jar]),
        ("signed", field, [helpers, stairs, jar]),
    ]:
        with (work / (tag + "-probe.log")).open("xb") as log:
            subprocess.run(
                [*java(jdk, work, cp, "GraphProbe"), tag + ".tsv", *graphs],
                cwd=work,
                env=env(work),
                check=True,
                timeout=180,
                stdout=log,
                stderr=subprocess.STDOUT,
            )


def replay(jdk, jar, work, derived):
    check(digest(jar) == JAR_SHA, "expected otp-shaded-2.10.0.jar")
    work.mkdir()
    (work / "http").mkdir()
    (work / "derived").mkdir()
    for name, blob in derived.items():
        (work / "derived" / name).write_bytes(blob)
    levels = compile_patch(jdk, jar, work)
    stairs = compile_patch(jdk, jar, work, stairs=True)
    for scenario, case in json.loads((FIX / "cases.json").read_bytes()).items():
        for build, cp in [("release", [jar]), ("patched", [levels, jar])]:
            name = f"{scenario}-{build}"
            graph = capture(jdk, jar, work, cp, name, case)
            serve(jdk, work, graph, name, case, [jar])
            if scenario in {"boston", "trace"}:
                name = scenario + ("-signed" if build == "release" else "-both")
                serve(jdk, work, graph, name, case, [stairs, jar])
    inspect_graphs(jdk, jar, work, stairs)
