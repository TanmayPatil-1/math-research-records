"""Run each local OTP build and server with the same variant-specific classpath."""

import json
import os
import shutil
import subprocess
from pathlib import Path
from zipfile import ZipFile

from project import MAP_SHA, digest, require

COMMIT = "127720170ecc3486057053b4146a1c3be82bbdc0"
BEFORE = "before"
AFTER = "after"
POLICIES = ("cost", "strict", "permissive")
SOURCE_HASHES = {
    BEFORE: "d02cae6ca72384a30c2e924cf73b5b29970da72e406bc5ea1827aeb150688a2a",
    AFTER: "a8a6e656661e3540ea1e8d9ae2131e01cb8237b8e3b0124cc5a17685dece720b",
}
CONFIGS = {
    "build-config.json": "eb7c63ac009a204a40bc16923e0047c9af833f6cedbf708e9d9e9acc4a949024",
    "router-config.json": "afb93b3360f3999b5603d64888fed5288ef3261608c0829fb07a30c44ac67778",
    "berlin.osm.pbf": MAP_SHA,
}
FINDER = "org/opentripplanner/transit/transfer/regular/internal/AlternativeTransferPathFinder.class"


def check_fixture(folder):
    for name, expected in CONFIGS.items():
        require(
            digest(folder / name) == expected,
            "expected the main Berlin fixture " + name,
        )


def finder(cp, variant):
    """Identify the first transfer implementation on a local directory/JAR classpath."""
    parts = [Path(s) for s in cp.split(os.pathsep)]
    require(
        all(p.is_absolute() and "*" not in str(p) for p in parts),
        "use an absolute, expanded classpath",
    )
    for path in parts:
        if path.is_dir() and (path / FINDER).is_file():
            source = (
                path.parent.parent / "src/main/java" / Path(FINDER).with_suffix(".java")
            )
            if source.is_file():
                require(
                    digest(source) == SOURCE_HASHES[variant],
                    "unexpected transfer source for " + variant,
                )
                print("Checked transfer source", variant, flush=True)
            return (path / FINDER).read_bytes()
        if path.is_file() and path.suffix == ".jar":
            with ZipFile(path) as jar:
                if FINDER in jar.namelist():
                    return jar.read(FINDER)
    raise ValueError("missing AlternativeTransferPathFinder")


class Engine:
    def __init__(self, work, java, before, after, fixture):
        check_fixture(fixture)
        require(
            finder(before, BEFORE) != finder(after, AFTER),
            "supply two distinct OTP builds",
        )
        self.fixture = fixture
        self.work = work.resolve()
        self.java = java.resolve(strict=True)
        self.classpaths = {BEFORE: before, AFTER: after}
        self.home = self.work / "home"
        self.home.mkdir(exist_ok=True)
        self.logs = self.work / "logs"
        self.logs.mkdir(exist_ok=True)
        self.env = {
            "HOME": str(self.home),
            "TMPDIR": str(self.home),
            "TZ": "Europe/Berlin",
            "PATH": os.defpath,
            "LC_ALL": "C",
        }

    def command(self, variant, *args):
        return [
            str(self.java),
            "-XX:ActiveProcessorCount=1",
            "-Xmx1184m",
            "-Xms32m",
            "-Duser.home=" + str(self.home),
            "-Djava.io.tmpdir=" + str(self.home),
            "-Djava.net.preferIPv4Stack=true",
            "-Dfile.encoding=UTF-8",
            "-Duser.language=en",
            "-Duser.country=US",
            "-cp",
            self.classpaths[variant],
            "org.opentripplanner.standalone.OTPMain",
            *map(str, args),
        ]

    def build(self, variant, policy, feed):
        require(policy in ("strict", "cost"), "build policy")
        name = policy + "-" + variant
        graph = self.work / name
        graph.mkdir()
        shutil.copyfile(self.fixture / "berlin.osm.pbf", graph / "station.osm.pbf")
        shutil.copyfile(feed, graph / "trial.gtfs.zip")
        for key in ("build", "router"):
            fname = key + "-config.json"
            config = json.loads((self.fixture / fname).read_bytes())
            if policy == "strict" and key == "build":
                del config["transfers"]["wheelchair"]["stop"]
            if policy == "strict" and key == "router":
                config = {}
            (graph / fname).write_text(
                json.dumps(config, indent=2) + "\n", encoding="utf-8"
            )
        logfile = self.logs / (name + "-build.log")
        with logfile.open("wb") as log:
            subprocess.run(
                self.command(variant, "--build", "--save", graph),
                cwd=self.work,
                env=self.env,
                stdout=log,
                stderr=subprocess.STDOUT,
                check=True,
                timeout=600,
            )
        require((graph / "graph.obj").is_file(), "graph missing")
        logged = logfile.read_text(encoding="utf-8")
        require("2.11.0-SNAPSHOT" in logged, "use the pinned OTP checkout")
        print("Built", name, flush=True)
        return graph
