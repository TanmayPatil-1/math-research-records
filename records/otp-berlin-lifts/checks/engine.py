"""Local JDK / CLI helpers shared by the two live checks. Never downloads the sources."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

DIR = Path(__file__).resolve().parent
ROOT = DIR.parent
FIX = ROOT / "fixture"
MAIN = "org.opentripplanner.standalone.OTPMain"
PROBE = "org.opentripplanner.transit.transfer.regular.internal.Matrix"


def require(value, why):
    if not value:
        raise ValueError(why)


def arguments(description):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--before-cp", required=True)
    parser.add_argument("--after-cp", required=True)
    parser.add_argument("--java", type=Path, required=True)
    parser.add_argument(
        "--out", type=Path, required=True, help="a new working directory"
    )
    args = parser.parse_args()
    java = args.java.resolve(strict=True)
    require((java.parent / "javac").is_file(), "use Java from a complete JDK 25")
    args.out = args.out.resolve()
    require(
        not args.out.is_relative_to(ROOT), "choose a new directory outside the package"
    )
    require(args.before_cp != args.after_cp, "two distinct classpaths required")
    for cp in [args.before_cp, args.after_cp]:
        for p in cp.split(os.pathsep):
            require(
                Path(p).is_absolute() and Path(p).exists(),
                "each entry must be an absolute local path",
            )
    args.out.mkdir(parents=True)
    return [
        Runtime(java, args.before_cp, args.out / "before"),
        Runtime(java, args.after_cp, args.out / "after"),
    ]


class Runtime:
    def __init__(self, java, cp, path):
        self.java = java
        self.cp = cp
        self.path = path
        path.mkdir()
        self.env = {
            k: v
            for k, v in os.environ.items()
            if k in ("PATH", "LANG", "LC_ALL", "SystemRoot")
        }
        self.env.update(
            TZ="UTC",
            HOME=str(path),
            TMPDIR=str(path),
            JAVA_HOME=str(java.parent.parent),
        )

    def command(self, *args, probe=False):
        cp = str(self.path / "classes") + os.pathsep + self.cp if probe else self.cp
        return [
            str(self.java),
            "-XX:ActiveProcessorCount=1",
            "-Xmx1200m",
            "-Xms32m",
            f"-Duser.home={self.path}",
            f"-Djava.io.tmpdir={self.path}",
            "-Djava.net.preferIPv4Stack=true",
            "-Dfile.encoding=UTF-8",
            "-Duser.language=en",
            "-Duser.country=US",
            "-cp",
            cp,
            PROBE if probe else MAIN,
            *map(str, args),
        ]

    def run(self, command, filename):
        with (self.path / filename).open("xb") as output:
            subprocess.run(
                command,
                cwd=self.path,
                env=self.env,
                check=True,
                timeout=360,
                stdin=subprocess.DEVNULL,
                stdout=output,
                stderr=subprocess.STDOUT,
            )
        return (self.path / filename).read_text(encoding="utf-8", errors="replace")

    def build(self, feed, *, updater=None):
        graph = self.path / "graph"
        graph.mkdir()
        for src, dest in [
            (feed + ".gtfs.zip", "trial.gtfs.zip"),
            ("berlin.osm.pbf", "station.osm.pbf"),
            ("build-config.json", "build-config.json"),
        ]:
            shutil.copyfile(FIX / src, graph / dest)
        config = json.loads((FIX / "router-config.json").read_bytes())
        if updater is not None:
            config["updaters"] = [updater]
        (graph / "router-config.json").write_text(
            json.dumps(config, indent=2) + "\n", encoding="utf-8"
        )
        log = self.run(self.command("--build", "--save", graph), "build.log")
        require((graph / "graph.obj").is_file(), "no generated graph")

        def integers(pattern):
            matches = re.findall(pattern, log)
            require(len(matches) == 1, pattern)
            values = matches[0] if isinstance(matches[0], tuple) else [matches[0]]
            return [int(v.replace(",", "")) for v in values]

        extra, templates = integers(
            r"Transfer alternatives: ([0-9,]+) extra searches, ([0-9,]+) paths stored"
        )
        vertices, edges = integers(r"Graph built\. +\|V\|=([0-9,]+) +\|E\|=([0-9,]+)")
        (matched,) = integers(r"Found ([0-9,]+) OSM references which match a stop")
        stops, patterns = integers(
            r"Transit built\. +\|Stops\|=([0-9,]+) +\|Patterns\|=([0-9,]+)"
        )
        require(
            "exceeded 8 distinct facility ids" not in log
            and "more than 8 closable" not in log,
            "cap reached",
        )
        stats = dict(
            vertices=vertices,
            edges=edges,
            stops=stops,
            patterns=patterns,
            matches=matched,
            searches=extra,
            templates=templates,
        )
        print(self.path.name, stats, flush=True)
        (self.path / "build.json").write_text(
            json.dumps(stats, sort_keys=True, indent=2) + "\n"
        )
        return graph

    def inspect(self, graph):
        javac = self.java.parent / "javac"
        self.run(
            [
                str(javac),
                "-J-XX:ActiveProcessorCount=1",
                "-J-Xmx512m",
                "-proc:none",
                "-encoding",
                "UTF-8",
                "-cp",
                self.cp,
                "-d",
                str(self.path / "classes"),
                str(DIR / "Matrix.java"),
            ],
            "compile.log",
        )
        text = self.run(
            self.command(
                graph / "graph.obj", FIX / "platforms.tsv", self.path, probe=True
            ),
            "matrix.log",
        )
        require(
            text.count("checked=46592") == 2,
            "expected 14 x 13 x 256 comparisons per profile",
        )
        print(self.path.name, "93,184 transfer comparisons saved", flush=True)


if __name__ == "__main__":
    for runtime in arguments(__doc__):
        runtime.inspect(runtime.build("platforms"))
