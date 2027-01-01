"""Run a baseline or candidate CLI on synthetic schedules in both modes."""

import argparse
import hashlib
import subprocess
from pathlib import Path

BASE = Path(__file__).resolve().parent
DATE = "2026-12-31"
KEY = "skippedNoticeCodesByValidator"
NAMES = ("baseline", "candidate")


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def execute(variant, jar, out):
    out = out.resolve() / variant
    out.mkdir(parents=True)
    (out / "jar.sha256").write_text(digest(jar) + "\n")
    for feed in sorted((BASE / "fixtures").glob("*.zip")):
        dest = out / feed.stem
        dest.mkdir()
        cmd = [
            "java",
            "-XX:ActiveProcessorCount=1",
            "-Xmx448m",
            "-XX:TieredStopAtLevel=1",
            "-Duser.language=en",
            "-Djava.io.tmpdir=" + str(dest),
            "-jar",
            str(jar.resolve()),
            "-svu",
            "-c",
            "US",
            "-d",
            DATE,
            "-i",
            str(feed),
        ]
        for mode, args in [("file", ["-o", str(dest)]), ("stdout", ["--stdout"])]:
            with (
                (dest / (mode + ".out")).open("wb") as so,
                (dest / (mode + ".err")).open("wb") as se,
            ):
                subprocess.run(
                    cmd + args, stdout=so, stderr=se, check=True, timeout=90, cwd=dest
                )
        print(variant, feed.name, "ran file and stdout modes", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("variant", choices=NAMES)
    parser.add_argument("--jar", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    opts = parser.parse_args()
    execute(opts.variant, opts.jar, opts.out)
