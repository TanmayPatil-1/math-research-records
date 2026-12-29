"""Replay both versions using the test classpath from a local Maven run. JDK 25."""
import argparse
from pathlib import Path
import os
import subprocess
import tempfile
import xml.etree.ElementTree as ET

BASE = "241312b28b89f7107ad73fe196d0404cc1e6fde1"
SOURCE = "AvoinDataUpdater/src/main/java/fi/livi/rata/avoindata/updater/service/gtfs/realtime/FeedMessageService.java"
HERE = Path(__file__).resolve().parent


def run():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("checkout", type=Path, help="Trusted digitraffic-rail checkout with compiled tests")
    args = arg.parse_args()
    root = args.checkout.resolve()
    report, = (root / "AvoinDataUpdater/target/surefire-reports").glob("TEST-*FeedMessageServicePlatformTest.xml")
    cp = ET.parse(report).find(".//property[@name='java.class.path']").attrib["value"]
    if "AvoinDataUpdater" not in cp:
        raise ValueError("Missing class path. First run the Maven tests at this location.")
    source = subprocess.check_output(["git", "show", BASE + ":" + SOURCE], cwd=root)
    with tempfile.TemporaryDirectory(dir=root / "AvoinDataUpdater/target") as tmp:
        dest = Path(tmp)
        original = dest / "FeedMessageService.java"
        original.write_bytes(source)
        if original.read_bytes() == (root / SOURCE).read_bytes():
            raise ValueError("Apply the production patch before running this comparison")
        controls = []
        for version, file in [("before", original), ("after", root/SOURCE)]:
            classes = dest / version
            classes.mkdir()
            subprocess.run(["javac", "-proc:none", "-cp", cp, "-d", classes, file,
                            HERE/"PlatformMatrix.java"], check=True, cwd=root)
            proc = subprocess.run(["java", "-Xmx768m", "-XX:ActiveProcessorCount=2",
                                   "-cp", str(classes)+os.pathsep+cp, "PlatformMatrix"],
                                  cwd=root, capture_output=True, text=True)
            matches = [line for line in proc.stdout.splitlines() if line.startswith("cases=")]
            if len(matches) != 1 or (version == "before" and (proc.returncode == 0 or "Platform matrix failed" not in proc.stderr)) or (version == "after" and proc.returncode):
                raise RuntimeError(f"{version}: {matches} {proc.stderr[-850:]}")
            control, = [line for line in proc.stdout.splitlines() if line.startswith("ordinary_sha256=")]
            controls.append(control)
            print(version, matches[0], flush=True)
        if len(set(controls)) != 1:
            raise ValueError("Different ordinary stop updates")
        print("PASS identical control rows", controls[0])


if __name__ == "__main__":
    run()
