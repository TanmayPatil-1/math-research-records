"""Prepare matched station-only requests and a separate, fictional signed-count probe."""
from collections import defaultdict
from itertools import product
from pathlib import Path
import subprocess
from zipfile import ZipFile

from control import local_env
from project import GATE, PLATFORM, check, pack, rows


def synthetic():
    """Minimal three GTFS station tables. Only the 0/1/2 location types are used."""
    points = []
    paths = []
    for group, mode, count, time, length, offset in (
        ("absent", "2", "", "5", "7", True),
        ("up", "2", "19", "5", "7", True),
        ("down", "2", "-19", "5", "7", True),
        ("countOnly", "2", "-19", "", "", False),
        ("timeOnly", "2", "", "5", "", False),
        ("zero", "2", "", "", "", False),
        ("walkway", "1", "", "5", "7", True),
        ("short", "2", "", "", "5", False),
    ):
        for suffix, kind in (("", "1"), ("A", "2"), ("B", "0")):
            points.append(dict(
                stop_id=group + suffix, stop_name="Test " + group, location_type=kind,
                parent_station=group if suffix else "",
                stop_lat="50.00005" if offset and suffix == "B" else "50.00000",
                stop_lon="11.00000", wheelchair_boarding="1", level_id="",
            ))
        paths.append(dict(
            pathway_id=group, from_stop_id=group + "A", to_stop_id=group + "B",
            pathway_mode=mode, is_bidirectional="1", traversal_time=time, length=length,
            stair_count=count, max_slope="", signposted_as="",
        ))
    return pack({"stops": points, "pathways": paths})


def requests(archive, dataset):
    with ZipFile(archive) as z:
        linked = {r[k] for r in rows(z, "pathways") for k in ("from_stop_id", "to_stop_id")}
        groups = defaultdict(lambda: defaultdict(list))
        for stop in rows(z, "stops"):
            if dataset == "regional" and stop["stop_id"] not in linked:
                continue
            if stop["parent_station"]:
                groups[stop["parent_station"]][stop["location_type"] or "0"].append(stop["stop_id"])
    policies = ["native", "omit"]
    if dataset in ("s5", "fixture"):
        policies.extend(["walk", "factor1", "factor1.05", "factor1.06", "factor1.1"])
    for group, members in sorted(groups.items()):
        for gate, stop in product(sorted(members["2"]), sorted(members["0"])):
            for u, v in ((gate, stop), (stop, gate)):
                for policy in policies:
                    yield u, v, policy


def invoke(root, name, source, jdk, cp, mapped=False):
    input_file = root / (name + ".txt")
    output_file = root / (name + ".csv")
    input_file.write_text("".join(",".join(row) + "\n" for row in requests(source, name)), encoding="utf-8")
    cmd = [
        str(jdk / "bin/java"), "-XX:ActiveProcessorCount=1", "-Xmx720m", "-Dfile.encoding=UTF-8",
        "-Djava.io.tmpdir=" + str(root), "-Duser.home=" + str(root),
        "-cp", cp, "PathwayProbe", str(source.resolve()), str(input_file), str(output_file),
        "mapped" if mapped else "direct",
    ]
    with (root / (name + ".log")).open("wb") as log:
        subprocess.run(cmd, cwd=root, env=local_env(root), stdout=log,
                       stderr=subprocess.STDOUT, check=True, timeout=490)
    return output_file.read_bytes()
