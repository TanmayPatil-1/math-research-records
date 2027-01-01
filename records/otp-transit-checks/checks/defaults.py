"""Verify the wheelchair guide examples, router preferences and station link costs."""

import argparse
from hashlib import sha256
import json
import math
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "checks"))
from sources import outputs  # noqa: E402

GUIDE = "doc/user/Accessibility.md"
CONFIG = ROOT / "evidence/config"
PROBE = ROOT / "checks/Defaults.java"
ENTITIES = ("stop", "trip", "elevator")
HEADER = [
    "input",
    "stairsReluctance",
    "inaccessibleStreetReluctance",
    *(
        f"{kind}.{field}"
        for kind in ENTITIES
        for field in ("strict", "unknown", "inaccessible")
    ),
    "timeMs",
    "weight",
    "slope1",
    "slope2",
]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def cases():
    """The six file inputs, specified independently of the two Markdown examples."""

    def router(options):
        return {"routingDefaults": {"wheelchairAccessibility": options}}

    def toggle(strict):
        return router(
            {
                key: {"onlyConsiderAccessible": strict}
                for key in ("trip", "elevator", "stop")
            }
        )

    costs = {
        "onlyConsiderAccessible": False,
        "unknownCost": 600,
        "inaccessibleCost": 3600,
    }
    example = {
        "trip": costs,
        "stop": costs,
        "elevator": {"onlyConsiderAccessible": False},
    }
    manual = router(
        {
            **example,
            "inaccessibleStreetReluctance": 25,
            "maxSlope": 0.08333,
            "slopeExceededReluctance": 1,
            "stairsReluctance": 25,
        }
    )
    manual["updaters"] = []
    return {
        "costs.json": toggle(False),
        "empty.json": {},
        "manual.json": manual,
        "revised.json": router(example),
        "specified.json": router(
            {
                "trip": {"unknownCost": 160},
                "stop": {"inaccessibleCost": 840},
                "elevator": {"unknownCost": 23},
            }
        ),
        "strict.json": toggle(True),
    }


def sample(doc):
    # The page also contains two examples for transfer building in a later section.
    heading = b"\n## Configuration\n"
    require(doc.count(heading) == 1, "missing or repeated Configuration section")
    section = doc.split(heading)[1].split(b"\n## ", 1)[0]
    require(section.count(b"```json\n") == 1, "expected one router example")
    data, fence, _ = section.split(b"```json\n")[1].partition(b"```\n")
    require(fence and data.endswith(b"\n"), "incomplete router example")
    return data


def check_inputs():
    expected = cases()
    require(
        {f.name for f in CONFIG.glob("*.json")} == set(expected), "configuration list"
    )
    for name, obj in expected.items():
        raw = (json.dumps(obj, indent=2) + "\n").encode()
        require((CONFIG / name).read_bytes() == raw, f"unexpected input in {name}")

    # A different positive count can yield the same weight. Pin the actual probe too.
    require(
        sha256(PROBE.read_bytes()).hexdigest()
        == "d51b759774bebe317df7ba73b331e56cd31c68e1af7440811c8234c2709c1560",
        "unexpected station link probe",
    )
    with ZipFile(ROOT / "patches/base.zip") as archive:
        original = archive.read(GUIDE)
    require(
        sha256(original).hexdigest()
        == "98cff2e939d3a315b24c4ed8178d329fad5cb2228928adf3c54921c020b7bd39",
        "unexpected upstream guide",
    )
    revised = outputs()[GUIDE]
    for doc, name in ((original, "manual.json"), (revised, "revised.json")):
        require(
            sample(doc) == (CONFIG / name).read_bytes(), f"guide differs from {name}"
        )


def status(kind, options):
    """Model the switch from strict filtering to costs for one entity type."""
    supplied = "unknownCost" in options or "inaccessibleCost" in options
    strict = options.get("onlyConsiderAccessible", kind != "elevator" and not supplied)
    if strict:
        require(not supplied, f"contradictory costs for strict {kind}")
        return ["true", "-", "-"]
    unknown = options.get("unknownCost", 20 if kind == "elevator" else 600)
    return ["false", str(unknown), str(options.get("inaccessibleCost", 3600))]


def expected_row(name, config):
    prefs = config.get("routingDefaults", {}).get("wheelchairAccessibility", {})
    stairs = float(prefs.get("stairsReluctance", 100))
    street = float(prefs.get("inaccessibleStreetReluctance", 25))
    result = [name, str(stairs), str(street)]
    for kind in ENTITIES:
        result.extend(status(kind, prefs.get(kind, {})))
    # The 19-step link has explicit time, inaccessible status and zero slope.
    seconds = 5
    base = seconds * 2  # wheelchair reluctance
    result.extend([str(seconds * 1000), str(base * street * stairs)])
    # Two other links are accessible, stair-free and above the threshold.
    factor = prefs.get("slopeExceededReluctance", 1)
    result.extend(base * (1 + points * factor) for points in (1, 2))
    return result


def check_table(raw, label):
    lines = raw.decode("utf-8").splitlines()
    inputs = {"default": {}, **cases()}
    require(len(lines) == len(inputs) + 1, f"{label} expected seven data rows")
    require(lines[0].split("\t") == HEADER, f"{label} header")
    for line, (name, config) in zip(lines[1:], inputs.items(), strict=True):
        fields = line.split("\t")
        require(len(fields) == len(HEADER), f"{label} {name} column count")
        expected = expected_row(name, config)
        for key, actual, target in zip(HEADER, fields, expected, strict=True):
            if key in ("slope1", "slope2"):
                ok = math.isclose(float(actual), target, rel_tol=0, abs_tol=1e-9)
            else:
                ok = actual == target
            require(ok, f"{label} {name} {key} expected {target!r}, got {actual!r}")


def verify():
    check_inputs()
    check_table((ROOT / "evidence/defaults.tsv").read_bytes(), "saved")
    print("Both guide examples, seven preference profiles and 21 link costs agree.")


def run_java(jdk, classpath_file):
    """Compile only the bundled probe, using a trusted local production classpath."""
    cp = classpath_file.read_text(encoding="utf-8").strip()
    for entry in cp.split(os.pathsep):
        p = Path(entry)
        require(
            p.is_absolute() and p.exists() and "test-classes" not in p.parts,
            "use absolute production classpath entries that exist",
        )
    java = jdk.resolve() / "bin"
    with TemporaryDirectory(prefix="otp-defaults-") as scratch:
        work = Path(scratch).resolve()
        report = work / "defaults.tsv"
        flags = [
            "-Xmx256m",
            "-XX:ActiveProcessorCount=1",
            "-Dfile.encoding=UTF-8",
            f"-Djava.io.tmpdir={work}",
            f"-Duser.home={work}",
        ]
        env = {
            "HOME": scratch,
            "TMPDIR": scratch,
            "PATH": os.defpath,
            "TZ": "UTC",
            "LC_ALL": "C",
        }
        commands = [
            [
                java / "javac",
                *("-J" + flag for flag in flags),
                "-proc:none",
                "-encoding",
                "UTF-8",
                "-cp",
                cp,
                "-d",
                work,
                PROBE,
            ],
            [
                java / "java",
                *flags,
                "-cp",
                str(work) + os.pathsep + cp,
                "Defaults",
                report,
                *(CONFIG / name for name in cases()),
            ],
        ]
        for command in commands:
            proc = subprocess.run(
                command,
                cwd=work,
                env=env,
                timeout=120,
                stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            if proc.returncode:
                detail = proc.stdout[-3000:].decode("utf-8", errors="replace")
                raise ValueError(
                    f"{command[0].name} exited {proc.returncode}\n{detail}"
                )
        check_table(report.read_bytes(), "fresh")
    print("The fresh RouterConfig and PathwayEdge results also agree.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jdk", type=Path, help="trusted JDK 25 home")
    parser.add_argument(
        "--classpath-file", type=Path, help="expanded OTP production classpath"
    )
    args = parser.parse_args()
    if bool(args.jdk) != bool(args.classpath_file):
        parser.error("supply --jdk and --classpath-file together")
    try:
        verify()
        if args.jdk:
            run_java(args.jdk, args.classpath_file)
    except (ValueError, OSError, subprocess.SubprocessError) as exc:
        parser.exit(1, f"Verification failed. {exc}\n")


if __name__ == "__main__":
    main()
