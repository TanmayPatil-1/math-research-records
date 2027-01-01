"""Apply the two alternative source diffs in isolation and optionally build the real application."""

import json
import os
from pathlib import Path
from subprocess import PIPE, STDOUT, run
import tarfile
from xml.etree import ElementTree as ET
from zipfile import ZipFile

from local import local_results
from prepare import DATA, PACKET, check, digest
from reports import ADJACENT, FEEDS, FOCUS, TEST, VALIDATOR, encoded, focus, reactor, validator

META = json.loads((DATA / "upstream.json").read_bytes())
PROD, UNIT = sorted(META["paths"])
PATCHES = {"after": "upstream.patch", "experimental": "experimental-timing.patch"}
EVIDENCE = PACKET / "evidence"


def git(directory, *args):
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    proc = run(
        ["git", "-c", "core.autocrlf=false", *args],
        cwd=directory,
        env=env,
        check=True,
        stdout=PIPE,
    )
    return proc.stdout.decode().strip()


def check_blobs(source, target, test_only=False):
    for name, values in META["paths"].items():
        phase = "before" if test_only and name == PROD else target
        check(git(source, "hash-object", "--no-filters", name) == values[phase], name)


def apply(source, target, filename):
    diff = PACKET / "patches" / PATCHES[target]
    args = ["--whitespace=error-all", "--include=" + filename, str(diff)]
    git(source, "apply", "--check", *args)
    git(source, "apply", *args)
    check_blobs(source, target, test_only=filename == UNIT)


def patches(folder):
    # The two changes start from identical upstream bytes. They must never be stacked.
    with ZipFile(DATA / "upstream-sources.zip") as archive:
        check(sorted(archive.namelist()) == [PROD, UNIT], "upstream source inventory")
        for target, patch in PATCHES.items():
            root = folder / ("check-" + target)
            root.mkdir()
            git(root, "init", "-q", "--object-format=sha1")
            for name in (PROD, UNIT):
                destination = root / name
                destination.parent.mkdir(parents=True)
                destination.write_bytes(archive.read(name))
            git(root, "add", "-f", ".")
            check_blobs(root, "before")
            diff = PACKET / "patches" / patch
            git(root, "apply", "--check", str(diff))
            apply(root, target, UNIT)
            apply(root, target, PROD)
            git(root, "diff", "--check")
            check(git(root, "diff", "--name-only").splitlines() == [PROD, UNIT], patch)
            git(root, "apply", "-R", str(diff))
            check_blobs(root, "before")
            git(root, "diff", "--exit-code")
            check(not git(root, "ls-files", "--others"), "unexpected new files")


def checkout(input_path, folder):
    folder.mkdir()
    if input_path.is_dir():
        archive = folder.parent / "local-source.tar"
        git(
            input_path,
            "archive",
            "--prefix=otp/",
            "--output=" + str(archive),
            META["commit"],
        )
    else:
        archive = input_path
        check(digest(archive.read_bytes())["sha256"] == META["archive_sha256"], "tarball hash")
    with tarfile.open(archive) as tar:
        check(tar.pax_headers.get("comment") == META["commit"], "archive commit")
        tar.extractall(folder, filter="data")
    roots = list(folder.iterdir())
    check(len(roots) == 1 and (roots[0] / "pom.xml").is_file(), "source root")
    source = roots[0]
    git(source, "init", "-q", "--object-format=sha1")
    git(source, "add", "-f", ".")
    check(git(source, "write-tree") == META["tree"], "full source tree mismatch")
    git(
        source, "-c", "user.name=Local OTP replay", "-c", "user.email=local@example.invalid",
        "-c", "commit.gpgSign=false", "commit", "-qm", "Source archive " + META["commit"],
    )
    check_blobs(source, "before")
    return source


def java(command):
    if "JAVA_HOME" in os.environ:
        return str(Path(os.environ["JAVA_HOME"]) / "bin" / command)
    return command


def execute(command, cwd, log, expected=0):
    with log.open("wb") as stream:
        status = run(command, cwd=cwd, stdout=stream, stderr=STDOUT).returncode
    if status != expected:
        tail = log.read_text(errors="replace").splitlines()[-45:]
        raise RuntimeError("\n".join(tail) + f"\nexit {status}, expected {expected}")


def surefire_report(source):
    return source / "application/target/surefire-reports" / ("TEST-" + TEST + ".xml")


def station_run(source, root, inputs, phase, local, include_mapped=False):
    root.mkdir()
    xml = ET.parse(surefire_report(source))
    classpath = xml.find('.//property[@name="java.class.path"]').attrib["value"]
    entries = set(classpath.split(os.pathsep))
    check(str(source / "application/target/classes") in entries, "local application classes")
    check(str(source / "street/target/classes") in entries, "local street classes")
    check(not any("otp-shaded" in item for item in entries), "unexpected release bundle")
    api = run(
        [java("javap"), "-J-Xmx128m", "-public", "-s", "-cp", classpath, TEST.removesuffix("Test")],
        check=True,
        stdout=PIPE,
    ).stdout
    check(api == (EVIDENCE / "public-api.txt").read_bytes(), "changed public signatures")
    execute(
        [
            java("javac"), "-J-Xmx384m", "-proc:none", "-encoding", "UTF-8",
            "-cp", classpath, "-d", str(root),
            str(PACKET / "proof/StationReplay.java"),
            str(PACKET / "proof/GraphQLReplay.java"),
        ],
        root,
        root / "compile.log",
    )

    def replay(folder, destination, mapped):
        destination.mkdir(exist_ok=True)
        command = [
            java("java"), "-Xmx512m", "-Dfile.encoding=UTF-8",
            "-cp", str(root) + os.pathsep + classpath,
            "StationReplay", str(folder), str(destination),
        ]
        if mapped:
            command.append("--mapped")
        execute(command, root, destination / "station.log")

    for profile in ("", "mapped") if include_mapped else ("",):
        destination = root / profile
        replay(inputs, destination, bool(profile))
        if local is not None:
            folder, results = local
            work = destination / "local"
            replay(folder, work, bool(profile))
            output = results / profile
            output.mkdir(exist_ok=True)
            local_results(work, output, phase)
        for name in ("hops.csv", "routes.csv", "costs.csv", "api.csv"):
            expected = (EVIDENCE / profile / (phase + "_" + name)).read_bytes()
            check(
                (destination / name).read_bytes() == expected,
                f"trace mismatch {phase} {profile} {name}",
            )
        print(f"  {phase} {profile or 'direct'} matched all four traces", flush=True)


def maven(source, root, args, name, selector, expected=0):
    command = [
        "mvn", "-B", "-ntp", "-Dstyle.color=never", "-pl", "application", "-am",
        "-Dplugin.frontend.skip=true", "-Dsurefire.failIfNoSpecifiedTests=false",
        "-PprettierSkip" if selector == ADJACENT else "-PprettierSkip,checkstyleSkip",
    ]
    if args.offline:
        command.append("-o")
    if selector:
        command.append("-Dtest=" + selector)
    command.append("test")
    print(f"Running Maven {name}", flush=True)
    execute(command, source, root / (name + ".log"), expected)


def build(args, root, inputs, target, local):
    root.mkdir()
    source = checkout(args.source, root / "tree")
    expected = json.loads((EVIDENCE / "focus.json").read_bytes())[target]
    for kind, filename, status in (("test_only", UNIT, 1), ("fixed", PROD, 0)):
        apply(source, target, filename)
        report = surefire_report(source)
        report.unlink(missing_ok=True)
        maven(source, root, args, target + "-" + kind, FOCUS, status)
        result = focus(report)
        check(result == expected[kind], "unexpected JUnit result " + target + " " + kind)
        print("  five tests,", result["counts"]["failures"], "failures as expected", flush=True)
        stage = "before" if kind == "test_only" else target
        station_run(source, root / stage, inputs, stage, local, args.mapped)
    git(source, "diff", "--check")
    if args.adjacent:
        maven(source, root, args, target + "-adjacent", ADJACENT)
        check(reactor(source) == (EVIDENCE / "adjacent.csv").read_bytes(), "adjacent suites")
        print("  adjacent suites matched", flush=True)
    if args.single_fork_reactor and target == "after":
        # The pinned POM sets a literal three forks. Only this temporary copy is changed.
        pom = source / "pom.xml"
        original = pom.read_bytes()
        old, new = b"<forkCount>3</forkCount>", b"<forkCount>1</forkCount>"
        check(original.count(old) == 1, "expected Surefire fork count")
        pom.write_bytes(original.replace(old, new))
        try:
            maven(source, root, args, "single-fork-reactor", None)
            check(reactor(source) == (EVIDENCE / "reactor.csv").read_bytes(), "reactor results")
            print("  full application reactor matched", flush=True)
        finally:
            pom.write_bytes(original)


def validate(args, root):
    check(digest(args.validator.read_bytes())["sha256"] == VALIDATOR, "validator JAR digest")
    summaries = {}
    for feed in FEEDS:
        destination = root / ("validator-" + feed)
        src = PACKET / (feed + ".zip")
        execute(
            [
                java("java"), "-XX:ActiveProcessorCount=1", "-Xmx384m", "-jar",
                str(args.validator), "-svu", "-c", "US", "-d", "2027-01-01",
                "-i", str(src), "-o", str(destination),
            ],
            root,
            root / ("validator-" + feed + ".log"),
        )
        summaries[feed] = validator(destination, src)
    check(encoded(summaries) == (EVIDENCE / "validator.json").read_bytes(), "validator notices")
    print("Validator matched all five synthetic feeds", flush=True)
