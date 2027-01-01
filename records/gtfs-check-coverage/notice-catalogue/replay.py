"""Repeat the attributed-source and runtime checks using local, pinned Java artifacts."""
import argparse
import json
import os
import runpy
import subprocess
import sys
import zipfile
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
PKG = Path("org/mobilitydata/gtfsvalidator")
GENERATED = Path("main/build/generated/sources/annotationProcessor/java/main")
SOURCE = Path("main/src/main/java")
JAR_CONTENT = "9165ac7f01fae9bc2552fb9090bae988841f30100b6b015a12777966960bca80"
EXPECTED = {
    "validators": "3573f05ed78727bd54595c464c809027dd7a4a8aa2346f02466e92631ba22d6b",
    "generated": "2471683e2f69c54a63abd6c44bd6b32582f9e0cdfafedb9c2dc564a91529593b",
    "tests": "ab1aa80a91c26e3b7e425740503d36d8c926ab84b35177b20c219bd73eec535a",
    "container": "2d9237a4fab8046dbde124762bfff151eebebbb8de022f511e8e507e8a50c944",
}
LIBRARIES = {
    "auto-value-annotations-1.11.1.jar": "6c61a11420a5cddf3313888e9d335d5eedfbeb9a8da26591470fbfe61f5bf859",
    "junit-4.13.2.jar": "8e495b634469d64fb8acfa3495a065cbacc8a0fff55ce1e31007be4c16dc57d3",
    "hamcrest-core-1.3.jar": "66fdef91e9739348df7a096aa384a5685f4e875584cce89386a7a47251c4d8e9",
    "truth-1.4.5.jar": "a6409e90fdd6b31f239b0c02065c43b53e1b09c72f2e08c3a86d04fe5910cf4b",
}


def check(ok, message):
    if not ok:
        raise ValueError(message)


def files_digest(pairs):
    h = sha256()
    for name, data in pairs:
        h.update(sha256(data).digest())
        h.update(name.encode("utf-8") + b"\0")
    return h.hexdigest()


def check_jar(path):
    with zipfile.ZipFile(path) as z:
        names = sorted(z.namelist())
        check(len(names) == len(set(names)) == 22382, "Unexpected CLI archive members")
        digest = files_digest((name, z.read(name)) for name in names)
        check(digest == JAR_CONTENT, f"CLI content hash mismatch {digest}")


def check_tree(name, base, files):
    digest = files_digest((p.relative_to(base).as_posix(), p.read_bytes()) for p in sorted(files))
    check(digest == EXPECTED[name], f"{name} source hash mismatch {digest}")


def auxiliary(root, filename):
    for path in sorted(root.rglob(filename)):
        if sha256(path.read_bytes()).hexdigest() == LIBRARIES[filename]:
            return path
    raise ValueError(f"No pinned {filename} in {root}")


classify = runpy.run_path(str(HERE / "lookup.py"))["classify"]


def capture(directory, stderr):
    system = json.loads((directory / "system_errors.json").read_text(encoding="utf-8"))
    check(system == {"notices": []}, f"System errors for {directory}")
    report = json.loads((directory / "report.json").read_text(encoding="utf-8"))
    summary = report["summary"]
    check(summary["threads"] == 1 and summary["dateForValidation"] == "2026-01-15", directory)
    check(summary["validatorVersion"] == "9.0.1-integration-SNAPSHOT", directory)
    canonical = lambda row: json.dumps(row, sort_keys=True)
    for obj in report["notices"]:
        obj["sampleNotices"].sort(key=canonical)
    return {"notices": sorted(report["notices"], key=canonical), **classify(stderr)}


def replay(args):
    src = args.root.resolve()
    generated = (args.generated_root or src).resolve() / GENERATED / PKG / "validator"
    authored = src / SOURCE / PKG / "validator"
    container = src / "core/src/main/java" / PKG / "notice/NoticeContainer.java"
    test_root = src / "main/src/test/java" / PKG
    tests = sorted((test_root / "validator").glob("*ValidatorTest.java"))
    sources = tests + [test_root / "util/CalendarUtilTest.java"]
    jar = args.jar.resolve()
    libraries = [auxiliary(args.libraries.resolve(), name) for name in LIBRARIES]
    check_jar(jar)
    check_tree("validators", authored, authored.rglob("*.java"))
    check_tree("generated", generated, generated.rglob("*.java"))
    check_tree("tests", test_root, sources)
    check(sha256(container.read_bytes()).hexdigest() == EXPECTED["container"], "Wrong NoticeContainer")
    out = args.out.resolve()
    out.mkdir(parents=True)
    tools = out / "tools"
    runtime = out / "runtime"
    evidence = out / "evidence"
    for path in [tools, runtime, evidence]:
        path.mkdir()

    java = ["java", "-XX:ActiveProcessorCount=1", "-XX:TieredStopAtLevel=1", "-Xmx640m",
            "-Duser.language=en", "-Duser.timezone=UTC", "-Djava.io.tmpdir=" + str(out)]
    javac = ["javac", "-J-XX:ActiveProcessorCount=1", "-J-XX:TieredStopAtLevel=1",
             "-proc:none", "--release", "17", "-encoding", "UTF-8"]

    def run(name, command):
        print(f"Running {name}", flush=True)
        result = subprocess.run(command, capture_output=True, cwd=out, timeout=180)
        (out / (name + ".stdout")).write_bytes(result.stdout)
        (out / (name + ".stderr")).write_bytes(result.stderr)
        check(result.returncode == 0, f"{name} failed, see logs in {out}")
        return result.stdout.decode("utf-8"), result.stderr.decode("utf-8")

    cp = lambda paths: os.pathsep.join(str(path) for path in paths)
    plain = cp([tools, jar, libraries[0]])
    run("javac_inventory", javac + ["-cp", plain, "-d", tools, HERE / "NoticeInventory.java"])
    run("inventory", java + ["-cp", plain, "NoticeInventory", authored, generated, evidence])

    # Only this new file is changed, never the checkout or the CLI archive.
    instrumented = out / "NoticeContainer.java"
    text = container.read_text(encoding="utf-8")
    marker = "      ValidationNotice notice, SeverityLevel severityLevel) {"
    check(text.count(marker) == 1, "Unexpected notice insertion point")
    insertion = "\n    audit.Probe.observe(notice, severityLevel.name());"
    instrumented.write_text(text.replace(marker, marker + insertion), encoding="utf-8")
    watched = cp([runtime, jar, *libraries[1:]])
    run("javac_tests", javac + ["-cp", watched, "-d", runtime, instrumented,
                               HERE / "Probe.java", *sources])
    class_names = ["org.mobilitydata.gtfsvalidator.validator." + p.stem for p in tests]
    probe = java + ["-cp", watched, "audit.Probe"]
    logs = {}
    stdout, _ = run("junit", probe + [evidence / "junit.tsv", *class_names])
    logs["junit"] = stdout.splitlines()
    (evidence / "junit-tests.txt").write_text("\n".join(class_names) + "\n", encoding="utf-8")
    reports = {}
    for name in ["all", "baseline", "parse_error", "absent"]:
        feed = HERE / "fixtures" / (name + ".zip")
        common = ["-svu", "-c", "US", "-t", "1", "-d", "2026-01-15", "-i", feed, "-o"]
        ordinary, observed = out / ("base_" + name), out / ("observed_" + name)
        ordinary.mkdir()
        observed.mkdir()
        _, base_err = run("cli_" + name, java + ["-jar", jar, *common, ordinary])
        stdout, obs_err = run("probe_" + name, probe + [
            evidence / (name + ".tsv"), "--feed", name, *common, observed])
        logs[name] = stdout.splitlines()
        base = capture(ordinary, base_err)
        seen = capture(observed, obs_err)
        check(base == seen, f"Probe changed CLI diagnostics or notices for {name}")
        reports[name] = {
            "input_sha256": sha256(feed.read_bytes()).hexdigest(),
            "plain": base,
            "instrumented": seen,
        }

    for name, data in [("logs", logs), ("reports", reports)]:
        (evidence / (name + ".json")).write_text(
            json.dumps(data, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print("Comparing fresh evidence against the archived run.", flush=True)
    subprocess.run([sys.executable, "-IB", HERE / "verify.py", "--replay", evidence], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", required=True, type=Path, help="Pinned source directory")
    parser.add_argument("--generated-root", type=Path, help="Build tree, defaults to --root")
    parser.add_argument("--jar", required=True, type=Path, help="Pinned CLI shadow JAR")
    parser.add_argument("--libraries", required=True, type=Path, help="JAR directory or Gradle cache")
    parser.add_argument("--out", required=True, type=Path, help="New scratch directory")
    replay(parser.parse_args())
