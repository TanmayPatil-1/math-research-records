"""Run the pinned local field schedules through one build. No downloads."""

import argparse
import csv
import hashlib
import json
import re
import runpy
import subprocess
import tempfile
from pathlib import Path

BASE = Path(__file__).resolve().parent
common = runpy.run_path(str(BASE / "exercise.py"))
DATE, KEY, require, digest = [common[k] for k in ("DATE", "KEY", "require", "digest")]
v = runpy.run_path(str(BASE / "verify.py"))
PARTIAL = v["PARTIAL"]


def log_skips(stderr):
    label = "Some validators were skipped because the GTFS files they rely on could not be parsed"
    section = stderr.split(
        "Validators that were skipped because the data used by the validator is absent.",
        1,
    )[0]
    skipped, _, partial = section.partition("Validators that ran on some rows:")

    def names(block):
        hits = re.findall(r"^   (\w+Validator)(?=$|Single-|Multi-)", block, re.M)
        require(len(hits) == len(set(hits)), "duplicate validators")
        return sorted(hits)

    return names(skipped.partition(label)[2]), names(partial)


def sources():
    merged = {}
    for cohort, expected in [("zone", 78), ("group", 15)]:
        with (BASE / "evidence" / (cohort + "-sources.csv")).open(
            encoding="utf-8", newline=""
        ) as f:
            records = list(csv.DictReader(f))
        require(len(records) == len({r["id"] for r in records}) == expected, cohort)
        for r in records:
            name = r["id"]
            require(re.fullmatch(r"[\w.-]+", name), name)
            key = r["country"], r["sha256"]
            require(merged.setdefault(name, key) == key, "cohort mismatch for " + name)
    require(
        len(merged) == len({k[1] for k in merged.values()}) == 87, "duplicate feeds"
    )
    return dict(sorted(merged.items()))


def canonical(value):
    return json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":"))


def one(jar, source, country, variant):
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        command = [
            "java",
            "-XX:ActiveProcessorCount=1",
            "-Xmx896m",
            "-XX:TieredStopAtLevel=1",
            "-Duser.language=en",
            "-Djava.io.tmpdir=" + str(d),
            "-jar",
            str(jar),
            "-svu",
            "-c",
            country,
            "-d",
            DATE,
            "-i",
            str(source.resolve()),
            "-o",
            str(d),
        ]
        with (d / "stderr").open("wb") as log:
            subprocess.run(
                command,
                stdout=subprocess.DEVNULL,
                stderr=log,
                cwd=d,
                check=True,
                timeout=300,
            )
        stderr = (d / "stderr").read_text(encoding="utf-8")
        report = json.loads((d / "report.json").read_bytes())
        errors = json.loads((d / "system_errors.json").read_bytes())
        s = report["summary"]
        require(
            (s["countryCode"], s["dateForValidation"], s["threads"])
            == (country, DATE, 1),
            source,
        )
        require(errors == {"notices": []}, "System error in " + source.name)
        locations = re.findall(
            r"^locations\.geojson\t([A-Z0-9_]+)\s*$", stderr, re.MULTILINE
        )
        notices = report["notices"]
        # The report may sample a large notice set. Compare counts separately.
        sample_hash = hashlib.sha256(
            canonical(sorted([canonical(n) for n in notices])).encode()
        ).hexdigest()
        result = {
            "locations": locations,
            "version": s["validatorVersion"],
            "skipped_in_log": log_skips(stderr)[0],
            "partial_in_log": log_skips(stderr)[1],
            "counts": sorted(
                [[n["code"], n["severity"], n["totalNotices"]] for n in notices]
            ),
            "notices_sha256": sample_hash,
        }
        require(s["validatorVersion"] == v["ARMS"][variant], "Unexpected version")
        groups = [{}, {}]
        if variant == "candidate":
            lookup = v["pairs"]()
            groups = [{k: lookup[k] for k in names} for names in log_skips(stderr)]
        for k, expected in zip((KEY, PARTIAL), groups):
            require(
                (k in report) == bool(expected) and report.get(k, {}) == expected,
                "incorrect CLI map " + source.name,
            )
            if expected:
                result[k] = expected
        v["check_html"](
            (d / "report.html").read_text(encoding="utf-8"), groups, source.name
        )
        return result


def run(variant, jar, out, folders):
    jar = jar.resolve()
    out.mkdir(parents=True, exist_ok=True)
    stamp = out / (variant + ".sha256")
    if stamp.exists():
        require(stamp.read_text().strip() == digest(jar), "Build changed during run")
    else:
        stamp.write_text(digest(jar) + "\n")
    for name, (country, sha) in sources().items():
        path = next(
            (
                folder / (name + ".zip")
                for folder in folders
                if (folder / (name + ".zip")).is_file()
            ),
            None,
        )
        require(
            path is not None and digest(path) == sha,
            "Missing or mismatched input " + name,
        )
        dst = out / (variant + "-" + name + ".json")
        if dst.exists():
            continue
        row = one(jar, path, country, variant)
        tmp = dst.with_suffix(".tmp")
        tmp.write_text(canonical(row) + "\n", encoding="utf-8")
        tmp.replace(dst)
        print(
            variant,
            name,
            row["locations"],
            len(row["skipped_in_log"]),
            len(row["counts"]),
            flush=True,
        )


def collect(out):
    combos = {}
    for name in sources():
        combos[name] = {
            v: json.loads((out / f"{v}-{name}.json").read_bytes())
            for v in ("baseline", "candidate")
        }
    return combos


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("variant", choices=("candidate", "baseline", "collect"))
    p.add_argument("--jar", type=Path)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--inputs", nargs="+", type=Path)
    opts = p.parse_args()
    if opts.variant == "collect":
        stats = collect(opts.out)
        (opts.out / "field.json").write_text(
            json.dumps(stats, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
        )
    elif not opts.jar or not opts.inputs:
        p.error("--jar and --inputs required for a field run")
    else:
        run(opts.variant, opts.jar, opts.out, opts.inputs)
