"""Verify report content against original CLI logs, probe data and JUnit outcomes offline."""

import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import hashlib
import csv
from io import StringIO
import json
from pathlib import Path
import re
import runpy
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

BASE = Path(__file__).resolve().parent
E = BASE / "evidence"

require = runpy.run_path(str(BASE / "exercise.py"))["require"]
KEY = "skippedNoticeCodesByValidator"
PARTIAL = "partiallyCheckedNoticeCodesByValidator"
ARMS = {
    "baseline": "9.0.1-integration-SNAPSHOT",
    "candidate": "9.0.1-coverage-SNAPSHOT",
}
FILES = (
    "report.json",
    "report.html",
    "system_errors.json",
    "stdout.out",
    "stdout.err",
    "file.err",
    "file.out",
)
FIXTURES = sorted((BASE / "fixtures").glob("*.zip"))
FLEX = {
    "validatorVersion",
    "validatedAt",
    "outputDirectory",
    "htmlReportName",
    "validationReportName",
    "systemErrorsReportName",
    "validationTimeSeconds",
    "memoryUsageRecords",
    "performanceMetrics",
}


def check_runtime():
    def read(file):
        with (E / file).open(encoding="utf-8", newline="") as f:
            return list(csv.DictReader(f, delimiter="\t"))

    columns = ("validator", "code", "binary_notice")

    def triple(row):
        return tuple(row[k] for k in columns)

    rows = read("expected.tsv")
    expected = {triple(r): r["default_severity"] for r in rows}
    generated = {triple(r) for r in rows if r["origin"] == "generated"}
    sets = {}
    for key, record in (("junit", (418, 5, 166)), ("all", (82, 0, 78))):
        n = outside = 0
        seen = set()
        for r in read("runtime/" + key + ".tsv"):
            count = int(r["attempts"])
            require(count > 0, "runtime attempts")
            n += count
            if r["validator"] == "OUTSIDE":
                outside += count
                continue
            id = triple(r)
            require(expected.get(id) == r["severity"], "unexpected runtime pair")
            seen.add(id)
        require((n, outside, len(seen)) == record, "runtime evidence " + key)
        sets[key] = seen
    require(sets["junit"] | sets["all"] == set(expected), "runtime coverage")
    require(len(sets["junit"] & sets["all"]) == 13, "shared observations")
    require(generated <= sets["all"] and len(generated) == 65, "generated coverage")
    print(
        "Observed all 231 triples. JUnit covered 166, a synthetic feed covered 78, and 13 overlapped."
    )


def save_runs(root, output):
    with ZipFile(output, "x", compression=ZIP_DEFLATED) as z:
        for arm in ARMS:
            for item in [
                "jar.sha256",
                *(f"{f.stem}/{n}" for f in FIXTURES for n in FILES),
            ]:
                name = f"{arm}/{item}"
                record = ZipInfo(name, (2026, 12, 31, 0, 0, 0))
                record.external_attr = 0o100644 << 16
                z.writestr(
                    record,
                    (root / name).read_bytes(),
                    compress_type=ZIP_DEFLATED,
                    compresslevel=9,
                )


def pairs():
    result = defaultdict(list)
    generated = set()
    with (E / "expected.tsv").open() as f:
        for r in csv.DictReader(f, delimiter="\t"):
            result[r["validator"]].append(r["code"])
            if r["origin"] == "generated":
                generated.add(r["validator"])
    rows = sorted((k, c) for k, v in result.items() for c in v)
    require(
        (
            len(rows),
            len(set(rows)),
            len(result),
            len(generated),
            len({c for _, c in rows}),
        )
        == (231, 231, 156, 61, 153),
        "notice catalogue",
    )
    prod = (E / "production.tsv").read_text().splitlines()
    require(
        prod == ["validator\tcode", *(k + "\t" + c for k, c in rows)],
        "production class mapping",
    )
    return {k: sorted(v) for k, v in result.items()}


def unique(pairs):
    d = dict(pairs)
    require(len(d) == len(pairs), "JSON contains duplicate keys")
    return d


def load(raw):
    return json.loads(raw, object_pairs_hook=unique)


def affected(record):
    names = []
    for reason, values in record["skipped"].items():
        if reason == "VALIDATORS_NO_NEED_TO_RUN":
            continue
        require(
            reason
            in {
                "SINGLE_FILE_VALIDATORS_WITH_ERROR",
                "MULTI_FILE_VALIDATORS_WITH_ERROR",
                "SINGLE_ENTITY_VALIDATORS_WITH_ERROR",
            },
            "unknown reason",
        )
        names.extend(values)
    return sorted(names), record.get("partial", [])


def maps(record, catalogue):
    groups = affected(record)
    flat = [v for g in groups for v in g]
    require(
        len(flat) == len(set(flat))
        and set(flat).isdisjoint(
            record["skipped"].get("VALIDATORS_NO_NEED_TO_RUN", [])
        ),
        "overlapping coverage",
    )
    return [{v: catalogue[v] for v in group} for group in groups]


def check_log(log, record, name):
    # Pre-change builds sometimes joined headings and class names on one line.
    require(
        "Validators that ran on some rows:" in log
        if record["partial"]
        else "Validators that ran on some rows:" not in log,
        name + " partial heading",
    )
    blocked, partial = affected(record)
    started = "Some validators were skipped because the GTFS files they rely on could not be parsed"
    require(log.count(started) == int(bool(blocked)), name + " blocked heading")
    segment = log.split(
        "Validators that were skipped because the data used by the validator is absent."
    )[0]
    block, _, part = segment.partition("Validators that ran on some rows:")
    block = block.partition(started)[2]
    for s, expected in [(block, blocked), (part, partial)]:
        actual = sorted(re.findall(r"^   ([\w$]+Validator)\s*$", s, re.M))
        require(actual == expected, name + " log and loader disagree")


def check_html(s, groups, name):
    sections = re.findall(r'<details class="skipped-checks">(.*?)</details>', s, re.S)
    headings = ["Checks affected by input errors", "Checks that ran on some rows"]
    expected = [(label, g) for label, g in zip(headings, groups) if g]
    require(len(sections) == len(expected), name + " HTML section count")
    for content, (label, g) in zip(sections, expected):
        require(
            f"<summary>{label} (<span>{len(g)}</span>)</summary>" in content,
            name + " HTML count or title",
        )
        cells = re.findall(r"<td>([^<]*)</td>\s*<td><code>([^<]*)</code></td>", content)
        require(
            cells == [(k, ", ".join(v)) for k, v in g.items()],
            name + " HTML class list",
        )


def check_case(read, arm, name, record, catalogue):
    def raw(filename):
        return read(f"{arm}/{name}/{filename}")

    ctx = arm + " " + name
    require(load(raw("system_errors.json")) == {"notices": []}, ctx + " system errors")
    require(not raw("file.out").strip(), ctx + " unexpected file mode stdout")
    groups = maps(record, catalogue) if arm == "candidate" else [{}, {}]
    if arm == "candidate":
        check_log(raw("file.err").decode(), record, ctx)
    check_html(raw("report.html").decode(), groups, ctx)
    expected = {k: v for k, v in zip((KEY, PARTIAL), groups) if v}
    summaries = []
    for filename in ("report.json", "stdout.out"):
        report = load(raw(filename))
        require(
            set(report) == {"summary", "notices", *expected},
            ctx + " wrong optional keys",
        )
        for k, v in expected.items():
            require(
                report[k] == v and list(report[k]) == list(v), ctx + " incorrect " + k
            )
        s = report["summary"]
        require(
            (
                s["countryCode"],
                s["dateForValidation"],
                s["threads"],
                s["validatorVersion"],
            )
            == ("US", "2026-12-31", 1, ARMS[arm]),
            ctx + " run settings",
        )
        require(s["gtfsInput"].endswith("/" + name + ".zip"), ctx + " wrong fixture")
        require(
            report["notices"] == record["notices"], ctx + " notice samples or totals"
        )
        summaries.append({k: v for k, v in s.items() if k not in FLEX})
    require(summaries[0] == summaries[1], ctx + " CLI modes disagree")
    return sum(n["totalNotices"] for n in record["notices"])


ADDED = {
    "typo_wrapped": ["foreign_key_violation"],
    "broken_ring": ["invalid_geometry"],
    "spdx_bad_stop": ["invalid_license_spdx_id"],
    "mixed_bad_stop": [
        "deprecated_license_spdx_id",
        "duplicate_key",
        "forbidden_license_spdx_id_or_custom_license_url",
        "invalid_license_spdx_id",
        "licenses_unknown_table_name",
        "missing_license_spdx_id_or_custom_license_url",
    ],
}


def observations():
    before = load((E / "original.json").read_bytes())
    after = load((E / "candidate-1.json").read_bytes())
    require(
        len(FIXTURES) == 31 and set(before) == set(after) == {f.name for f in FIXTURES},
        "fixture set",
    )
    for fname in ["initial.json", "candidate-3.json"]:
        require(after == load((E / fname).read_bytes()), "loader replay " + fname)
    for f, r in after.items():
        b = before[f]
        require(
            b.get("partialAccessorUnavailable") is True and "partial" in r,
            f + " baseline accessor",
        )
        expected = ADDED.get(f[:-4], [])
        require(
            [n for n in r["notices"] if n["code"] not in expected] == b["notices"],
            f + " notices lost or changed",
        )
        require(
            [
                (n["code"], n["totalNotices"])
                for n in r["notices"]
                if n["code"] in expected
            ]
            == [(c, 1) for c in expected],
            f + " expected changes",
        )
    return {"baseline": before, "candidate": after}


def cases(read):
    obs = observations()
    catalogue = pairs()
    buf = StringIO(newline="")
    w = csv.writer(buf, lineterminator="\n")
    w.writerow(
        [
            "fixture",
            "sha256",
            "original_notices",
            "candidate_notices",
            "blocked_checks",
            "partial_checks",
            "additional_codes",
        ]
    )
    for f in FIXTURES:
        a, b = [
            check_case(read, arm, f.stem, obs[arm][f.name], catalogue) for arm in ARMS
        ]
        g, h = affected(obs["candidate"][f.name])
        w.writerow(
            [
                f.stem,
                sha256(f.read_bytes()).hexdigest(),
                a,
                b,
                len(g),
                len(h),
                " ".join(ADDED.get(f.stem, [])),
            ]
        )
    return buf.getvalue().encode()


def fingerprint(path):
    d = hashlib.sha256()
    with ZipFile(path) as z:
        names = z.namelist()
        require(len(names) == len(set(names)), "duplicated members")
        for name in sorted(names):
            d.update(hashlib.sha256(z.read(name)).digest())
            d.update(name.encode("utf-8") + bytes([0]))
        return hashlib.sha256(path.read_bytes()).hexdigest(), d.hexdigest(), len(names)


def verify_builds(runs, jars=None):
    mod = runpy.run_path(str(BASE / "rebuild.py"))
    mod["verify"](E / "junit.csv")
    with (E / "junit.csv").open() as f:
        tests = list(csv.DictReader(f))
    with ZipFile(E / "gradle.zip") as z:
        for label, stage in [("tests_only", "tests_only"), ("candidate", "candidate")]:
            log = z.read(label + ".log").decode()
            expected = Counter(
                (r["class"].split(".")[-1], r["method"], r[stage] + "ED")
                for r in tests
                if r[stage] != "-"
            )
            actual = Counter(
                re.findall(r"^(.+?) > (.+) (PASSED|FAILED|SKIPPED)$", log, re.M)
            )
            require(actual == expected, label + " Gradle and JUnit disagree")
            if label == "tests_only":
                require(
                    "BUILD FAILED" in log and "11 tests completed, 1 failed" in log,
                    "regression control",
                )
            else:
                require(
                    all(
                        k in log
                        for k in [
                            "BUILD SUCCESSFUL",
                            "Direct project requests checked: 18",
                            "Every direct project request selected its own project.",
                            ":main:spotlessJavaCheck",
                            ":core:spotlessJavaCheck",
                            ":processor:spotlessJavaCheck",
                        ]
                    ),
                    "build checks",
                )
        for arm in ("baseline", "initial"):
            require(
                "BUILD SUCCESSFUL" in z.read(arm + ".log").decode(),
                "failed reference " + arm,
            )
        require(
            re.findall(
                r'<div class="counter">(\d+)</div>', z.read("aggregate.html").decode()
            )[:3]
            == ["1413", "0", "0"],
            "aggregate counters",
        )
    with (E / "builds.csv").open() as f:
        records = list(csv.DictReader(f))
    require(len(records) == 6, "jar inventory")
    for arm, n in [("baseline", 22382), ("initial", 22385), ("candidate", 22386)]:
        d = {row["build"]: row for row in records if row["arm"] == arm}
        require(set(d) == {"observed", "rebuild"}, "reference build missing")
        for r in d.values():
            require(
                r["entries"] == str(n)
                and re.fullmatch(r"[a-f0-9]{64}", r["jar_sha256"])
                and re.fullmatch(r"[a-f0-9]{64}", r["content_sha256"])
                and r["content_sha256"] == d["observed"]["content_sha256"],
                "jar contents differ",
            )
        if arm != "initial":
            require(
                runs.read(arm + "/jar.sha256").decode().strip()
                == d["observed"]["jar_sha256"],
                arm + " CLI provenance",
            )
        if jars:
            _, content, count = fingerprint(jars / (arm + ".jar"))
            require(
                content == d["observed"]["content_sha256"] and n == count,
                arm + " jar replay differs",
            )
    print(
        "All three pairs of JARs matched by member name and content. All 18 requested projects resolved correctly."
    )


def check_field(data):
    source = runpy.run_path(str(BASE / "field.py"))["sources"]()
    require(set(data) == set(source), "missing archive")
    pairs_by_name = pairs()
    changed = {
        "mdb-2443": "129",
        "mdb-3473": "2",
        "mdb-3529": "9",
        "tdg-81394": "75",
        "tdg-81648": "14",
    }
    original, final, partial = [], [], []
    total = 0
    for name, builds in data.items():
        require(set(builds) == set(ARMS), "builds " + name)
        a, b = builds["baseline"], builds["candidate"]
        require(
            a["counts"] == b["counts"]
            and a["notices_sha256"] == b["notices_sha256"]
            and re.fullmatch("[0-9a-f]{64}", a["notices_sha256"]),
            name + " archived notice changes",
        )
        total += sum(n[2] for n in b["counts"])
        if name in changed:
            require(
                (a["locations"], b["locations"])
                == (["UNPARSABLE_ROWS"], [changed[name]]),
                "location table " + name,
            )
        else:
            require(a["locations"] == b["locations"], "unexpected table change")
        for arm, d in builds.items():
            require(d["version"] == ARMS[arm], name + " version")
            group = [d["skipped_in_log"], d["partial_in_log"]]
            require(not set(group[0]) & set(group[1]), "overlap " + name)
            for key, names in zip([KEY, PARTIAL], group):
                require(names == sorted(set(names)), name + " duplicate names")
                expected = (
                    {v: pairs_by_name[v] for v in names} if arm == "candidate" else {}
                )
                require(
                    (key in d) == bool(expected) and d.get(key, {}) == expected,
                    name + " archived mapping " + key,
                )
        require(
            not a["partial_in_log"]
            and set(b["skipped_in_log"]) <= set(a["skipped_in_log"]),
            name + " unexpected coverage shift",
        )
        original.extend((name, v) for v in a["skipped_in_log"])
        final.extend((name, v) for v in b["skipped_in_log"])
        partial.extend((name, v) for v in b["partial_in_log"])
    require(
        (
            len(original),
            len(final),
            len({k for k, _ in original}),
            len({k for k, _ in final}),
            total,
        )
        == (45, 10, 6, 2, 170275),
        "archive totals",
    )
    require(
        partial
        == [
            ("mdb-3473", "BookingRulesEntityValidator"),
            ("mdb-3473", "GtfsBookingRulesMixedCaseValidator"),
        ],
        "demo row check",
    )
    print(
        "87 distinct schedules. All 170,275 notice occurrences and sample digests matched. Blocked pairs fell from 45 to 10. Two partial checks in one demo."
    )


def verify():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--jars",
        type=Path,
        help="Directory containing baseline.jar, initial.jar and candidate.jar",
    )
    ap.add_argument("--field", type=Path, default=E / "field.json")
    ap.add_argument(
        "--runs",
        type=Path,
        help="Local CLI capture directory with baseline and candidate subdirectories",
    )
    a = ap.parse_args()
    check_runtime()
    with ZipFile(E / "runs.zip") as z:
        require(
            z.testzip() is None and len(z.namelist()) == len(set(z.namelist())) == 436,
            "CLI archive",
        )
        require(cases(z.read) == (E / "fixtures.csv").read_bytes(), "stored cases")
        verify_builds(z, a.jars)
    if a.runs:
        require(
            cases(lambda n: (a.runs / n).read_bytes())
            == (E / "fixtures.csv").read_bytes(),
            "CLI replay",
        )
    print(
        "124 CLI calls on 31 synthetic feeds. 76 to 85 notice occurrences, nine additions on four inputs. One- and three-thread probes agree."
    )
    check_field(load(a.field.read_bytes()))
    require(
        load(a.field.read_bytes()) == load((E / "field.json").read_bytes()),
        "field replay differs",
    )


if __name__ == "__main__":
    verify()
