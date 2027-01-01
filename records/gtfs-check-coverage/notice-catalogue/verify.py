"""Offline consistency checks for typed sites, runtime attempts, and four CLI controls."""
import argparse
import csv
import json
import runpy
import tempfile
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
SAVED = HERE / "evidence"
EXAMPLES = ("all", "baseline", "parse_error", "absent")
JUNIT = "JUnit classes 98 tests 624 ignored 0 assumptions skipped 0 failures 0"
AGENCY = "GtfsRouteAgencyIdForeignKeyValidator"
TRIP = "GtfsTripRouteIdForeignKeyValidator"
FOREIGN = "foreign_key_violation"


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def rows(path):
    with path.open(encoding="utf-8", newline="") as stream:
        data = list(csv.DictReader(stream, delimiter="\t"))
    check(data and all(None not in r and None not in r.values() for r in data), path)
    return data


def identity(row):
    return row["validator"], row["code"], row["binary_notice"]


def inventory(root):
    classes = rows(root / "validators.tsv")
    pairs = rows(root / "pairs.tsv")
    calls = rows(root / "calls.tsv")
    sites = rows(root / "sites.tsv")
    by_name = {v["validator"]: v for v in classes}
    by_key = {identity(row): row for row in pairs}
    codes = Counter(row["code"] for row in pairs)
    check(len(classes) == len(by_name) == 156, "validator count")
    check(Counter(r["origin"] for r in classes) == {"generated": 61, "handwritten": 95}, "origin")
    check(Counter(r["origin"] for r in pairs) == {"generated": 65, "handwritten": 166}, "pairs")
    check(len(pairs) == len(by_key) == 231, "validator/code/class triples")
    check(len({k[:2] for k in by_key}) == 231, "validator/code collisions")
    check(len(codes) == len({r["binary_notice"] for r in pairs}) == 153, "notice count")
    check(sum(count > 1 for count in codes.values()) == 12 and codes[FOREIGN] == 49, "shared codes")
    per_name, per_code = defaultdict(set), defaultdict(set)
    for row in pairs:
        name, code, binary = identity(row)
        check(by_name[name]["origin"] == row["origin"], name)
        per_name[name].add(code)
        per_code[code].add((binary, row["default_severity"]))
    check(all(len(x) == 1 for x in per_code.values()), "notice class or severity disagreement")
    for name, row in by_name.items():
        check(sorted(per_name[name]) == row["codes"].split() and per_name[name], name)
    check(len(sites) == 270 and {identity(row) for row in sites} == set(by_key), "site coverage")
    check(len(calls) == 264, "sink coverage")

    # Direct constructions must match typed sink arguments with multiplicity.
    direct = "org.mobilitydata.gtfsvalidator.notice.NoticeContainer.addValidationNotice"
    made, added, indirect, delegated = Counter(), Counter(), Counter(), Counter()
    for row in sites:
        check(all(row[k] == v for k, v in by_key[identity(row)].items()), "site metadata")
        if row["context"] == direct:
            check(row["kind"] == "NEW_CLASS", row)
            made[row["validator"], row["path"], row["binary_notice"]] += 1
        else:
            indirect[row["validator"], row["context"], row["kind"]] += 1
    for row in calls:
        if row["kind"] == "NEW_CLASS":
            check(row["sink"] == "addValidationNotice", row)
            added[row["validator"], row["path"], row["argument_type"]] += 1
        else:
            delegated[row["validator"], row["kind"], row["sink"]] += 1
    check(made == added and sum(made.values()) == 261, "typed sink mismatch")
    check(indirect == {
        ("BookingRulesEntityValidator", "BookingRulesEntityValidator.validateBookingType", "MEMBER_REFERENCE"): 3,
        ("ExpiredCalendarValidator", "java.util.List.add", "NEW_CLASS"): 2,
        ("ShapeToStopMatchingValidator", "CONDITIONAL_EXPRESSION", "NEW_CLASS"): 2,
        ("ShapeToStopMatchingValidator", "RETURN", "NEW_CLASS"): 2,
    }, "new or missing indirect construction")
    check(delegated == {
        ("BookingRulesEntityValidator", "METHOD_INVOCATION", "addValidationNotice"): 1,
        ("ExpiredCalendarValidator", "IDENTIFIER", "addValidationNotices"): 1,
        ("ShapeToStopMatchingValidator", "METHOD_INVOCATION", "addValidationNotice"): 1,
    }, "new or missing indirect sink")
    references = rows(root / "external.tsv")
    check(len(references) == 2 and all(
        row["caller"] == "ExpiredCalendarValidator.validate"
        and row["kind"] == "passes-notice" and row["target"] == "java.util.List.add"
        for row in references), "unreviewed external call")
    return by_key, per_name


def runtime(root, by_key):
    logs = json.loads((root / "logs.json").read_text(encoding="utf-8"))
    check(logs["junit"][0] == JUNIT, "JUnit summary")
    tests = (root / "junit-tests.txt").read_text(encoding="utf-8").splitlines()
    test_set = {name.split(".")[-1] for name in tests}
    check(len(tests) == len(test_set) == 98, "JUnit class list")
    attempts, observed = {}, {}
    expected = {"junit": (418, 5, 166), "all": (82, 0, 78), "baseline": (5, 1, 4),
                "parse_error": (4, 2, 2), "absent": (5, 1, 4)}
    for name in ("junit", *EXAMPLES):
        trace = rows(root / (name + ".tsv"))
        seen, counts = set(), Counter()
        outside = 0
        for row in trace:
            key, n = identity(row), int(row["attempts"])
            check(n > 0, "attempt count")
            if name == "junit":
                check(row["input"].split(".")[0] in test_set, "unknown test")
            else:
                check(row["input"] == name + ".zip", row)
            counts[row["code"], row["severity"]] += n
            if row["validator"] == "OUTSIDE":
                outside += n
                continue
            check(key in by_key, f"unmapped emission {key}")
            check(row["severity"] == by_key[key]["default_severity"], "severity mismatch")
            seen.add(key)
        calls = sum(counts.values())
        check((calls, outside, len(seen)) == expected[name], f"unexpected trace {name}")
        check(logs[name][-1] == f"Calls {calls} outside validator roots {outside}", name)
        attempts[name], observed[name] = counts, seen
    check(observed["junit"] | observed["all"] == set(by_key), "missing runtime witnesses")
    check(len(observed["junit"] & observed["all"]) == 13, "witness overlap")
    generated = {key for key, pair in by_key.items() if pair["origin"] == "generated"}
    check(generated <= observed["all"], "missing generated witness from CLI")
    check(len(generated & observed["junit"]) == 4, "unexpected JUnit sample")
    return attempts, observed


def controls(root, per_name, attempts, observed):
    saved = json.loads((root / "reports.json").read_text(encoding="utf-8"))
    check(sorted(saved) == sorted(EXAMPLES), "unexpected reports")
    with tempfile.TemporaryDirectory() as tmp:
        runpy.run_path(str(HERE / "fixtures.py"), run_name="rebuild")["build"](Path(tmp))
        for name in EXAMPLES:
            data = (HERE / "fixtures" / (name + ".zip")).read_bytes()
            check((Path(tmp) / (name + ".zip")).read_bytes() == data, f"fixture mismatch {name}")
            check(sha256(data).hexdigest() == saved[name]["input_sha256"], name)
            report = saved[name]["plain"]
            check(report == saved[name]["instrumented"], f"probe perturbed CLI {name}")
            counts = Counter()
            for notice in report["notices"]:
                counts[notice["code"], notice["severity"]] += notice["totalNotices"]
                check(len(notice["sampleNotices"]) == notice["totalNotices"], "sample truncated")
            check(counts == attempts[name], f"CLI totals differ from trace {name}")
            blocked, absent = set(report["parse_blocked"]), set(report["absent"])
            check(not blocked & absent and (blocked | absent) <= set(per_name), "unknown skip")
            check(not {key[0] for key in observed[name]} & (blocked | absent), "emission while skipped")
            codes = {code for validator in blocked for code in per_name[validator]}
            foreign = {key[0] for key in observed[name] if key[1] == FOREIGN}
            if name == "parse_error":
                check(len(blocked) == 10 and len(codes) == 20 and FOREIGN in codes, name)
                check(AGENCY in blocked and TRIP not in blocked, "wrong blocked validators")
                check(counts["invalid_url", "ERROR"] == 1, name)
            else:
                check(not blocked, name)
            if name != "all":
                check(foreign == ({AGENCY, TRIP} if name == "baseline" else {TRIP}), name)
                check((AGENCY in absent) == (name == "absent"), "absent vs unreadable")
            else:
                check(len(foreign) == 44, "foreign-key coverage")
    code = runpy.run_path(str(HERE / "lookup.py"))
    sample = ("INFO: VersionInfo: VersionInfo{currentVersion=Optional[9.0.1-integration-SNAPSHOT]}\n"
              + "INFO: validators:\n" + code["BLOCKED"] + " |\nMulti-file validators:\n   " + AGENCY
              + "Single-file validators:\n   ShapeIncreasingDistanceValidator\n"
              + code["ABSENT"] + " |\n   StopAccessValidator\nINFO: Validation took 1 seconds\n")
    parsed = code["classify"](sample)
    check(parsed["parse_blocked"] == [AGENCY, "ShapeIncreasingDistanceValidator"]
          and parsed["absent"] == ["StopAccessValidator"], "heading parser")


def compare(path, by_key):
    incoming = rows(path)
    actual = [(row["validator"], row["code"]) for row in incoming]
    wanted = {k[:2] for k in by_key}
    check(len(set(actual)) == len(actual), "duplicate candidate validator/code pair")
    missing, extra = wanted - set(actual), set(actual) - wanted
    check(not missing and not extra, f"missing {sorted(missing)} extra {sorted(extra)}")
    print("Candidate agrees on all 231 validator/code pairs.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate", type=Path, help="TSV with validator and code headers")
    parser.add_argument("--replay", type=Path, help="Independent fresh evidence directory")
    args = parser.parse_args()
    root = args.replay or SAVED
    by_key, per_name = inventory(root)
    attempts, observed = runtime(root, by_key)
    controls(root, per_name, attempts, observed)
    if args.replay:
        saved = {p.name: p.read_bytes() for p in SAVED.iterdir() if p.is_file()}
        actual = {p.name: p.read_bytes() for p in root.iterdir() if p.is_file()}
        mismatch = [name for name in sorted(set(saved) | set(actual)) if saved.get(name) != actual.get(name)]
        check(not mismatch, f"fresh evidence differs in {mismatch}")
        print("Fresh evidence matches the saved files byte for byte.")
    if args.candidate:
        compare(args.candidate, by_key)
    print("156 validators, 153 codes, 231 pairs, 231 runtime witnesses, four CLI controls passed.")
