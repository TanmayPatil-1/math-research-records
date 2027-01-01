"""List the validator checks associated with a notice code or a parsing failure."""
import argparse
import csv
import json
import re
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
EVIDENCE = HERE / "evidence"
BLOCKED = "Some validators were skipped because the GTFS files they rely on could not be parsed"
ABSENT = "Validators that were skipped because the data used by the validator is absent."


def classify(log):
    # Upstream sometimes concatenates a second heading to the last name of the
    # previous group. Split headings first. Count only the three-space list.
    version = "INFO: VersionInfo: VersionInfo{currentVersion=Optional[9.0.1-integration-SNAPSHOT]"
    if any(log.count(item) != 1 for item in (version, "INFO: validators:", "INFO: Validation took ")):
        raise ValueError("Need a single complete pinned CLI file-mode log with summary logging enabled")
    if log.count(BLOCKED) > 1 or log.count(ABSENT) > 1:
        raise ValueError("More than one skipped-validator section")
    summary = log.split("INFO: Validation took ")[0]
    before, has_absent, rest = summary.partition(ABSENT)
    _, has_blocked, failure = before.partition(BLOCKED)

    def group(block, present):
        if not present:
            return []
        block = re.sub(r"(Multi-file|Single-file|Single-entity) validators:", r"\n", block)
        names = re.findall(r"^   (\w+Validator) *$", block, re.M)
        indented = [line for line in block.splitlines() if line.startswith("   ") and line.strip() not in {"", "|"}]
        if not names or len(names) != len(indented) or len(names) != len(set(names)):
            raise ValueError("Unrecognized validator list or duplicate entries")
        return sorted(names)

    if bool(has_absent) != (ABSENT in log) or bool(has_blocked) != (BLOCKED in log):
        raise ValueError("Unexpected skipped-validator section order")
    return {"parse_blocked": group(failure, has_blocked), "absent": group(rest, has_absent)}


def load():
    with (EVIDENCE / "pairs.tsv").open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    inventory = defaultdict(set)
    for row in rows:
        inventory[row["validator"]].add(row["code"])
    return inventory


def describe(inventory, sections, notices=None):
    blocked = set(sections["parse_blocked"])
    absent = set(sections["absent"])
    unknown = (blocked | absent) - set(inventory)
    if unknown:
        raise ValueError(f"Unknown validator classes for pinned snapshot: {sorted(unknown)}")
    if blocked & absent:
        raise ValueError("Contradictory skip reasons")
    affected = defaultdict(list)
    for name in sorted(blocked):
        for code in inventory[name]:
            affected[code].append(name)
    counts = defaultdict(int)
    if notices is not None:
        for row in notices:
            counts[row["code"]] += row["totalNotices"]
    print(f"{len(blocked)} validators blocked by parsing errors, "
          f"{len(affected)} possible notice codes")
    print(f"{len(absent)} validators skipped for absent data are excluded.")
    if not affected:
        return
    print("Other checks may still report these codes. Each row shows the affected validators.")
    if notices is not None:
        print("The middle column counts actual notices in the supplied report.")
    for code in sorted(affected):
        fields = [code]
        if notices is not None:
            fields.append(str(counts[code]))
        fields.append(", ".join(affected[code]))
        print("\t".join(fields))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--example", choices=["baseline", "parse_error", "absent", "all"])
    group.add_argument("--code", help="Exact notice code")
    group.add_argument("--validator", help="Short validator class name")
    group.add_argument("--log", type=Path, help="Complete file-mode CLI stderr from the pinned build")
    parser.add_argument("--report", type=Path, help="Optional report.json from the same run as --log")
    args = parser.parse_args()
    if args.report and not args.log:
        parser.error("--report requires --log")
    inventory = load()
    try:
        if args.example:
            saved = json.loads((EVIDENCE / "reports.json").read_text(encoding="utf-8"))
            data = saved[args.example]["plain"]
            describe(inventory, data, data["notices"])
        elif args.log:
            sections = classify(args.log.read_text(encoding="utf-8"))
            notices = None
            if args.report:
                report = json.loads(args.report.read_text(encoding="utf-8"))
                if report["summary"]["validatorVersion"] != "9.0.1-integration-SNAPSHOT":
                    raise ValueError("Unexpected report version")
                notices = report["notices"]
            describe(inventory, sections, notices)
        elif args.code:
            hits = [name for name, codes in inventory.items() if args.code in codes]
            if not hits:
                raise ValueError("No mapped validator emits that code in this inventory")
            print(f"{len(hits)} validators can emit {args.code}")
            print("\n".join(sorted(hits)))
        else:
            if args.validator not in inventory:
                raise ValueError("Unknown validator for this snapshot")
            print("\n".join(sorted(inventory[args.validator])))
    except (ValueError, KeyError, OSError, TypeError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
