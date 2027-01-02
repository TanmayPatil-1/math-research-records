"""Reconstruct the two OTP changes from the pinned sources and unified diffs."""

import argparse
from hashlib import sha1, sha256
import json
from pathlib import Path
import re
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
PATCH = ROOT / "patches"


def check(value, why):
    if not value:
        raise ValueError(why)


def digest(raw):
    return sha256(raw).hexdigest()


def blob(raw):
    return sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest().encode()


def apply_hunks(original, edits):
    """Every hunk refers to the same unchanged original. Overlap is a hard failure."""
    lines = original.splitlines(keepends=True)
    out = []
    position = 0
    for offset, before, after in sorted(edits):
        check(position <= offset <= len(lines), "overlapping or invalid hunk")
        check(lines[offset : offset + len(before)] == before, "wrong hunk context")
        out.extend(lines[position:offset])
        out.extend(after)
        position = offset + len(before)
    out.extend(lines[position:])
    return b"".join(out)


def parse(name, data, base):
    lines = data.splitlines(keepends=True)
    starts = [i for i, line in enumerate(lines) if line.startswith(b"diff --git ")]
    check(starts and starts[0] == 0, name)
    files = {}
    for left, right in zip(starts, starts[1:] + [len(lines)]):
        part = lines[left:right]
        m = re.fullmatch(rb"diff --git a/(\S+) b/\1\n", part[0])
        check(m is not None, "file header")
        path = m.group(1).decode()
        check(path in base and path not in files, path)
        source = base[path]
        added = source is None
        pos = 1
        if added:
            check(part[pos] == b"new file mode 100644\n", path)
            pos += 1
        hashes = re.fullmatch(
            rb"index ([a-f0-9]{40})\.\.([a-f0-9]{40})(?: 100644)?\n", part[pos]
        )
        check(hashes is not None, "blob header")
        check(hashes[1] == (b"0" * 40 if added else blob(source)), path + " base blob")
        check(
            part[pos + 1]
            == (b"--- /dev/null\n" if added else f"--- a/{path}\n".encode()),
            path,
        )
        check(part[pos + 2] == f"+++ b/{path}\n".encode(), path)
        pos += 3
        edits = []
        shift = 0
        last = 0
        while pos < len(part):
            header = re.match(rb"@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@", part[pos])
            check(header is not None, path + " hunk")
            a, b, c, d = (int(v or b"1") for v in header.groups())
            offset = a - 1 if b else a
            check(
                offset >= last and (c - 1 if d else c) == offset + shift,
                path + " offsets",
            )
            before = []
            after = []
            pos += 1
            while pos < len(part) and not part[pos].startswith(b"@@ "):
                body = part[pos]
                check(body[:1] in (b" ", b"+", b"-"), path + " line")
                if not body.startswith(b"+"):
                    before.append(body[1:])
                if not body.startswith(b"-"):
                    after.append(body[1:])
                pos += 1
            check(len(before) == b and len(after) == d, path + " counts")
            edits.append((offset, before, after))
            last = offset + b
            shift += d - b
        check(
            edits and blob(apply_hunks(source or b"", edits)) == hashes[2],
            path + " target blob",
        )
        files[path] = edits
    return files


def originals(folder, prefix, inventory, before, after, patch):
    original = {}
    with ZipFile(folder / (prefix + "base.zip")) as archive:
        files = [name for name, spec in inventory.items() if spec[before] is not None]
        check(sorted(files) == sorted(archive.namelist()), prefix + " baseline")
        for name, spec in inventory.items():
            check(not Path(name).is_absolute() and ".." not in Path(name).parts, name)
            if spec[before] is None:
                original[name] = None
            else:
                contents = archive.read(name)
                check(digest(contents) == spec[before], name + " input")
                original[name] = contents
    edits = parse(prefix, patch, original)
    check(edits.keys() == original.keys(), "changed file set")
    changed = {}
    for name, steps in edits.items():
        contents = apply_hunks(original[name] or b"", steps)
        check(digest(contents) == inventory[name][after], name + " output")
        changed[name] = contents
    return original, changed


def versions(stairs):
    reference = stairs / "patches"
    mode = (PATCH / "mode.patch").read_bytes()
    check(mode == (reference / "mode.patch").read_bytes(), "prerequisite patch")
    old, routing = originals(
        reference,
        "",
        json.loads((reference / "sources.json").read_bytes()),
        "before",
        "after",
        mode,
    )
    meta = json.loads((PATCH / "feature.json").read_bytes())
    feature = (PATCH / "stair-feature.patch").read_bytes()
    check(digest(feature) == meta["sha256"], "feature diff")
    earlier, steps = originals(
        PATCH, "feature-", meta["paths"], "base", "result", feature
    )
    check(
        len(old) == 4 and len(earlier) == 3 and not old.keys() & earlier.keys(),
        "patch scopes",
    )
    base = {**old, **earlier}
    both = {**routing, **steps}
    edits = parse("combined", (PATCH / "both.patch").read_bytes(), base)
    check(edits.keys() == base.keys(), "combined file set")
    for name, operations in edits.items():
        check(apply_hunks(base[name] or b"", operations) == both[name], name)
    print("The two diffs and both.patch produce the same seven source paths.")
    return {"base": base, "mode": {**routing, **earlier}, "both": both}


def all_changes(transit, builds):
    """Compare all.patch to the pinned TransitChecks stack plus the three feature paths."""
    td = transit / "patches"
    check(
        (td / "mode.patch").read_bytes() == (PATCH / "mode.patch").read_bytes(),
        "common stair routing patch",
    )
    meta = json.loads((td / "sources.json").read_bytes())
    check(
        meta["revision"] == "127720170ecc3486057053b4146a1c3be82bbdc0", "OTP revision"
    )
    check(meta["tree"] == "91be9bb3d38139f6497eddfff994cd0d1ef34fb6", "OTP source tree")
    group = (td / "integrated.patch").read_bytes() + (
        td / "accessibility-guide.patch"
    ).read_bytes()
    base, result = originals(td, "", meta["paths"], "base", "result", group)
    help_meta = json.loads((td / "help.json").read_bytes())
    help_base, help_final = originals(
        td,
        "help-",
        help_meta["paths"],
        "base",
        "result",
        (td / "slope-help.patch").read_bytes(),
    )
    check(
        len(base) == 14 and len(help_base) == 3 and not base.keys() & help_base.keys(),
        "TransitChecks scopes",
    )
    base.update(help_base)
    result.update(help_final)
    for name, raw in builds["base"].items():
        if name in base:
            check(base[name] == raw, name + " common base")
        else:
            check("/street/path/step/" in name, name + " unexpected new scope")
            base[name] = raw
            result[name] = builds["both"][name]
    edits = parse("all", (PATCH / "all.patch").read_bytes(), base)
    check(len(base) == 20 and base.keys() == edits.keys(), "20 paths")
    for name, changes in edits.items():
        check(
            apply_hunks(base[name] or b"", changes) == result[name],
            name + " full combination",
        )
    print(
        "All 20 outputs match the pinned TransitChecks changes plus the new directions patch."
    )
    return result


def compare(tree, files):
    for path, contents in files.items():
        target = tree / path
        check(
            not target.exists()
            if contents is None
            else target.read_bytes() == contents,
            path,
        )
    print(len(files), "paths agree with this checkout.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--stairs", required=True, type=Path, help="original extracted StairMode kit"
    )
    p.add_argument("--checkout", type=Path, help="local OTP checkout to compare")
    p.add_argument("--variant", choices=("base", "mode", "both", "all"), default="both")
    p.add_argument(
        "--transit", type=Path, help="extracted TransitChecks kit, needed for all"
    )
    args = p.parse_args()
    if args.variant == "all" and not args.transit:
        p.error("--variant all requires --transit")
    builds = versions(args.stairs)
    if args.transit:
        builds["all"] = all_changes(args.transit, builds)
    if args.checkout:
        compare(args.checkout, builds[args.variant])
