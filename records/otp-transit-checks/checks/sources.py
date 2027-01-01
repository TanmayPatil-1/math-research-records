"""Reconstruct this set of pinned OTP diffs in memory and compare all eight combinations."""

import argparse
from collections import defaultdict
from hashlib import sha1, sha256
import json
from pathlib import Path
import re
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
PATCH = ROOT / "patches"
KEYS = {"L": "landing", "C": "closures", "S": "mode"}
ARMS = ("base", "L", "C", "S", "LC", "LS", "CS", "LCS")
GUIDE = "doc/user/Accessibility.md"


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


def variants():
    inventory = json.loads((PATCH / "sources.json").read_bytes())
    check(
        inventory["revision"] == "127720170ecc3486057053b4146a1c3be82bbdc0"
        and inventory["tree"] == "91be9bb3d38139f6497eddfff994cd0d1ef34fb6",
        "OTP revision",
    )
    paths = inventory["paths"]
    check(len(paths) == 14 and GUIDE in paths, "expected sources")
    originals = {}
    with ZipFile(PATCH / "base.zip") as z:
        check(len(z.namelist()) == len(set(z.namelist())) == 13, "base ZIP")
        check(
            set(z.namelist()) == {n for n, v in paths.items() if v["base"] is not None},
            "base paths",
        )
        for name, meta in paths.items():
            check(
                not Path(name).is_absolute() and ".." not in Path(name).parts,
                "unsafe source name",
            )
            originals[name] = z.read(name) if meta["base"] else None
            check(
                (None if originals[name] is None else digest(originals[name]))
                == meta["base"],
                name,
            )
    changes = {}
    for key in (*KEYS.values(), "integrated", "accessibility-guide"):
        data = (PATCH / (key + ".patch")).read_bytes()
        check(digest(data) == inventory["diffs"][key], key)
        changes[key] = parse(key, data, originals)
    check(set(changes["accessibility-guide"]) == {GUIDE}, "guide scope")
    check(set(changes["integrated"]) == set(originals) - {GUIDE}, "combined scope")

    def combine(keys):
        hunks = defaultdict(list)
        for key in keys:
            for name, edits in changes[key].items():
                hunks[name].extend(edits)
        return {
            name: apply_hunks(raw or b"", hunks[name]) if name in hunks else raw
            for name, raw in originals.items()
        }

    builds = {
        arm: combine(() if arm == "base" else (KEYS[k] for k in arm)) for arm in ARMS
    }
    check(builds["LCS"] == combine(["integrated"]), "separate vs combined diffs")
    revision = combine(["integrated", "accessibility-guide"])
    check(
        {n: digest(raw) for n, raw in revision.items()}
        == {n: v["result"] for n, v in paths.items()},
        "combined output",
    )
    return builds, revision


def outputs():
    """All 13 integrated files and the separately corrected guide."""
    return variants()[1]


def signature(files):
    return digest(
        json.dumps(
            {n: digest(raw) if raw is not None else None for n, raw in files.items()},
            sort_keys=True,
            separators=(",", ":"),
        ).encode()
    )


def check_checkout(tree, arm, guide=False):
    builds, revision = variants()
    expected = dict(builds[arm])
    if guide:
        expected[GUIDE] = revision[GUIDE]
    for name, raw in expected.items():
        f = tree / name
        check(f.read_bytes() == raw if raw is not None else not f.exists(), name)
    return signature(expected)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--checkout", type=Path, help="also compare the files in a local checkout"
    )
    p.add_argument("--arm", choices=ARMS, default="LCS")
    p.add_argument(
        "--guide",
        action="store_true",
        help="expect the separate documentation patch too",
    )
    a = p.parse_args()
    for arm, files in variants()[0].items():
        print(arm, signature(files))
    if a.checkout:
        print("Local files agree.", check_checkout(a.checkout, a.arm, a.guide))
