"""Read this specific pinned unified diff in memory, checking every input and output byte.

No path in the diff is ever used to write to disk. New builds should use git apply.
"""

from hashlib import sha256
import json
from pathlib import Path
import re
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]


def check(value, message):
    if not value:
        raise ValueError(message)


def digest(raw):
    return sha256(raw).hexdigest()


def apply_file(lines, initial):
    original = initial.splitlines(keepends=True)
    out = []
    pos = 0
    markers = [i for i, r in enumerate(lines) if r.startswith(b"@@ ")]
    check(markers, "hunks")
    for start, end in zip(markers, markers[1:] + [len(lines)]):
        m = re.match(rb"@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@", lines[start])
        check(m is not None, "hunk header")
        old, count, new, amount = [
            int(x if x is not None else b"1") for x in m.groups()
        ]
        offset = old - 1 if count else old
        check(pos <= offset <= len(original), "overlap")
        out.extend(original[pos:offset])
        pos = offset
        check(len(out) == new - 1, "target offset")
        for line in lines[start + 1 : end]:
            mark = line[:1]
            check(mark in (b"+", b" ", b"-"), "unexpected diff marker")
            if mark != b"+":
                check(
                    pos < len(original) and original[pos] == line[1:],
                    "wrong original content",
                )
                pos += 1
            if mark != b"-":
                out.append(line[1:])
        check(pos == offset + count and len(out) == new - 1 + amount, "line counts")
    out.extend(original[pos:])
    return b"".join(out)


def rebuild():
    path = ROOT / "patches"
    sources = json.loads((path / "sources.json").read_bytes())
    lines = (path / "mode.patch").read_bytes().splitlines(keepends=True)
    marks = [i for i, x in enumerate(lines) if x.startswith(b"diff --git ")]
    check(len(marks) == 4 and marks[0] == 0, "file count")
    outputs = {}
    with ZipFile(path / "base.zip") as archive:
        check(
            set(archive.namelist()) == {k for k, r in sources.items() if r["before"]},
            "base members",
        )
        for start, end in zip(marks, marks[1:] + [len(lines)]):
            h = re.fullmatch(rb"diff --git a/(\S+) b/\1\n", lines[start])
            check(h is not None, "file metadata")
            name = h.group(1).decode()
            check(name in sources and name not in outputs, name)
            expected = sources[name]
            original = archive.read(name) if expected["before"] else b""
            check(
                not expected["before"] or digest(original) == expected["before"],
                name + " input",
            )
            result = apply_file(lines[start + 1 : end], original)
            check(digest(result) == expected["after"], name + " output")
            outputs[name] = result
    check(set(sources) == set(outputs), "all files")
    check(
        b"<otp.serialization.version.id>303</otp.serialization.version.id>"
        in outputs["pom.xml"],
        "graph serialization",
    )
    return outputs


if __name__ == "__main__":
    for name, raw in rebuild().items():
        print(digest(raw), name)
