"""Combine five pinned downloads with this verification kit. No network access is used."""

import argparse
from hashlib import sha256
from html.parser import HTMLParser
import json
from pathlib import Path, PurePosixPath
from urllib.parse import unquote, urlsplit
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parent
KITS = json.loads((ROOT / "evidence/kits.json").read_bytes())
START = "TransitChecks/checks/Start.html.in"
TOP = "TransitDesk"


def require(condition, label):
    if not condition:
        raise ValueError(label)


def sha(data):
    return sha256(data).hexdigest()


def clean(path):
    parsed = PurePosixPath(path)
    require(
        parsed.parts
        and not parsed.is_absolute()
        and ".." not in parsed.parts
        and str(parsed) == path
        and "\\" not in path
        and ":" not in path,
        path,
    )
    return path


def manifest(items):
    return "".join(sha(items[p]) + "  " + p + "\n" for p in sorted(items)).encode(
        "utf8"
    )


def read_manifest(raw):
    records = {}
    for line in raw.decode("utf-8").splitlines():
        expected, name = line.split("  ", 1)
        require(len(expected) == 64 and name not in records, "invalid digest line")
        records[clean(name)] = expected
    return records


def verify_folder(root, expected=None):
    root = root.resolve()
    sums = (root / "SHA256SUMS").read_bytes()
    if expected:
        require(sha(sums) == expected, root.name + " manifest version")
    contents = {"SHA256SUMS": sums}
    for name, digest in read_manifest(sums).items():
        f = root / name
        require(f.resolve().is_relative_to(root) and not f.is_symlink(), name)
        data = f.read_bytes()
        require(sha(data) == digest, name)
        contents[name] = data
    return contents


def archive_files(folder, downloads):
    """Open the exact known ZIP in memory. Inner fixture ZIPs stay opaque."""
    expected = KITS[folder]
    path = downloads / (folder + ".zip")
    require(
        path.stat().st_size == expected["archive_bytes"]
        and sha(path.read_bytes()) == expected["archive_sha256"],
        folder + " ZIP edition",
    )
    with ZipFile(path) as z:
        names = z.namelist()
        require(
            len(names) == len(set(names))
            and all(clean(p).startswith(folder + "/") for p in names),
            folder,
        )
        data = {p: z.read(p) for p in names}
    key = folder + "/SHA256SUMS"
    require(sha(data[key]) == expected["manifest_sha256"], key)
    index = read_manifest(data[key])
    require(
        {p.split("/", 1)[1]: sha(v) for p, v in data.items() if p != key} == index,
        folder + " payload",
    )
    return data


class Links(HTMLParser):
    def __init__(self):
        super().__init__()
        self.local = set()
        self.anchors = set()
        self.ids = set()

    def handle_starttag(self, tag, attrs):
        values = dict(attrs)
        if "id" in values:
            require(values["id"] not in self.ids, "duplicate element ID")
            self.ids.add(values["id"])
        for key in ("href", "src", "action"):
            if key not in values:
                continue
            url = urlsplit(values[key])
            if url.scheme == "data":
                continue
            if url.scheme or url.netloc:
                require(
                    tag == "a" and key == "href" and url.scheme == "https",
                    "external dependency",
                )
            elif url.path:
                self.local.add(clean(unquote(url.path)))
            elif url.fragment:
                self.anchors.add(unquote(url.fragment))


def check_start(items):
    require(items["Start.html"] == items[START], "start page differs")
    page = Links()
    page.feed(items["Start.html"].decode("utf8"))
    page.close()
    expected = {
        "StationReview/Review.html",
        "StairMode/field/view.html",
        "StairMode/field/inputs/s5.zip",
        "BostonDirections/Viewer.html",
        "BerlinLifts/Viewer.html",
        "LandingLevels/Viewer.html",
        "TransitChecks/patches/integrated.patch",
    }
    require(expected <= page.local, sorted(expected - page.local))
    require(page.anchors <= page.ids, sorted(page.anchors - page.ids))
    require(page.local <= items.keys(), sorted(page.local - items.keys()))
    return len(page.local)


def compose(downloads, output):
    items = {}
    for kit in KITS:
        items.update(archive_files(kit, downloads))
    items.update({"TransitChecks/" + k: v for k, v in verify_folder(ROOT).items()})
    items["Start.html"] = items[START]
    links = check_start(items)
    items["SHA256SUMS"] = manifest(items)
    with ZipFile(output, "x", compression=ZIP_DEFLATED, compresslevel=9) as z:
        for name, raw in sorted(items.items()):
            info = ZipInfo(TOP + "/" + clean(name), (2027, 1, 1, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, raw, compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(output) as z:
        require(
            len(z.infolist()) == len(items) and z.testzip() is None, "outer archive"
        )
        require(
            all(z.read(TOP + "/" + name) == raw for name, raw in items.items()),
            "bundle bytes",
        )
    print(
        len(items),
        "files,",
        links,
        "local start links,",
        output.stat().st_size,
        "bytes",
    )
    print(sha(output.read_bytes()), output.name)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--downloads",
        type=Path,
        required=True,
        help="folder of the five original ZIPs listed in evidence/kits.json",
    )
    p.add_argument("--out", type=Path, required=True, help="a new output ZIP")
    a = p.parse_args()
    compose(a.downloads, a.out)
