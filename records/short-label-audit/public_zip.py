"""Rebuild the offline kit from this checkout without changing the record."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED


def main():
    root = Path(__file__).resolve().parent
    manifest = "VALIDATION-SHA256SUMS"
    names = {manifest, "NOTICE.md", "LICENSE-CODE", "LICENSE-NOTES",
             "START.md", "LICENSE-YEUNG"}
    for row in (root / manifest).read_text(encoding="utf-8").splitlines():
        digest, name = row.split("  ", 1)
        src = root / name
        if (name in names or not src.resolve().is_relative_to(root)
                or src.is_symlink() or ".." in src.parts or Path(name).is_absolute()
                or sha256(src.read_bytes()).hexdigest() != digest):
            raise ValueError(f"Invalid or changed file: {name}")
        names.add(name)
    if len(names) != 38:
        raise ValueError("Unexpected number of members")
    dst = Path("macedon-labels.zip")
    with ZipFile(dst, "x") as archive:
        for name in sorted(names):
            info = ZipInfo("macedon-labels/" + name, (2026, 12, 28, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, (root / name).read_bytes(),
                             compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(dst) as archive:
        for name in sorted(names):
            if archive.read("macedon-labels/" + name) != (root / name).read_bytes():
                raise ValueError(f"Incorrect archive member: {name}")
    print(sha256(dst.read_bytes()).hexdigest(), dst.name, sep="  ")


if __name__ == "__main__":
    main()
