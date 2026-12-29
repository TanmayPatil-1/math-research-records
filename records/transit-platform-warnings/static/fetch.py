"""Download the public sources for a local replay. Never runs downloaded files."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from tempfile import NamedTemporaryFile
from urllib.request import urlopen


def retrieve(item, dest):
    digest = item["sha256"]
    if dest.exists():
        with dest.open("rb") as f:
            h = sha256()
            for block in iter(lambda: f.read(1 << 20), b""):
                h.update(block)
        if h.hexdigest() != digest:
            raise ValueError(f"Refusing to replace a different file: {dest}")
        print("Verified cached", dest)
        return
    h = sha256()
    size = 0
    temp = None
    try:
        with NamedTemporaryFile("wb", dir=dest.parent, delete=False) as out:
            temp = Path(out.name)
            with urlopen(item["url"], timeout=90) as response:
                if not response.url.startswith("https://"):
                    raise ValueError("HTTPS required")
                for block in iter(lambda: response.read(1 << 20), b""):
                    size += len(block)
                    if size > 80 * 1024**2:
                        raise ValueError("Unexpected size")
                    out.write(block)
                    h.update(block)
        if h.hexdigest() != digest:
            raise ValueError(f"Source has changed: {item['url']}. Expected {digest}, got {h.hexdigest()}")
        # Create a new file at the final name only after the digest check passes.
        dest.hardlink_to(temp)
        print("Downloaded and verified", dest)
    finally:
        if temp is not None:
            temp.unlink(missing_ok=True)


def main():
    src = json.loads(Path(__file__).with_name("sources.json").read_bytes())
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--jar", action="store_true", help="Fetch the official 9.0.1 CLI")
    parser.add_argument("--all", action="store_true", help="Fetch all four schedules")
    parser.add_argument("--snapshot", choices=[r["id"] for r in src["snapshots"]])
    args = parser.parse_args()
    if not (args.jar or args.all or args.snapshot):
        parser.error("Choose --jar, --all or --snapshot")
    args.folder.mkdir(parents=True, exist_ok=True)
    if args.jar:
        retrieve(src["jar"], args.folder / "validator.jar")
    for item in src["snapshots"]:
        if args.all or args.snapshot == item["id"]:
            retrieve(item, args.folder / (item["id"] + ".zip"))


if __name__ == "__main__":
    main()
