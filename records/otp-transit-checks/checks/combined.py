"""Check fresh integrated results against receipts and the standalone passenger and street replays."""

import argparse
import gzip
from hashlib import sha256
import json
import lzma
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def digest(data):
    return sha256(data).hexdigest()


def require(condition, why):
    if not condition:
        raise ValueError(why)


def read(path):
    data = path.read_bytes()
    if path.suffix == ".gz":
        return gzip.decompress(data)
    if path.suffix == ".xz":
        return lzma.decompress(data)
    return data


def canonical(obj):
    return (
        json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
        + "\n"
    ).encode()


def compare(berlin, stairs, fresh=None):
    receipt = json.loads((ROOT / "evidence/combined.json").read_bytes())
    wanted = {}

    def expect(key, data):
        require(key not in wanted, key)
        wanted[key] = digest(data)
        if fresh is not None:
            require(read(fresh / key) == data, "different fresh output " + key)

    for arm in ("before", "after"):
        original = berlin / "evidence" / arm
        prefix = "combined-matrix/" + arm + "/"
        for key in ("templates.csv", "crossing.tsv", "build.json"):
            expect(prefix + key, read(original / key))
        matrix = read(original / "matrix.csv.xz")
        require(len(matrix.splitlines()) == 93185, arm + " station matrix size")
        expect(prefix + "matrix.csv", matrix)
        prefix = "combined-outages/" + arm + "/"
        expect(prefix + "build.json", read(original / "connection-build.json"))
        expect(prefix + "outages.json.gz", read(original / "outages.json.gz"))
    print(
        "Both sets of 93,184 street cases and both two-trip outage replays agree with the receipts."
    )
    for name in ("legs.csv", "matrix.csv", "responses.csv", "scope.json"):
        expect(
            "combined-service/evidence/" + name,
            read(berlin / "service/evidence" / name),
        )
    service = "combined-service/service.gtfs.zip"
    projected = "f209084cb52ad8ecf1ca3f1ce6821b113e3d681120e029e42db28e73980e68f5"
    require(
        projected in (berlin / "service/VERIFICATION.md").read_text(encoding="utf8"),
        "projected schedule",
    )
    wanted[service] = projected
    if fresh is not None:
        require(
            digest((fresh / service).read_bytes()) == projected, "fresh service ZIP"
        )
    print("The service-day projection digest and all normalized service tables agree.")
    fine = json.loads(read(stairs / "field/sensitivity/replies.json.gz"))
    total = 0
    arm_receipt = json.loads((stairs / "tests/regular-patched.json").read_bytes())
    for name in ("mode", "mode-trace"):
        cases = json.loads(read(stairs / "field/evidence" / (name + ".json.gz")))
        cases.update({"fine-" + k: v for k, v in fine[name].items()})
        normalized = canonical(cases)
        require(
            arm_receipt[name]
            == {"queries": len(cases), "canonical_sha256": digest(normalized)},
            name,
        )
        expect("combined-stairs/" + name + ".json.gz", normalized)
        total += len(cases)
    require(total == 2283, "S5 count")
    expect("combined-stairs/replies.json", read(stairs / "tests/regular-patched.json"))
    require(
        len(receipt) == 20 and receipt == wanted,
        [(k, v) for k, v in wanted.items() if receipt.get(k) != v],
    )
    print("Matched 2,283 S5 responses with the isolated stair patch.")
    if fresh:
        print("Matched all 20 fresh outputs including the projected service-day ZIP.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--berlin", required=True, type=Path, help="extracted BerlinLifts directory"
    )
    p.add_argument(
        "--stairs", required=True, type=Path, help="extracted StairMode directory"
    )
    p.add_argument(
        "--fresh",
        type=Path,
        help="parent of combined-matrix, combined-outages, combined-service and combined-stairs",
    )
    args = p.parse_args()
    compare(args.berlin, args.stairs, args.fresh)
