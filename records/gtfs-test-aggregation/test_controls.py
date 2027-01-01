"""Break single pieces of the saved evidence. The ordinary checker must reject each change."""

import contextlib
import io
from pathlib import Path
import runpy
import tempfile
from zipfile import ZipFile

BASE = Path(__file__).resolve().parent
V = runpy.run_path(str(BASE / "verify.py"))
G = runpy.run_path(str(BASE / "check_guard.py"))


def mutate(files, name, before, after):
    old = files[name]
    if before not in old:
        raise AssertionError((name, before))
    return {**files, name: old.replace(before, after, 1)}


def reject(name, check):
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            check()
    except ValueError:
        print("Rejected", name)
        return
    raise AssertionError("Accepted changed evidence: " + name)


def main():
    folder = BASE / "evidence"
    with ZipFile(folder / "runs.zip") as archive:
        source = {s: archive.read(s) for s in archive.namelist()}
    xml = next(s for s in source if s.endswith(".CurrencyAmountSchemaTest.xml"))
    controls = [
        ("old aggregate exit", "old-sentinel.status", b"0", b"1"),
        ("fixed aggregate exit", "fixed-sentinel.status", b"1", b"0"),
        (
            "old project identity",
            "selection-before.log",
            b"processor:tests => project :tests",
            b"processor:tests => project :processor:tests",
        ),
        (
            "control project identity",
            "fixed-sentinel.log",
            b"notices:tests => project :processor:notices:tests",
            b"notices:tests => project :tests",
        ),
        ("marker in direct XML", xml, b"LOCAL_AGGREGATE_SENTINEL", b"other"),
        (
            "marker in aggregate",
            "caught-class.html",
            b"LOCAL_AGGREGATE_SENTINEL",
            b"other",
        ),
        (
            "mutated aggregate count",
            "fixed-sentinel.html",
            b'counter">1355<',
            b'counter">1354<',
        ),
        (
            "skipped method",
            "fixed-clean.log",
            b"testValidCurrencyUSD PASSED",
            b"testValidCurrencyUSD SKIPPED",
        ),
        (
            "unrelated replacement",
            "fixed-clean.log",
            b"testValidCurrencyUSD PASSED",
            b"inventedMethod PASSED",
        ),
        ("substituted XML method", xml, b"testValidCurrencyISK", b"unknownMethod"),
    ]
    with tempfile.TemporaryDirectory() as tmp:
        copy = Path(tmp) / "example.zip"
        for name, *edit in controls:
            with ZipFile(copy, "w") as altered:
                for key, value in mutate(source, *edit).items():
                    altered.writestr(key, value)
            reject(name, lambda: V["evaluate"](copy))
    actual = (folder / "guard-before.log").read_text()
    reject(
        "guard returned success", lambda: G["parse"](0, actual, (1, 19, G["WRONG"], []))
    )
    reject(
        "silent guard",
        lambda: G["parse"](1, actual.replace(G["WRONG"], ""), (1, 19, G["WRONG"], [])),
    )
    print(f"{len(controls) + 2} independent changes rejected.")


if __name__ == "__main__":
    main()
