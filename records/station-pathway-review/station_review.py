#!/usr/bin/env python3
"""Review three GTFS station tables locally. No timetable or network access."""

import argparse
from decimal import Context, Decimal
import json
import os
from pathlib import Path
import re
import stat
import sys
from typing import NamedTuple
from zipfile import BadZipFile, ZIP_DEFLATED, ZIP_STORED, ZipFile
import zlib


MIB = 1024 * 1024
MAX_ARCHIVE = 512 * MIB
MAX_MEMBER = 32 * MIB
MAX_TOTAL = 64 * MIB
MAX_ENTRIES = 10_000
MAX_ROWS = 250_000
MAX_COLUMNS = 512
MAX_FIELD = 65_536
MAX_ID = 4_096
MAX_INDEX = 48
TRIM = " \t\r\n"
REQUIRED = {
    "stops.txt": ("stop_id",),
    "pathways.txt": ("pathway_id", "from_stop_id", "to_stop_id", "pathway_mode"),
    "levels.txt": ("level_id", "level_index"),
}
IDS = {
    "stops.txt": ("stop_id", "level_id"),
    "pathways.txt": ("pathway_id", "from_stop_id", "to_stop_id"),
    "levels.txt": ("level_id",),
}
OPTIONAL = ("pathways.txt", "levels.txt")


class ReviewError(ValueError):
    """An input could not be assessed with these rules."""


class Level(NamedTuple):
    text: str
    index: Decimal


class Stop(NamedTuple):
    kind: str
    level: Level | None


def _members(archive):
    """Select root tables by their original names before reading any member."""
    if len(archive.infolist()) > MAX_ENTRIES:
        raise ReviewError("ZIP contains more than 10,000 entries.")
    selected = {}
    total = 0
    for entry in archive.infolist():
        raw = entry.orig_filename
        name = raw.split("\0", 1)[0].replace("\\", "/").rstrip("/")
        name = name.rsplit("/", 1)[-1].strip(TRIM).lower()
        if name not in REQUIRED:
            continue
        if raw != name:
            raise ReviewError(f"Use exactly {name} at the ZIP root.")
        if name in selected:
            raise ReviewError(f"ZIP contains duplicate entries for {name}.")
        mode = stat.S_IFMT(entry.external_attr >> 16)
        unix_special = entry.create_system == 3 and mode not in (0, stat.S_IFREG)
        if entry.external_attr & 0x10 or unix_special:
            raise ReviewError(f"{name} must be a regular file.")
        if entry.flag_bits & 1 or entry.compress_type not in (ZIP_STORED, ZIP_DEFLATED):
            raise ReviewError(f"{name} must use store or deflate compression without encryption.")
        if entry.file_size > MAX_MEMBER:
            raise ReviewError(f"{name} exceeds the uncompressed 32 MiB limit.")
        total += entry.file_size
        if total > MAX_TOTAL:
            raise ReviewError("Selected tables exceed the combined uncompressed 64 MiB limit.")
        selected[name] = entry
    if "stops.txt" not in selected:
        raise ReviewError("Missing stops.txt at the ZIP root.")
    return selected


# csv.reader(strict=True) still accepts bare quotes in unquoted fields. Match
# one complete field and its separator so a newline in quotes remains data.
# The two quoted alternatives are disjoint. Possessive repeats never backtrack.
_CELL = re.compile(
    r'(?:"(?P<quoted>(?:[^"]++|"")*+)"|(?P<plain>[^",\r\n]*+))'
    r'(?P<end>,|\r\n?|\n|\Z)'
)


def _records(text, name):
    """Yield logical record numbers and trimmed CSV fields, starting at the header."""
    position = record = 0
    while position < len(text):
        if text[position] in "\r\n":
            position += 1
            continue
        record += 1
        if record > MAX_ROWS + 1:
            raise ReviewError(f"{name} exceeds 250,000 data records.")
        fields = []
        while True:
            if len(fields) >= MAX_COLUMNS:
                raise ReviewError(f"{name} record {record} exceeds 512 columns.")
            cell = _CELL.match(text, position)
            if cell is None:
                raise ReviewError(f"{name} record {record} has malformed CSV quoting.")
            if cell.start("quoted") >= 0:
                value = cell["quoted"].replace('""', '"')
            else:
                value = cell["plain"]
            if len(value) > MAX_FIELD:
                raise ReviewError(f"{name} record {record} has a field over 65,536 characters.")
            fields.append(value.strip(TRIM))
            position = cell.end()
            if cell["end"] != ",":
                break
        yield record, fields


def _read_text(archive, entry):
    name = entry.filename
    try:
        data = archive.read(entry)  # Reading to EOF also checks the ZIP member CRC.
    except (BadZipFile, EOFError, RuntimeError, zlib.error):
        raise ReviewError(f"Cannot read {name}. Check ZIP compression and CRC.") from None
    if len(data) != entry.file_size:
        raise ReviewError(f"Uncompressed size mismatch for {name}.")
    try:
        text = data.decode("utf-8-sig")
    except UnicodeDecodeError:
        raise ReviewError(f"{name} is not valid UTF-8.") from None
    if "\0" in text:
        raise ReviewError(f"{name} contains a NUL character.")
    return text


def _rows(archive, entry):
    """Validate each table before its records contribute to the report."""
    if entry is None:
        return
    name = entry.filename
    records = _records(_read_text(archive, entry), name)
    _, columns = next(records, (0, []))
    if not columns or "" in columns or len(set(columns)) != len(columns):
        raise ReviewError(f"{name} requires a header with unique, nonempty column names.")
    required = REQUIRED[name]
    for key in required:
        if key not in columns:
            raise ReviewError(f"{name} is missing the required column {key}.")
    id_columns = [key for key in IDS[name] if key in columns]
    primary = required[0]
    seen = set()
    for record, values in records:
        where = f"{name} record {record}"
        if len(columns) != len(values):
            raise ReviewError(f"{where} has {len(values)} fields. Expected {len(columns)}.")
        row = dict(zip(columns, values, strict=True))
        for key in required:
            if not row[key]:
                raise ReviewError(f"{where} requires a nonempty {key}.")
        for key in id_columns:
            if len(row[key]) > MAX_ID:
                raise ReviewError(f"{where} has a {key} over 4,096 characters.")
        if row[primary] in seen:
            raise ReviewError(f"{where} repeats a {primary}.")
        seen.add(row[primary])
        yield record, row


def _levels(rows):
    levels = {}
    for number, row in rows:
        text = row["level_index"]
        if len(text) > MAX_INDEX or not re.fullmatch(
            r"[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)", text
        ):
            raise ReviewError(
                f"levels.txt record {number} requires a plain decimal level_index "
                "of at most 48 characters."
            )
        levels[row["level_id"]] = Level(text, Decimal(text))
    return levels


def _stops(rows, levels, has_levels):
    stops = {}
    for number, row in rows:
        kind = row.get("location_type") or "0"
        if kind not in {"0", "1", "2", "3", "4"}:
            raise ReviewError(f"stops.txt record {number} requires location_type 0 to 4.")
        key = row.get("level_id", "")
        if key and has_levels and key not in levels:
            raise ReviewError(f"stops.txt record {number} refers to an unknown level_id.")
        stops[row["stop_id"]] = Stop(kind, levels.get(key))
    return stops


def _integer(row, number, key):
    text = row.get(key, "")
    if not text:
        return None
    signed = key == "stair_count"
    pattern = r"[+-]?[0-9]+" if signed else r"[0-9]+"
    if re.fullmatch(pattern, text):
        # Keep long, zero-padded values out of Python's integer digit limit.
        digits = text.lstrip("+-0") or "0"
        if len(digits) <= 10:
            value = int(digits) * (-1 if text.startswith("-") else 1)
            if -(2**31) <= value < 2**31:
                return value
    kind = "signed" if signed else "nonnegative"
    raise ReviewError(f"pathways.txt record {number} requires a {kind} 32-bit integer for {key}.")


def _pathways(rows, stops, counts):
    findings = []
    # Subtracting 48 integer digits and 47 fractional digits can need more
    # than Decimal's default precision. Use a private context for exact gaps.
    exact = Context(prec=2 * MAX_INDEX + 1)
    for number, row in rows:
        counts["pathways"] += 1
        mode = row["pathway_mode"]
        if mode not in {"1", "2", "3", "4", "5", "6", "7"}:
            raise ReviewError(f"pathways.txt record {number} requires pathway_mode 1 to 7.")
        for end in ("from_stop_id", "to_stop_id"):
            if row[end] not in stops:
                raise ReviewError(f"pathways.txt record {number} has an unknown {end}.")
        a = stops[row["from_stop_id"]]
        b = stops[row["to_stop_id"]]
        count = _integer(row, number, "stair_count")
        duration = _integer(row, number, "traversal_time")
        rules = []
        if mode == "2":
            counts["stairs"] += 1
            if count in (None, 0):
                rules.append("STAIR_COUNT")
        if mode == "5":
            counts["elevators"] += 1
            if any(stop.kind in {"2", "3", "4"} and stop.level is not None for stop in (a, b)):
                rules.append("LANDING")
                if a.level and b.level and not duration:
                    gap = exact.subtract(a.level.index, b.level.index).copy_abs()
                    if gap > 1:
                        rules.append("GAP")
        for rule in rules:
            findings.append(
                {
                    "rule": rule,
                    "record": number,
                    "pathway_id": row["pathway_id"],
                    "from_stop_id": row["from_stop_id"],
                    "to_stop_id": row["to_stop_id"],
                    "from_level": a.level.text if a.level else "",
                    "to_level": b.level.text if b.level else "",
                }
            )
    return findings


def review(path: str | os.PathLike) -> dict:
    """Read a regular local GTFS ZIP and return station-review/1 or raise ReviewError."""
    source = Path(path)
    try:
        info = source.stat()
        if not stat.S_ISREG(info.st_mode):
            raise ReviewError("Choose a regular local ZIP file.")
        if info.st_size > MAX_ARCHIVE:
            raise ReviewError("ZIP exceeds the 512 MiB archive limit.")
        with ZipFile(source) as archive:
            entries = _members(archive)
            levels = _levels(_rows(archive, entries.get("levels.txt")))
            stops = _stops(_rows(archive, entries["stops.txt"]), levels, "levels.txt" in entries)
            counts = dict(stops=len(stops), pathways=0, levels=len(levels), stairs=0, elevators=0)
            findings = _pathways(_rows(archive, entries.get("pathways.txt")), stops, counts)
    except (BadZipFile, UnicodeError, NotImplementedError, EOFError):
        raise ReviewError("Cannot read the ZIP directory. Check the archive format.") from None
    except OSError:
        raise ReviewError("Cannot open or read the local ZIP file.") from None
    return {
        "format": "station-review/1",
        "counts": counts,
        "unavailable": [name for name in OPTIONAL if name not in entries],
        "findings": findings,
    }


def _write(report, destination):
    json.dump(report, destination, ensure_ascii=False, indent=2)
    destination.write("\n")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("feed", type=Path, help="local GTFS Schedule ZIP")
    parser.add_argument("--output", type=Path, metavar="NEW_FILE", help="create a new JSON file")
    args = parser.parse_args(argv)
    try:
        report = review(args.feed)
        if "pathways.txt" in report["unavailable"]:
            print("No pathway assessment was possible. Missing pathways.txt.", file=sys.stderr)
        if args.output is None:
            _write(report, sys.stdout)
        else:
            with args.output.open("x", encoding="utf-8", newline="\n") as destination:
                _write(report, destination)
    except ReviewError as error:
        print(f"Review failed. {error}", file=sys.stderr)
        return 2
    except FileExistsError:
        print("Output already exists. Choose a new file.", file=sys.stderr)
        return 1
    except OSError:
        print("Could not write the JSON report.", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", newline="\n")
    raise SystemExit(main())
