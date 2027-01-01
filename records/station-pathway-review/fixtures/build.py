"""Build the fictional review cases without importing either reviewer."""

import argparse
from dataclasses import dataclass
from io import BytesIO
import json
from pathlib import Path
import sys
import warnings
from zipfile import ZIP_DEFLATED, ZIP_STORED, ZipFile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from demo_source import archive, demo, csv_table  # noqa: E402


@dataclass(frozen=True)
class Example:
    name: str
    purpose: str
    raw: bytes
    expected: dict | None


def report(counts, findings=(), absent=()):
    """Only format the manually supplied values. No inspection of source tables."""
    return {
        "format": "station-review/1",
        "counts": dict(zip(("stops", "pathways", "levels", "stairs", "elevators"), counts, strict=True)),
        "unavailable": list(absent),
        "findings": [
            dict(zip(("rule", "record", "pathway_id", "from_stop_id", "to_stop_id", "from_level", "to_level"),
                     fields, strict=True)) for fields in findings
        ],
    }


def tables(stops, pathways=None, levels=None, *, extra=(), deflate=False):
    entries = [("stops.txt", stops)]
    if pathways is not None:
        entries.append(("pathways.txt", pathways))
    if levels is not None:
        entries.append(("levels.txt", levels))
    entries.extend(extra)
    return archive(entries, ZIP_DEFLATED if deflate else ZIP_STORED)


ST = "stop_id,location_type,level_id\n"
PT = "pathway_id,from_stop_id,to_stop_id,pathway_mode"
LV = "level_id,level_index\n"
STOPS = ST + "a,2,L\nb,0,H\n"
LEVELS = LV + "L,0\nH,2\n"
PATH = PT + "\nx,a,b,5\n"
ALL_ABSENT = ("pathways.txt", "levels.txt")
LEVELS_ABSENT = ("levels.txt",)
COUNT, LAND, GAP = "STAIR_COUNT", "LANDING", "GAP"


def accepted():
    yield Example("demo", "Complete fictional GTFS schedule with three connected stations.",
                  demo(), json.loads((HERE / "demo.expected.json").read_bytes()))

    yield Example("zero-count", "Compare absent and zero stair counts with both signs and non-stair modes.",
        tables(STOPS, PT + ",stair_count,traversal_time\n"
               "blank,a,b,2,,12\nzero,a,b,2,0,12\nplus,a,b,2,+000,12\nminus,b,a,2,-0,12\n"
               "up,a,b,2,+19,12\ndown,b,a,2,-19,12\nwalk,a,b,1,0,12\n", LEVELS),
        report((2, 7, 2, 6, 0), [
            (COUNT, 2, "blank", "a", "b", "0", "2"),
            (COUNT, 3, "zero", "a", "b", "0", "2"),
            (COUNT, 4, "plus", "a", "b", "0", "2"),
            (COUNT, 5, "minus", "b", "a", "2", "0"),
        ]))

    yield Example("roles", "Test stop types, one known endpoint, equal levels and no implicit parent level.",
        tables("stop_id,location_type,parent_station,level_id\n"
               "P,1,,T\nz,0,P,\na,,P,L\nb,0,P,H\nu,2,P,\ng,3,P,H\nd,4,a,H\nx,2,P,L\n"
               "q,4,a,\n",
               PT + ",traversal_time\n"
               "platforms,a,b,5,\nparent,P,a,5,\nmissing,u,a,5,\nequal,g,b,5,\n"
               "one-side,g,z,5,\nboarding,z,d,5,\nsecond,a,g,5,000\n"
               "entrance,x,b,5,\nboth,d,x,5,004\nno-inherit,q,b,5,\n", LEVELS + "T,9\n"),
        report((9, 10, 3, 0, 10), [
            (LAND, 5, "equal", "g", "b", "2", "2"),
            (LAND, 6, "one-side", "g", "z", "2", ""),
            (LAND, 7, "boarding", "z", "d", "", "2"),
            (LAND, 8, "second", "a", "g", "0", "2"),
            (GAP, 8, "second", "a", "g", "0", "2"),
            (LAND, 9, "entrance", "x", "b", "0", "2"),
            (GAP, 9, "entrance", "x", "b", "0", "2"),
            (LAND, 10, "both", "d", "x", "2", "0"),
        ]))

    # Index strings differ from 1 only at the last allowed character.
    below = "0." + "9" * 46
    above = "1." + "0" * 45 + "1"
    yield Example("exact-gap", "Keep all 48 characters and compare just below, at and just above a unit.",
        tables(ST + "z,3,Z\ns,3,S\nt,3,T\nu,3,U\n",
               PT + ",traversal_time\n"
               "below,z,s,5,\nunit,z,t,5,0\nabove,z,u,5,000\nreverse,u,z,5,\ntimed,z,u,5,001\n",
               LV + "Z,-0.\nS," + below + "\nT,+1.00\nU," + above + "\n"),
        report((4, 5, 4, 0, 5), [
            (LAND, 2, "below", "z", "s", "-0.", below),
            (LAND, 3, "unit", "z", "t", "-0.", "+1.00"),
            (LAND, 4, "above", "z", "u", "-0.", above),
            (GAP, 4, "above", "z", "u", "-0.", above),
            (LAND, 5, "reverse", "u", "z", above, "-0."),
            (GAP, 5, "reverse", "u", "z", above, "-0."),
            (LAND, 6, "timed", "z", "u", "-0.", above),
        ]))

    base = "90210345678901234567890123456789012345678900.25"
    one = "90210345678901234567890123456789012345678901.25"
    larger = "90210345678901234567890123456789012345678901.26"
    yield Example("large-index", "Compare fractional gaps around a very large index without rounding.",
        tables(ST + "a,2,A\nb,2,B\nc,2,C\n", PT + "\nunit,a,b,5\nmore,a,c,5\n",
               LV + f"A,{base}\nB,{one}\nC,{larger}\n"),
        report((3, 2, 3, 0, 2), [
            (LAND, 2, "unit", "a", "b", base, one),
            (LAND, 3, "more", "a", "c", base, larger),
            (GAP, 3, "more", "a", "c", base, larger),
        ]))

    yield Example("source-order", "Keep both explicitly directed rows and count a two-way record once.",
        tables(STOPS, PT + ",is_bidirectional,stair_count\n"
               "z,a,b,5,0,\n\na,b,a,5,0,\nq,b,a,2,1,\nr,b,a,2,1,-17\n", LEVELS),
        report((2, 4, 2, 2, 2), [
            (LAND, 2, "z", "a", "b", "0", "2"),
            (GAP, 2, "z", "a", "b", "0", "2"),
            (LAND, 3, "a", "b", "a", "2", "0"),
            (GAP, 3, "a", "b", "a", "2", "0"),
            (COUNT, 4, "q", "b", "a", "2", "0"),
        ]))

    yield Example("seven-modes", "Use every pathway mode and omit the optional stair_count column.",
        tables("stop_id\n01\n1\n", PT + "\n"
               "w,01,1,1\ns,01,1,2\nm,01,1,3\ne,01,1,4\nl,01,1,5\ng,01,1,6\nx,01,1,7\n"),
        report((2, 7, 0, 1, 1), [(COUNT, 3, "s", "01", "1", "", "")], LEVELS_ABSENT))

    yield Example("missing-levels", "Level references alone do not establish an index.",
        tables(STOPS, PT + "\nl,a,b,5\ns,b,a,2\n"),
        report((2, 2, 0, 1, 1), [(COUNT, 3, "s", "b", "a", "", "")], LEVELS_ABSENT))

    yield Example("missing-pathways", "The level table exists but no pathway assessment is possible.",
        tables(STOPS, None, LEVELS), report((2, 0, 2, 0, 0), absent=("pathways.txt",)))

    yield Example("stops-only", "Both optional files are absent. Ignore unrelated compressed schedule data.",
        tables(STOPS, extra=(("stop_times.txt", "trip_id,stop_id,stop_sequence\n01,a,1\n02,b,2\n"),
                             ("extras/notes.txt", "Synthetic test data.\n")), deflate=True),
        report((2, 0, 0, 0, 0), absent=ALL_ABSENT))

    yield Example("header-only", "Present header-only tables are different from missing tables.",
        tables("stop_id\na\nb\n", PT + "\r\n\r\n", LV), report((2, 0, 0, 0, 0)))

    yield Example("signed-bounds", "Accept signed count limits, leading zeros and the largest allowed duration.",
        tables(STOPS, PT + ",stair_count,traversal_time\n"
               "up,a,b,2,+2147483647,2147483647\ndown,b,a,2,-2147483648,1\n"
               "lift,a,b,5,,00002147483647\n",
               LEVELS),
        report((2, 3, 2, 2, 1), [(LAND, 4, "lift", "a", "b", "0", "2")]))

    # Commas, quotes and line endings in labels must not shift the logical record numbers.
    yield Example("quoted", "Deflated CSV with BOM, reordered fields, escaped quotes, line breaks and Unicode.",
        tables('\ufeff\r\n stop_name ,stop_id,\tlevel_id , location_type\r\n'
               '"East, ""Blue"" Hall\r\nPlatform", 001 , lower ,\t3\r\n'
               '"Dépôt & <West> 🚉", 1, upper\t, 0\r\n',
               '\ufeff\npathway_mode, pathway_id ,from_stop_id, to_stop_id ,signposted_as,stair_count,traversal_time\r\n'
               '1,walk,001,1,"A\nB\rC\r\nD",,2\r\n\r\n'
               ' 2 ,"  Stair, ""Étage"" ",\t1 ,001,"α, β", \t,\r\n'
               '5,"L💡",001,1,"Lift ""east""",,000',
               '\ufefflevel_index, level_id,level_name\r-.5, lower ,"Lower, hall"\r+1., upper ,West\r',
               deflate=True),
        report((2, 3, 2, 1, 1), [
            (COUNT, 3, 'Stair, "Étage"', "1", "001", "+1.", "-.5"),
            (LAND, 4, "L💡", "001", "1", "-.5", "+1."),
            (GAP, 4, "L💡", "001", "1", "-.5", "+1."),
        ]))

    yield Example("ascii-trim", "Keep a nonbreaking space in a quoted ID while trimming surrounding ASCII space.",
        tables('stop_id\n" 0007 "\n"\u00a00007"\n', PT + '\n" 009 ",0007,"\u00a00007",2'),
        report((2, 1, 0, 1, 0), [(COUNT, 2, "009", "0007", "\u00a00007", "", "")], LEVELS_ABSENT))

    yield Example("ordinary", "Complete, recognized inputs can produce no findings.",
        tables(ST + "a,0,L\nb,0,H\n", PT + ",stair_count\n"
               "stair,b,a,2,-22\nlift,a,b,5,\nwalk,b,a,1,\n", LEVELS),
        report((2, 3, 2, 1, 1)))

    yield Example("scalar-limits", "Exactly 4,096 ID characters and 65,536 field characters include one non-BMP symbol.",
        tables("stop_id,stop_name\n" + ("i" * 4095 + "🚉,") + ("x" * 65535 + "🚉\n"), deflate=True),
        report((1, 0, 0, 0, 0), absent=ALL_ABSENT))

    yield Example("column-limit", "Exactly 512 fields are allowed in a record.",
        tables(csv_table("stop_id " + " ".join(f"column_{i}" for i in range(511)), [["A"] + [""] * 511]),
               deflate=True), report((1, 0, 0, 0, 0), absent=ALL_ABSENT))


def rejected():
    """Each small rejected example changes one assumption about the three tables."""
    def bad(name, purpose, *, stops=STOPS, paths=PATH, levels=LEVELS, extra=(), deflate=False):
        return Example(name, purpose, tables(stops, paths, levels, extra=extra, deflate=deflate), None)

    yield Example("missing-stops", "No stops.txt member.",
                  archive([("levels.txt", LEVELS), ("pathways.txt", PATH)]), None)
    yield Example("nested-stops", "The required stops table is inside a directory.",
                  archive([("region/stops.txt", STOPS)]), None)
    yield bad("nested-pathways", "A nested optional pathways file cannot be silently ignored.",
              paths=None, extra=(("region/pathways.txt", PATH),))
    yield bad("nested-levels", "A nested level table cannot be silently ignored.",
              levels=None, extra=(("region/levels.txt", LEVELS),))
    yield bad("mixed-case", "A watched file lacks the exact lowercase root name.",
              paths=None, extra=(("Pathways.txt", PATH),))
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", message="Duplicate name:.*", category=UserWarning)
        yield bad("duplicate-member", "Two watched members have the same root name.",
                  extra=(("levels.txt", LEVELS),))
    yield bad("latin1", "A watched label uses Latin-1 instead of UTF-8.",
              stops="stop_id,stop_name\na,Café\nb,Main\n".encode("latin-1"))

    yield bad("empty-table", "An optional table is present but lacks its header.", paths="")
    yield bad("empty-header", "One column name contains only ASCII whitespace.",
              stops="stop_id, \t\na,a\nb,b\n")
    yield bad("duplicate-header", "Two trimmed column names match.",
              stops="stop_id, stop_id \na,a\nb,b\n")
    yield bad("missing-stop-column", "The stops table lacks stop_id.", stops="stop_name\na\nb\n")
    yield bad("missing-mode-column", "The pathways table lacks pathway_mode.",
              paths="pathway_id,from_stop_id,to_stop_id\nx,a,b\n")
    yield bad("missing-index-column", "The level table lacks level_index.",
              levels="level_id,level_name\nL,Ground\nH,Upper\n")
    yield bad("short-record", "A quoted comment does not supply a missing field.",
              paths=PT + ',note\nx,a,b,2,"ok"\ny,a,b,5\n')
    yield bad("extra-record-field", "An unexpected trailing field changes row width.",
              paths=PT + "\nx,a,b,2,\n")
    yield bad("spaces-line", "A line with spaces is a record, even between valid rows.",
              stops="stop_id\na\n \t \nb\n")
    yield bad("quoted-empty", "A single quoted empty field is an empty ID record.",
              stops='stop_id\na\n""\nb\n')
    yield bad("comma-line", "Two empty fields are a record with a missing ID.",
              stops="stop_id,stop_name\na,A\n,\nb,B\n")
    yield bad("unterminated", "An opening field quote must have a closing quote.",
              paths=PT + ',note\nx,a,b,2,"First line\nSecond line\n')
    yield bad("bare-quote", "A quote cannot start in the middle of an unquoted field.",
              paths=PT + ',note\nx,a,b,2,First"line\n')
    yield bad("after-quote", "Text follows the closing field quote.",
              paths=PT + ',note\nx,a,b,2,"First"line\n')

    yield bad("duplicate-stop", "The stop ID is repeated after trimming.",
              stops=STOPS + "  a ,3,H\n")
    yield bad("duplicate-pathway", "Two logical rows reuse one pathway ID.",
              paths=PATH + "x,b,a,2\n")
    yield bad("duplicate-level", "A level ID is repeated with a different index.",
              levels=LEVELS + "L,3\n")
    yield bad("unknown-start", "The first endpoint has no matching stop.", paths=PT + "\nx,c,b,2\n")
    yield bad("unknown-end", "The second endpoint has no matching stop.", paths=PT + "\nx,a,c,1\n")
    yield bad("unknown-level", "An explicit stop level is absent from a supplied levels table.",
              levels=LV + "L,0\n")
    yield bad("blank-pathway", "The trimmed pathway ID is required.", paths=PT + "\n  ,a,b,2\n")
    yield bad("blank-end", "The second endpoint is empty on a non-stair row.", paths=PT + "\nx,a,,7\n")
    yield bad("blank-index", "Every supplied level must have an index.", levels=LV + "L,0\nH, \t\n")
    yield bad("blank-mode", "The required mode is empty.", paths=PT + "\nx,a,b,\n")
    yield bad("blank-level-id", "The level identifier is empty.", levels=LV + "L,0\n,2\n")

    for name, value in (("type-outside", "5"), ("type-leading", "03")):
        yield bad(name, "An explicit location_type must be a single digit from 0 to 4.",
                  stops=ST + f"a,{value},L\nb,0,H\n")
    for name, value in (("mode-zero", "0"), ("mode-eight", "8"), ("mode-leading", "05"),
                        ("mode-signed", "+2")):
        yield bad(name, "A pathway_mode must be a single digit from 1 to 7.",
                  paths=PT + f"\nx,a,b,{value}\n")
    for name, value in (("count-fraction", "2.5"), ("count-low", "-2147483649"),
                        ("count-high", "+2147483648"), ("count-units", "22 stairs")):
        yield bad(name, "A supplied stair_count must be a signed 32-bit integer.",
                  paths=PT + f",stair_count\nx,a,b,2,{value}\n")
    yield bad("count-walkway", "A malformed optional count on a walkway still fails parsing.",
              paths=PT + ",stair_count\nx,a,b,1,none\n")
    for name, value in (("time-negative", "-1"), ("time-positive-sign", "+1"),
                        ("time-high", "2147483648"), ("time-fraction", "3.0")):
        yield bad(name, "A supplied traversal_time needs nonnegative digits within the 32-bit bound.",
                  paths=PT + f",traversal_time\nx,a,b,5,{value}\n")
    for name, value in (("index-dot", "."), ("index-exponent", "1e1"), ("index-sign", "-"),
                        ("index-fraction", "1.2.3"), ("index-long", "1" * 49)):
        yield bad(name, "A supplied level_index needs a plain decimal of at most 48 characters.",
                  levels=LV + f"L,0\nH,{value}\n")
    yield bad("id-over", "A stop ID contains 4,097 Unicode scalar values.",
              stops=STOPS + ("x" * 4096 + "🚉,0,L\n"), deflate=True)
    yield bad("text-over", "A stop label contains 65,537 Unicode scalar values.",
              stops="stop_id,stop_name\na," + ("x" * 65536) + "🚉\nb,Main\n", deflate=True)
    yield bad("columns-over", "A header has 513 columns.",
              stops=csv_table("stop_id " + " ".join(f"column_{i}" for i in range(512)),
                              [["a"] + [""] * 512, ["b"] + [""] * 512]), deflate=True)


def json_bytes(data):
    return (json.dumps(data, ensure_ascii=False, indent=2) + "\n").encode("utf-8")


def assets():
    cases = {"format": "station-review-fixtures/1", "accepted": [], "rejected": []}
    result = {}
    for example in (*accepted(), *rejected()):
        name = example.name
        data_file = name + ".zip"
        if data_file in result:
            raise ValueError("Duplicate fixture name " + name)
        result[data_file] = example.raw
        metadata = {"name": name, "archive": data_file, "purpose": example.purpose}
        if example.expected is not None:
            metadata["expected"] = name + ".expected.json"
            result[metadata["expected"]] = json_bytes(example.expected)
            cases["accepted"].append(metadata)
        else:
            cases["rejected"].append(metadata)
    result["cases.json"] = json_bytes(cases)
    return result


def compression_only(first, second):
    """Allow different DEFLATE encodings only when the exact decoded records agree."""
    with ZipFile(BytesIO(first)) as a, ZipFile(BytesIO(second)) as b:
        left, right = a.infolist(), b.infolist()
        if len(left) != len(right) or not all(x.compress_type == ZIP_DEFLATED for x in left):
            return False
        for x, y in zip(left, right, strict=True):
            fields = ("filename", "compress_type", "date_time", "file_size", "CRC", "external_attr")
            if any(getattr(x, k) != getattr(y, k) for k in fields):
                return False
            if a.read(x) != b.read(y):
                return False
    return True


def verify(directory=HERE):
    expected = assets()
    found = {p.name for p in directory.iterdir() if p.suffix in (".zip", ".json")}
    if found != expected.keys():
        raise ValueError("Unexpected fixture inventory " + str(sorted(found ^ expected.keys())))
    alternative = []
    for name, raw in expected.items():
        recorded = (directory / name).read_bytes()
        if recorded == raw:
            continue
        if name.endswith(".zip") and compression_only(raw, recorded):
            alternative.append(name)
        else:
            raise ValueError("Rebuilt fixture differs from local evidence " + name)
    return alternative


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="Create a new fixture directory instead of checking local files.")
    args = parser.parse_args()
    root = args.output if args.output else HERE
    if args.output:
        created = assets()
        root.mkdir()
        for name, raw in created.items():
            (root / name).write_bytes(raw)
    alternative = verify(root)
    if alternative:
        print("Same decoded tables with different DEFLATE encoding in", ", ".join(alternative))
    print("Fixture checks passed.")


if __name__ == "__main__":
    main()
