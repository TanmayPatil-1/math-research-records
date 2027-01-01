"""Verify the S5 and Bucharest experiments. No downloads or external services."""
import argparse
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import sys
from xml.etree import ElementTree
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import control
import engine
import itineraries
import mapdata
import probe
import project
import regional
import schedules
import stations
import validation
import view_data
from project import check, file_hash

INPUTS = HERE / "inputs"
EVIDENCE = HERE / "evidence"
REPLIES = (*engine.SCENARIOS, "original-trace", "mode-trace")
CONFIGS = ("direct", "mapped")
S5 = INPUTS / "s5.zip"
FIXTURE = INPUTS / "controls.zip"


def load(file):
    return json.loads(file.read_bytes())


def inventory():
    listed = {}
    for line in (HERE / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        expected, relative = line.split("  ", 1)
        name = HERE / relative
        check(name.resolve().is_relative_to(HERE) and relative not in listed, "manifest path")
        check(file_hash(name) == expected, f"hash mismatch {relative}")
        listed[relative] = expected
    check(listed, "empty manifest")


def agree(z1, z2):
    with ZipFile(z1) as first, ZipFile(z2) as second:
        check(sorted(first.namelist()) == sorted(second.namelist()), "different table lists")
        for n in first.namelist():
            check(first.read(n) == second.read(n), "different table " + n)


def byte_checks(sources):
    check(sources["otp"]["source_commit"] == control.COMMIT, "OTP revision")
    check(load(INPUTS / "variables.json") == dict(engine.tests(False)), "primary GraphQL variables")
    view_data.verify()
    check(file_hash(S5) == sources["vbb"]["projection"]["sha256"], "S5 archive")
    agree(FIXTURE, io.BytesIO(probe.synthetic()))
    roads = load(INPUTS / "roads.json")
    check(mapdata.pbf(roads) == (INPUTS / "roads.osm.pbf").read_bytes(), "OSM PBF")
    check(file_hash(INPUTS / "roads.osm.pbf") == sources["osm"]["pbf"]["sha256"], "map record")
    check(sources["vbb"]["sha256"] == project.VBB_SHA, "VBB archive pin")
    check(sources["tpbi"]["sha256"] == project.TPBI_SHA, "Bucharest archive pin")


def station_files(setup, dataset):
    with ZipFile(EVIDENCE / "station-routes.zip") as z:
        return {s: z.read(f"{setup}-{s}-{dataset}.csv") for s in engine.SCENARIOS}


def check_graph(file, dataset, setup, csvs=None):
    """A different tie-breaking order may select another equal-cost witness."""
    info = load(EVIDENCE / "stations.json")[setup][dataset]
    report, rows, observed = stations.comparisons(file, dataset, csvs, mapped=setup == "mapped")
    check(report == info["aggregate"], f"station minima {setup} {dataset}")
    if dataset in ("s5", "fixture"):
        check(observed == info["observed"], "bundled Java choices")
    if dataset == "regional":
        check(project.encode(rows) == (EVIDENCE / "preferred.csv").read_bytes(), "regional discrepancies")
    if dataset == "tpbi":
        check(schedules.tpbi(file, rows) == info["schedule"], "Bucharest service")
    print(f"{setup} {dataset} matched {report['directions']:,} directed station pairs.", flush=True)


def check_replies(replies):
    report, tables = itineraries.analyze(replies, station_files("mapped", "s5"))
    check(report == load(EVIDENCE / "results.json"), "HTTP summary")
    for file, rows in tables.items():
        check(project.encode(rows) == (EVIDENCE / file).read_bytes(), "results table " + file)
    print(f"Matched {report['total_http_requests']:,} HTTP results, including all 1,200 start seconds.", flush=True)


def station_summary():
    rows = list(stations.parse((EVIDENCE / "preferred.csv").read_bytes()))
    access = list(stations.parse((EVIDENCE / "access.csv").read_bytes()))
    check(len(rows) == 244 and len({(r["origin"], r["destination"]) for r in rows}) == len(rows), "regional coverage")
    check(all(float(r["native_cost"]) < float(r["other_cost"]) for r in rows), "non-strict regional choice")
    check(len({r["station"] for r in rows}) == 17, "regional groups")
    positives = [r for r in rows if r["flags"] == "1|1|1"]
    check(len(positives) == 12 and {r["platform"] for r in positives} == {r["platform"] for r in access},
          "access subset")
    check([r["platform"] for r in access if int(r["affirmative_trip"])] == [project.PLATFORM],
          "unexpected positive service")
    for r in access:
        check(int(r["directions"]) == sum(p["platform"] == r["platform"] for p in positives), "access denominator")
        check(int(r["calls"]) == sum(int(r[k]) for k in ("affirmative_trip", "unknown_trip", "inaccessible_trip")),
              "access sum")
    return rows


def read_classpath(args):
    if args.classpath_file:
        cp = args.classpath_file.read_text(encoding="utf-8").strip()
    else:
        test = "TEST-org.opentripplanner.graph_builder.module.AddTransitEntitiesToGraphTest.xml"
        report = args.source / "application/target/surefire-reports" / test
        node = ElementTree.parse(report).find('.//property[@name="java.class.path"]')
        check(node is not None, "missing Maven test classpath")
        cp = node.attrib["value"]
    entries = [Path(p) for p in cp.split(os.pathsep)]
    check(all(p.is_absolute() for p in entries), "expected an absolute classpath")
    for module in ("application", "street"):
        suffix = module + "/target/classes"
        check(any(p.as_posix().endswith(suffix) and p.is_dir() for p in entries), "missing " + suffix)
    return cp


def check_sources(args, sources):
    if not args.source:
        return
    for name, expected in sources["otp"]["sources"].items():
        check(file_hash(args.source / name) == expected, "OTP source differs " + name)
    for variant, expected in sources["otp"]["generated_control_sha256"].items():
        transformed = control.sources(args.source, variant)
        actual = {k: sha256(v.encode("utf-8")).hexdigest() for k, v in transformed.items()}
        check(actual == expected, "different local control " + variant)
    print("Pinned OTP sources and both temporary controls matched.", flush=True)


def candidate_probe(source, dataset, setup, raw):
    """Check a separate two-file candidate against the mode control, tie by tie."""
    graph = stations.Graph(source, mapped=setup == "mapped")
    cache = {}
    parent = None
    count = 0
    for (u, v, policy), row in zip(probe.requests(source, dataset), stations.parse(raw), strict=True):
        here = graph.stops[u]["parent_station"]
        if parent != here:
            cache.clear()
            parent = here
        if policy not in cache:
            cache[policy] = stations.Searches(graph, "mode", policy)
        cache[policy].match(u, v, row)
        count += 1
    expected = load(EVIDENCE / "stations.json")[setup][dataset]["aggregate"]["queries_per_scenario"]
    check(count == expected, "candidate query count")
    print(f"Candidate matched {count:,} {setup} {dataset} station results.", flush=True)
    return {"queries": count, "csv_sha256": sha256(raw).hexdigest()}


def run_native(args, graphs):
    """Optional fresh Java run. Only writes in the new directory supplied via --work."""
    root = args.work.resolve()
    cp = read_classpath(args)
    jdk = args.jdk.resolve()
    root.mkdir()
    archives = {}
    replies = {}
    candidate = args.candidate
    if candidate:
        receipt = {
            "comparison": "mode", "base": control.COMMIT, "stations": {}, "http": {},
            "source_sha256": {n: file_hash(candidate / n) for n in sorted(control.SHA)},
        }
    for scenario in (("mode",) if candidate else engine.SCENARIOS):
        label = "candidate" if candidate else scenario
        out = root / (label + "-classes")
        env = control.compile_sources(args.source, scenario, out, jdk, cp, [HERE / "PathwayProbe.java"], candidate)
        if args.native in ("stations", "all"):
            for setup in CONFIGS:
                target = out / setup
                target.mkdir()
                for dataset, source in graphs.items():
                    if dataset == "regional" and scenario == "positive":
                        continue
                    raw = probe.invoke(target, dataset, source, jdk, env, mapped=setup == "mapped")
                    if dataset in ("s5", "fixture"):
                        reference = station_files(setup, dataset)[scenario]
                        check(raw == reference, f"native trace {scenario} {dataset} {setup}")
                    if candidate:
                        receipt["stations"][setup + "-" + dataset] = candidate_probe(source, dataset, setup, raw)
                    else:
                        archives.setdefault((dataset, setup), {})[scenario] = raw
        if args.native in ("http", "all"):
            for trace in ([False] if scenario == "positive" else [False, True]):
                name = scenario + ("-trace" if trace else "")
                data = engine.buildserve(root, label, jdk, env, trace=trace)
                file = name + ".json.gz"
                output = label + ("-trace" if trace else "") + ".json.gz"
                (root / output).write_bytes(engine.compact(data))
                expected = itineraries.unpack(EVIDENCE / file)
                check(data.keys() == expected.keys(), f"local API cases differ {name}")
                for key in expected:
                    check(data[key] == expected[key], f"local API differs {name} {key}")
                if candidate:
                    receipt["http"][name] = {
                        "queries": len(data), "canonical_json_sha256": sha256(engine.canonical(data)).hexdigest(),
                    }
                    print(f"Candidate matched {len(data):,} complete {name} replies.", flush=True)
                else:
                    replies[name] = data
    for (dataset, setup), traces in archives.items():
        check_graph(graphs[dataset], dataset, setup, traces)
    if replies:
        check_replies(replies)
    if candidate:
        (root / "candidate.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print("Candidate matched all selected comparisons.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name, description in [
        ("vbb", "original VBB schedule ZIP, including the regional screen"),
        ("regional-tables", "the three original VBB station tables in a ZIP"),
        ("tpbi", "original Bucharest ZIP kept locally"),
        ("osm", "original map XML"),
        ("s5-report", "local validator output for inputs/s5.zip"),
        ("tpbi-report", "local validator output for --tpbi"),
        ("source", "OTP checkout at the pinned commit"),
        ("jdk", "JDK 25 home"),
        ("candidate", "trusted local tree with two modified Java sources to compare to mode only"),
        ("classpath-file", "optional text file containing the OTP test classpath"),
        ("work", "new, empty scratch directory to be created"),
    ]:
        parser.add_argument("--" + name, type=Path, help=description)
    parser.add_argument("--native", choices=["stations", "http", "all"], help="rerun Java with local inputs")
    args = parser.parse_args()
    if args.tpbi_report and not args.tpbi:
        parser.error("--tpbi-report requires --tpbi")
    if args.native and not (args.source and args.jdk and args.work):
        parser.error("--native needs --source, --jdk and --work")
    if args.native and args.work.exists():
        parser.error("--work must name a directory that does not exist yet")
    if not args.native and (args.jdk or args.work or args.classpath_file or args.candidate):
        parser.error("--jdk, --work, --classpath-file and --candidate require --native")
    inventory()
    sources = load(INPUTS / "sources.json")
    byte_checks(sources)
    check_sources(args, sources)
    regional_rows = station_summary()
    if args.osm:
        check(mapdata.extract(args.osm) == load(INPUTS / "roads.json"), "OSM extract")
    if args.s5_report:
        check(validation.summary(args.s5_report, S5, "DE") == load(EVIDENCE / "validation.json")["s5"], "S5 validator")
    if args.tpbi_report:
        check(file_hash(args.tpbi) == project.TPBI_SHA, "TPBI archive")
        check(validation.summary(args.tpbi_report, args.tpbi, "RO") == load(EVIDENCE / "validation.json")["tpbi"],
              "TPBI validator")
    for name in ("s5", "fixture"):
        for setup in CONFIGS:
            check_graph(S5 if name == "s5" else FIXTURE, name, setup, station_files(setup, name))
    check_replies({k: itineraries.unpack(EVIDENCE / (k + ".json.gz")) for k in REPLIES})
    graphs = {"s5": S5, "fixture": FIXTURE}
    if args.vbb:
        agree(io.BytesIO(project.pack(project.vbb(args.vbb))), S5)
        check(project.encode(regional.screen(args.vbb, regional_rows)) == (EVIDENCE / "access.csv").read_bytes(),
              "regional service calls")
        graphs["regional"] = args.vbb
        print("Source VBB schedule, projection and active call flags matched.", flush=True)
    if args.regional_tables:
        with ZipFile(args.regional_tables) as z:
            for n in ("stops.txt", "pathways.txt", "levels.txt"):
                expected = sources["vbb"]["main_table_sha256"][n]
                check(z.getinfo(n).file_size == expected["bytes"], "station table size")
                check(sha256(z.read(n)).hexdigest() == expected["sha256"], "station table " + n)
        graphs["regional"] = args.regional_tables
    if "regional" not in graphs:
        print("Regional source check skipped. Use --vbb or --regional-tables.")
    if args.tpbi:
        check(file_hash(args.tpbi) == project.TPBI_SHA, "Bucharest archive")
        graphs["tpbi"] = args.tpbi
    else:
        print("Bucharest source check skipped. Use --tpbi with the pinned archive.")
    if args.native not in ("stations", "all"):
        for dataset in ("tpbi", "regional"):
            if dataset in graphs:
                for setup in CONFIGS:
                    check_graph(graphs[dataset], dataset, setup)
    if args.native:
        run_native(args, graphs)
    else:
        print("Verified recorded replies. Native rerun requires --native.")


if __name__ == "__main__":
    main()
