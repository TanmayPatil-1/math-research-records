"""Optional local-only station projection. These inputs are never part of the packet."""

from collections import defaultdict
from zipfile import ZipFile

from prepare import archive, check, dump, read


def prepare_local(source, folder):
    with ZipFile(source) as z:
        tables = {name: z.read(name) for name in ("stops.txt", "levels.txt", "pathways.txt")}
    points = list(read(tables["stops.txt"]))
    links = list(read(tables["pathways.txt"]))
    stops = {s["stop_id"] for s in points}
    ids = {p["pathway_id"] for p in links}
    check(len(stops) == len(points) and len(ids) == len(links), "duplicate source ID")
    check(
        all(
            value and not value.startswith("parent:") and not set(value) & set(',|+\r\n"')
            for value in stops | ids
        ),
        "ID overlaps a trace delimiter or parent link",
    )
    groups = defaultdict(list)
    for s in points:
        if s["parent_station"] and (s["location_type"] or "0") == "0":
            groups[s["parent_station"]].append(s["stop_id"])
    pairs = set()
    for s in points:
        if s["location_type"] == "2":
            for platform in groups[s["parent_station"]]:
                pairs.add((s["stop_id"], platform))
    entrances = len(pairs)
    for link in links:
        if link["pathway_mode"] == "5":
            pairs.add((link["from_stop_id"], link["to_stop_id"]))
    both = pairs | {(b, a) for a, b in pairs}
    check(both and all(a in stops and b in stops and a != b for a, b in both), "local pairs")
    print(
        f"Local input has {2 * entrances} entrance and platform directions, "
        f"{len(both)} including elevator endpoints, two filters each",
        flush=True,
    )
    folder.mkdir()
    (folder / "stationLocal.zip").write_bytes(archive(tables, True))
    (folder / "cases.txt").write_text("stationLocal\n", encoding="utf-8")
    (folder / "stationLocal.txt").write_text(
        "".join(
            f"{a},{b},{policy}\n"
            for policy in ("none", "stepFree")
            for a, b in sorted(both)
        ),
        encoding="utf-8",
    )


def local_results(folder, destination, stage):
    rows = []
    routes = read((folder / "routes.csv").read_bytes())
    metrics = read((folder / "costs.csv").read_bytes())
    for route, cost in zip(routes, metrics, strict=True):
        check(
            all(route[k] == cost[k] for k in ("case_id", "origin", "destination", "filter")),
            "local query keys differ",
        )
        rows.append(route | cost)
    files = {"routes": dump(rows), "hops": (folder / "hops.csv").read_bytes()}
    for name, data in files.items():
        path = destination / f"{stage}_{name}.csv"
        if path.exists():
            check(data == path.read_bytes(), f"local {stage} differed across builds")
        else:
            path.write_bytes(data)
