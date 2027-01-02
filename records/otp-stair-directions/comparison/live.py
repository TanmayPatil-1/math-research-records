"""Build and query signed and unsigned S5 fixtures on loopback, one server at a time."""

from hashlib import sha256
import json
import os
from pathlib import Path
import sys
from unittest.mock import patch
from zipfile import ZipFile

STAIRS = "ddb2e79e328dffa29d98d297d5015cdb81d991dce1b27be080607da1a463fe95"


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def pinned(root):
    sums = (root / "SHA256SUMS").read_bytes()
    require(
        sha256(sums).hexdigest() == STAIRS, "expected the corrected StairMode edition"
    )
    for line in sums.decode().splitlines():
        value, name = line.split("  ", 1)
        f = root / name
        require(f.resolve().is_relative_to(root.resolve()) and not f.is_symlink(), name)
        require(sha256(f.read_bytes()).hexdigest() == value, name)


def inputs(root):
    pinned(root)
    sys.path.insert(0, str(root / "field"))
    import engine
    import nearby

    params = dict(engine.tests(True))
    params.update({"fine-" + k: v for k, v in nearby.requests()})
    require(len(params) == 1830, "reference cases")
    # Mirror all 81 control origins into the other three walking/direction settings.
    for k, v in list(params.items()):
        if k.startswith("grid-"):
            at = v["origin"]
            params["walk-" + k] = engine.vars_for(at, chair=False)
            for profile, chair in (("chair", True), ("walk", False)):
                params["reverse-" + profile + "-" + k] = engine.vars_for(
                    engine.point(engine.REVERSE), at, chair=chair
                )
    require(len(params) == 2073, "request set")
    # All nine station entrance coordinates. A nearby entrance can win the search.
    from project import rows

    with ZipFile(root / "field/inputs/s5.zip") as feed:
        for row in rows(feed, "stops"):
            if row["location_type"] != "2" or not row["stop_id"].startswith(
                "000300817"
            ):
                continue
            at = engine.xy(float(row["stop_lat"]), float(row["stop_lon"]))
            for profile, chair in (("chair", True), ("walk", False)):
                suffix = row["stop_id"] + "-" + profile
                params["enter-" + suffix] = engine.vars_for(at, chair=chair)
                params["exit-" + suffix] = engine.vars_for(
                    engine.point(engine.REVERSE), at, chair=chair
                )
    require(len(params) == 2109, "nine entrance controls")
    require(engine.QUERY.count("steps {") == 1, "query template")
    query = engine.QUERY.replace(
        "steps {", "legGeometry { length points }\n          steps {"
    )
    return engine, params, query


def collect(engine, params, query, jdk, cp_file, out):
    jdk, out = jdk.resolve(), out.resolve()
    cp = cp_file.read_text(encoding="utf8").strip()
    require((jdk / "bin/java").is_file(), "JDK path")
    require(
        all(
            Path(s).is_absolute()
            and Path(s).exists()
            and Path(s).name != "test-classes"
            for s in cp.split(os.pathsep)
        ),
        "use an expanded production classpath",
    )
    out.mkdir()
    data = {}
    # The host, port choice, graph inputs, transport and response validation are StairMode's.
    # Substitute only the request list and GraphQL field selection.
    with (
        patch.object(engine, "tests", lambda _extended: params.items()),
        patch.object(engine, "QUERY", query),
    ):
        for trace, name in ((False, "normal"), (True, "trace")):
            result = engine.buildserve(out, "s5", jdk, cp, trace=trace)
            require(result.keys() == params.keys(), name + " missing results")
            (out / (name + ".json.gz")).write_bytes(engine.compact(result))
            data[name] = result
    return data


def digest(obj):
    return sha256(
        json.dumps(
            obj, sort_keys=True, ensure_ascii=False, separators=(",", ":")
        ).encode()
    ).hexdigest()
