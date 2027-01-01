"""Create temporary, pinned OTP source copies for local sensitivity checks only."""

from pathlib import Path
import os
import subprocess

from project import check, file_hash

COMMIT = "127720170ecc3486057053b4146a1c3be82bbdc0"
BUILDER = "application/src/main/java/org/opentripplanner/graph_builder/module/AddTransitEntitiesToGraph.java"
EDGE = "street/src/main/java/org/opentripplanner/street/model/edge/PathwayEdge.java"
SHA = {
    BUILDER: "8de23a604a5b9749e1905b0451128f50f7582c11ed7f8074b4a1df27ec997898",
    EDGE: "8ad062b221cd598123ef0ad279aa0d4181c13b68b068d97666f1c510f2b27846",
}


def replace(text, old, new, count=1):
    check(text.count(old) == count, "unexpected Java source")
    return text.replace(old, new)


def mode_builder(src):
    """Forward an explicit mode flag on both direct and reverse GTFS edges."""
    ref = "import org.opentripplanner.transit.model.site.Pathway;"
    src = replace(src, ref, ref + "\nimport org.opentripplanner.transit.model.site.PathwayMode;")
    expression = "pathway.isPathwayModeWheelchairAccessible()"
    for n in [6, 8]:
        line = "\n" + " " * n + expression
        src = replace(src, line, line + ",\n" + " " * n + "pathway.getPathwayMode() == PathwayMode.STAIRS")
    return src


def mode_edge(src):
    """Carry the original stair mode independently of count, distance, sign or time."""
    field = "  private final boolean wheelchairAccessible;"
    src = replace(src, field, field + "\n  private final boolean stairMode;")
    marker = "  public static PathwayEdge createPathwayEdge("
    signature = src[src.index(marker):src.index("    return connectToGraph(")]
    # Preserve the original public factory. Parent connectors keep their existing behavior.
    fallback = (
        "    return createPathwayEdge(\n"
        "      fromv, tov, signpostedAs, traversalTime, distance, stairCount, slope,\n"
        "      wheelchairAccessible, false\n"
        "    );\n"
        "  }\n\n"
    )
    extra = "    boolean wheelchairAccessible,\n    boolean stairMode\n  ) {"
    src = replace(src, "    boolean wheelchairAccessible\n  ) {", extra, 3)
    # The low-cost constructor accepts only the accessible flag.
    src = replace(src, "    Vertex toV,\n" + extra, "    Vertex toV,\n    boolean wheelchairAccessible\n  ) {")
    src = replace(src, marker, signature + fallback + marker)
    line = "    this.wheelchairAccessible = wheelchairAccessible;"
    src = replace(src, line, line + "\n    this.stairMode = stairMode;")
    src = replace(src, "        wheelchairAccessible\n      )", "        wheelchairAccessible,\n        stairMode\n      )")
    src = replace(src, "          wheelchairAccessible,\n          isStairs()", "          wheelchairAccessible,\n          isStairs() || stairMode")
    return src


def sources(base, kind):
    check(kind in ("original", "mode", "positive"), "unknown control")
    result = {}
    for name, expected in SHA.items():
        file = base / name
        check(file_hash(file) == expected, "unexpected OTP source " + name)
        result[name] = file.read_text(encoding="utf-8")
    if kind == "mode":
        result[BUILDER] = mode_builder(result[BUILDER])
        result[EDGE] = mode_edge(result[EDGE])
    if kind == "positive":
        # Isolate just the old pre-#8027 predicate on this source version.
        result[EDGE] = replace(result[EDGE], "return stairCount != 0;", "return stairCount > 0;")
    return result


def local_env(work):
    return {"HOME": str(work), "TMPDIR": str(work), "TZ": "UTC", "PATH": os.defpath, "LC_ALL": "C"}


def compile_sources(base, kind, work, jdk, cp, extras=(), candidate=None):
    work = Path(work).resolve()
    work.mkdir()
    out = work / "classes"
    out.mkdir()
    files = []
    if candidate is None:
        code = sources(base, kind)
    else:
        # Explicit local comparison. Only compile these two files from the candidate.
        check(kind == "mode", "candidate is compared with mode only")
        code = {name: (candidate / name).read_text(encoding="utf-8") for name in SHA}
    for relative, src in code.items():
        temp = work / Path(relative).name
        temp.write_text(src, encoding="utf-8")
        files.append(temp)
    subprocess.run([
        str(jdk / "bin/javac"), "-proc:none", "-encoding", "UTF-8",
        "-J-XX:ActiveProcessorCount=1", "-J-Xmx384m", "-J-Duser.home=" + str(work),
        "-J-Djava.io.tmpdir=" + str(work), "-cp", cp, "-d", str(out),
        *map(str, files), *map(str, extras)
    ], cwd=work, env=local_env(work), timeout=100, check=True)
    return str(out) + os.pathsep + cp
