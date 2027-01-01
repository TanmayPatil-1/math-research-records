"""Optional offline Chromium acceptance checks. Requires an existing Playwright installation."""

import argparse
import json
import sys
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
FIXTURES = ROOT / "fixtures"
sys.path[:0] = [str(HERE), str(ROOT)]

import detours  # noqa: E402
import matrix  # noqa: E402
from detour import Network  # noqa: E402
from field import FILES, payload  # noqa: E402
from station_review import review  # noqa: E402


def check(ok, label):
    if not ok:
        raise ValueError(label)


def load(page, source=None, accepted=True):
    """Exercise the ordinary file picker or the exact embedded sample."""
    with page.expect_worker() as event:
        if source is None:
            page.locator("#demo").click()
        else:
            page.locator("#file").set_input_files(source)
    status = page.locator('#status[data-state="ready"], #status[data-state="error"]')
    status.wait_for(state="attached")
    check(
        (status.get_attribute("data-state") == "ready") == accepted,
        "Unexpected reader status",
    )
    check(
        page.evaluate("document.documentElement.scrollWidth <= innerWidth"),
        "Horizontal overflow",
    )
    check(page.evaluate("stationDetourJSON()") is None, "Stale detour")
    if not accepted:
        check(page.evaluate("stationReviewJSON()") is None, "Stale report")
        check(page.locator("#statusRow").is_visible(), "Expected a visible error")
    return event.value


def download(page, expected):
    """Compare actual download bytes and the complete in-memory report."""
    with page.expect_download() as event:
        page.locator("#export").click()
    file = event.value
    try:
        check(
            file.suggested_filename == "station-review.json", "Unexpected export name"
        )
        data = file.path().read_bytes()
        check(data == expected, "JSON download differs")
        check(
            page.evaluate("stationReviewJSON()").encode() == data,
            "Export and page differ",
        )
        return data
    finally:
        file.delete()


def compare_endpoints(worker, network):
    """Run the exact worker held by the live page against the independent reverse search."""
    pairs = [
        (n, reverse)
        for n in network.stairs
        for reverse in ((False, True) if n in network.reversible else (False,))
    ]
    counts = Counter(found=0, none=0, unavailable=0)
    digest = sha256()
    longest = 0
    for i in range(0, len(pairs), 128):
        answers = [
            network.detour(n, reverse=reverse) for n, reverse in pairs[i : i + 128]
        ]
        queries = [[a["record"], a["from_stop_id"], a["to_stop_id"]] for a in answers]
        seen = worker.evaluate(
            """rows => rows.map(([record,source,target]) =>
                checkDetour({record,source,target}).result)""",
            queries,
        )
        check(seen == answers, f"Endpoint comparison differs in batch starting at {i}")
        counts.update(a["status"] for a in seen)
        for answer in seen:
            raw = json.dumps(answer, ensure_ascii=False, separators=(",", ":")) + "\n"
            digest.update(raw.encode())
            longest = max(longest, len(answer["links"]))
    return {
        "total": len(pairs),
        "counts": dict(counts),
        "longest": longest,
        "digest": digest.hexdigest(),
    }


def detour(page, network, record, target=None, reverse=False):
    """Use the visible controls, independently of worker-level checks."""
    field = page.locator("#detourReverse")
    if reverse != field.is_checked():
        field.click()
    expected = network.detour(record, target=target, reverse=reverse)
    if target is not None:
        page.locator("#detourTarget").fill(target)
    check(
        page.locator("#detourTarget").input_value() == expected["to_stop_id"],
        "Destination differs",
    )
    page.locator("#detour").click()
    state = page.locator(
        "#detourResult:not([data-state=checking]):not([data-state=idle])"
    )
    state.wait_for(state="attached")
    check(
        state.get_attribute("data-state") == expected["status"],
        "Unexpected detour status",
    )
    check(
        json.loads(page.evaluate("stationDetourJSON()")) == expected, "Detour differs"
    )
    visible = page.locator("#detourChain li").evaluate_all(
        "rows => rows.map(x => x.dataset.pathwayId)"
    )
    check(
        visible == [x["pathway_id"] for x in expected["links"][:8]],
        "Displayed chain differs",
    )
    return visible


def interactions(page):
    source = FIXTURES / "demo.zip"
    network = Network(source)
    expected = (FIXTURES / "demo.expected.json").read_bytes()
    load(page)
    page.locator("#showDetour").click()
    check(detour(page, network, 2) == ["arcade-lift"], "Sample elevator")
    detour(page, network, 2, reverse=True)
    detour(page, network, 2, "001")
    detour(page, network, 2, "004")
    page.locator("#detourTarget").fill("missing-destination")
    page.locator("#detourTarget").press("Enter")
    page.locator('#detourResult[data-state="invalid"]').wait_for(state="attached")
    check(
        page.evaluate("stationDetourJSON()") is None,
        "Invalid destination retained old data",
    )
    page.locator("#search").fill("#5")
    page.get_by_text("1–2 of 2 findings", exact=True).wait_for()
    page.locator('#filters [data-rule="GAP"]').click()
    check(page.locator("#items .item").count() == 1, "Rule filter differs")
    download(page, expected)
    page.locator("#reset").click()
    check(page.evaluate("stationReviewJSON()") is None, "Reset retained report")
    page.set_viewport_size({"width": 390, "height": 844})
    load(page)
    page.locator("#items .item").first.click()
    detour(page, network, 2, "004")
    check(
        page.evaluate("document.documentElement.scrollWidth <= innerWidth"),
        "Mobile detail overflow",
    )
    page.locator("#back").click()
    page.locator("#reset").click()
    page.set_viewport_size({"width": 1280, "height": 850})
    print(
        "Sample, reverse and custom endpoints, invalid target, filters, mobile and reset matched.",
        flush=True,
    )


def bundled(page):
    cases = json.loads((FIXTURES / "cases.json").read_bytes())
    for case in cases["accepted"]:
        path = FIXTURES / case["archive"]
        worker = load(page, path)
        download(page, (FIXTURES / case["expected"]).read_bytes())
        network = Network(path)
        compare_endpoints(worker, network)
        if case["name"] == "zero-count":
            detour(page, network, 2)
    for case in cases["rejected"]:
        load(page, FIXTURES / case["archive"], accepted=False)
    print(
        f"{len(cases['accepted'])} accepted ZIPs and {len(cases['rejected'])} expected rejections matched.",
        flush=True,
    )
    for name in ("demo", "quoted", "missing-levels", "stops-only"):
        with ZipFile(FIXTURES / (name + ".zip")) as z:
            tables = [
                {"name": f, "mimeType": "text/plain", "buffer": z.read(f)}
                for f in ("stops.txt", "pathways.txt", "levels.txt")
                if f in z.namelist()
            ]
        load(page, tables)
        download(page, (FIXTURES / (name + ".expected.json")).read_bytes())
    with TemporaryDirectory() as tmp:
        source = Path(tmp) / "directions.zip"
        # Two two-link paths. The earlier first link wins even though it runs in reverse.
        edges = [
            ("C", "A", 3, "1"),
            ("A", "D", 1, "0"),
            ("D", "B", 5, "0"),
            ("C", "B", 6, "0"),
        ]
        network = detours.prepare(source, edges)
        worker = load(page, source)
        compare_endpoints(worker, network)
        check(detour(page, network, 2) == ["p5", "p8"], "Row-order tie")
        check(not detour(page, network, 2, reverse=True), "Expected no reverse detour")
        network = detours.prepare(source, edges + [("B", "A", 7, "2")])
        load(page, source)
        detour(page, network, 2)
        print(
            "Tied chains, a reverse arc, a one-way gap and an invalid direction matched.",
            flush=True,
        )
        for name in matrix.UPPER_INDEX:
            source = Path(tmp) / (name + ".zip")
            source.write_bytes(matrix.make_tables(name))
            load(page, source)
            if name == "above":
                page.locator("#nextPage").click()
                check(
                    page.locator("#items .item").first.get_attribute("data-index")
                    == "12",
                    "Pagination",
                )
            download(page, payload(matrix.reference(name)))
    print("Four raw-table sets and all three 699-row matrices matched.", flush=True)


def supplied(page, label, path):
    expected = payload(review(path))
    worker = load(page, path)
    network = Network(path)
    totals = compare_endpoints(worker, network)
    if label == "S5":
        page.locator("#search").fill("#19")
        page.get_by_text("1 of 1 finding", exact=True).wait_for()
        check(
            detour(page, network, 19) == ["265342", "265347", "138993"],
            "S5 stair endpoint differs",
        )
        length = page.locator(".stats dd").last
        check(
            length.inner_text() == "7"
            and length.get_attribute("title") == "7.000000000000",
            "Length display",
        )
        target = "de:12064:900320007:1:50"
        page.locator('#detourPlatforms button[data-stop-id="' + target + '"]').click()
        check(
            page.locator("#detourTarget").input_value() == target,
            "S5 platform suggestion",
        )
        check(
            detour(page, network, 19, target) == ["265342", "265347", "138994"],
            "S5 platform differs",
        )
    data = download(page, expected)
    print(
        label,
        sha256(data).hexdigest(),
        "directed stair checks",
        dict(totals),
        flush=True,
    )
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--chromium",
        type=Path,
        help="local Chromium executable, defaults to Playwright's local browser",
    )
    parser.add_argument(
        "--landing", type=Path, help="extracted LandingLevels directory"
    )
    parser.add_argument("--stairs", type=Path, help="extracted StairMode directory")
    parser.add_argument(
        "--vbb",
        type=Path,
        help="full VBB ZIP, also compared with its projection if supplied",
    )
    parser.add_argument(
        "--exports",
        type=Path,
        help="new directory for downloads from these additional inputs",
    )
    args = parser.parse_args()
    try:
        from playwright.sync_api import sync_playwright
    except ImportError:
        parser.error(
            "This optional check requires a local Python Playwright installation."
        )
    sources = {}
    if args.landing:
        for label, filename in FILES.items():
            sources[label] = args.landing / "otp/data" / filename
    if args.stairs:
        sources["S5"] = args.stairs / "field/inputs/s5.zip"
    if args.vbb:
        sources["VBB-full" if "VBB" in sources else "VBB"] = args.vbb
    if args.exports and (not sources or args.exports.exists()):
        parser.error("--exports needs additional data and a new output directory.")
    for label, path in sources.items():
        check(path.is_file(), f"Missing supplied input for {label}")
    results = {}
    with sync_playwright() as tool:
        browser = tool.chromium.launch(
            headless=True,
            executable_path=args.chromium,
            args=["--disable-background-networking"],
        )
        context = browser.new_context(
            offline=True,
            accept_downloads=True,
            service_workers="block",
            viewport={"width": 1280, "height": 850},
        )
        page = context.new_page()
        faults = []

        def watch(request):
            if not request.url.startswith("blob:"):
                faults.append("unexpected request")

        context.on("request", watch)
        page.on("pageerror", lambda _: faults.append("page error"))
        page.on(
            "console",
            lambda m: faults.append("console error") if m.type == "error" else None,
        )
        try:
            page.set_content((ROOT / "Review.html").read_text(encoding="utf-8"))
            interactions(page)
            bundled(page)
            for label, path in sources.items():
                results[label] = supplied(page, label, path)
            if "VBB-full" in results:
                check(
                    results.pop("VBB-full") == results["VBB"],
                    "VBB and projection differ",
                )
            check(not faults, "Unexpected browser event " + str(faults[:2]))
        finally:
            context.close()
            browser.close()
    if args.exports:
        args.exports.mkdir(mode=0o700)
        for label, data in results.items():
            with (args.exports / (label + ".json")).open("xb") as stream:
                stream.write(data)
    print("Offline browser checks passed. No requests outside local worker blobs.")


if __name__ == "__main__":
    main()
