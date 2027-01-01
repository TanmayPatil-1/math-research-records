"""Optional offline browser test for the 567 interactive comparisons in Access.html."""

import argparse
from pathlib import Path
import sys

from playwright.sync_api import sync_playwright

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from grid import data, verify, require  # noqa: E402

RUNS = ("default", "window90", "factor1", "budget90", "budget6h", "walk", "release")
SWEEP = """
modes => {
  const output = {};
  const buttons = [...document.querySelectorAll("button[data-point]")];
  const selectors = [...document.querySelectorAll("button[data-mode]")];
  const fields = () => [...document.querySelectorAll("#details dd")].map(d=>d.textContent);
  const text = sel => document.querySelector(sel).textContent;
  for (const m of modes) {
    const selector = selectors.find(s=>s.dataset.mode===m);
    selector.click();
    output[m] = {count:selector.querySelector("strong").textContent, points:{}};
    for (const cell of buttons) {
      cell.click();
      if (!cell.matches('[aria-pressed=true]') || cell.tabIndex!==0 ||
          !selector.matches('[aria-pressed=true]') ||
          document.querySelectorAll('.cell[aria-pressed=true]').length!==1 ||
          document.querySelectorAll('.run[aria-pressed=true]').length!==1) {
        throw Error("selected state");
      }
      output[m].points[cell.dataset.point] = [
        cell.dataset.state, text("#location"), text("#badge"), fields(),
        selectors.map(s=>s.querySelector(".seconds").textContent)
      ];
    }
  }
  return output;
}
"""


def expect(point, mode):
    item = point[mode]
    place = f"{point['id']}  /  {point['lat']:.6f}, {point['lon']:.6f}"
    flag = "stair" if item["stairs"] else "yes"
    missing = "Not shown"
    if item["error"]:
        status, flag, details = item["error"], "miss", ["—"] * 8
    else:
        status = "Journey returned"
        ids = item["links"]
        details = [
            f"{item['s']:,} s",
            missing if item["cost"] is None else f"{item['cost']:,}",
            item["trip"],
            item["entrance"] or missing,
            "Street stair flag" if item["stairs"] else "No street stair flag",
            missing if item["stationStairs"] is None else "No stair flag",
            " → ".join(ids) if ids else missing,
            ("Present" if "139053" in ids else "Absent") if ids else missing,
        ]
        require(item["stationStairs"] is not True, point["id"])
    sidebar = ["No stop" if point[m]["error"] else f"{point[m]['s']:,} s" for m in RUNS]
    return [flag, place, status, details, sidebar]


def run(p, options):
    browser = p.chromium.launch(executable_path=options.chromium)
    context = browser.new_context(offline=True)
    page = context.new_page()
    errors = []
    page.on("pageerror", lambda err: errors.append(str(err)))
    page.on("request", lambda req: errors.append(req.url))
    page.set_content((HERE.parent / "Access.html").read_text(encoding="utf8"))
    rows = data()["points"]
    results = page.evaluate(SWEEP, RUNS)
    for m, count in zip(RUNS, (47, 47, 47, 59, 81, 81, 81), strict=True):
        require(results[m]["count"] == f"{count}/81", m)
        require(len(results[m]["points"]) == 81, m)
        for point in rows:
            require(
                results[m]["points"][point["id"]] == expect(point, m), (m, point["id"])
            )
    page.locator('[data-mode="default"]').click()
    page.locator('[data-jump="grid-+0+0"]').click()
    loc = page.locator("#location")
    require(loc.text_content().startswith("grid-+0+0 "), "center")
    page.keyboard.press("ArrowLeft")
    page.keyboard.press("ArrowLeft")
    require(loc.text_content().startswith("grid-+0-2 "), "west")
    page.keyboard.press("ArrowUp")
    require(loc.text_content().startswith("grid-+1-2 "), "north")
    for n, point in enumerate(("grid-+0-2", "grid--2-1")):
        page.locator("[data-jump][data-run]").nth(n).click()
        require(loc.text_content().startswith(point + " "), point)
        require(
            page.locator(".run[aria-pressed=true]").get_attribute("data-mode")
            == "budget6h",
            point,
        )
    for width in (320, 375, 420, 600, 715, 716, 768, 860, 861, 1024, 1366, 1920):
        page.set_viewport_size({"width": width, "height": 960})
        page.locator('[data-jump="grid-+0-2"]:not([data-run])').click()
        for m in ("default", "budget6h", "release"):
            page.locator(f'[data-mode="{m}"]').click()
            require(
                page.evaluate("document.documentElement.scrollWidth<=innerWidth"),
                (m, width),
            )
            if options.images and width in (320, 716, 1366) and m != "release":
                page.screenshot(
                    path=options.images / f"grid-{width}-{m}.png", full_page=True
                )
    browser.close()
    require(not errors, errors)
    print(
        "567 selections, all seven walk columns, shortcuts, arrow keys, 36 layouts. No external requests."
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--chromium",
        help="local Chromium executable (otherwise use Playwright's installation)",
    )
    parser.add_argument(
        "--images", type=Path, help="save screenshots in a new directory"
    )
    args = parser.parse_args()
    if args.images:
        args.images.mkdir()
    verify()
    with sync_playwright() as playwright:
        run(playwright, args)
