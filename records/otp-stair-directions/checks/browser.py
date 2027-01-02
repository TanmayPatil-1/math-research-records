"""Optional offline Playwright smoke test for every station-direction comparison."""

from argparse import ArgumentParser
from pathlib import Path
import sys

from playwright.sync_api import sync_playwright

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE))
import viewer  # noqa: E402
from sources import check  # noqa: E402

SWEEP = """
() => {
 const pick = document.querySelector("#cases"), out={};
 for (const option of pick.options) {
   pick.value=option.value;
   pick.dispatchEvent(new Event("change"));
   if(!document.querySelector('[data-index="0"][aria-pressed="true"]')) throw Error("index");
   const both=[];
   for(const button of document.querySelectorAll("[data-index]")) {
     button.click();
     const selected = [...document.querySelectorAll('[data-index][aria-pressed="true"]')];
     if(selected.length!==1 || selected[0]!==button)throw Error("button");
     const t = id=>document.getElementById(id).textContent;
     const read = id=>[...document.getElementById(id).children].map(e=>e.textContent);
     both.push([t("profile"),t("title"),t("where"),read("oldList"),read("newList"),
       t("oldCount"),t("newCount"),t("distance"),t("seconds"),t("cost"),t("departure"),
       t("arrival"),t("train"),[...document.querySelectorAll("#links tr")].map(tr=>[...tr.cells].map(c=>c.textContent))]);
   }
   out[option.value]=both;
 }
 return out;
}
"""


def expected(chair, t):
    labels = {
        "entry": "Entrance",
        "exit": "Exit",
        "path": "Pathway",
        "stairs": "Stairs",
    }

    def text(sequence):
        return [f"{labels[k]} {d} m" for k, d in sequence]

    def count(sequence):
        n = sum(k == "stairs" for k, d in sequence)
        return f"{n} station stair flag" + ("" if n == 1 else "s")

    return [
        "Wheelchair preferences" if chair else "Walking",
        "Entrance → Platform" if t["enter"] else "Platform → Exit",
        "S Neuenhagen (b Berlin) · Gate " + t["gate"],
        text(t["before"]),
        text(t["after"]),
        count(t["before"]),
        count(t["after"]),
        str(sum(d for _, d, _ in t["links"])) + " m",
        f"{t['seconds']:,} s",
        f"{t['cost']:,}",
        t["departure"],
        t["arrival"],
        t["trip"],
        [
            [
                link,
                "Stairs · 2" if stair else "Walkway · 1",
                f"{d} m",
                "Blank" if stair else "—",
            ]
            for link, d, stair in t["links"]
        ],
    ]


def check_page(p, args):
    browser = p.chromium.launch(executable_path=args.chromium)
    context = browser.new_context(offline=True)
    page = context.new_page()
    errors = []
    page.on("pageerror", lambda err: errors.append(str(err)))
    page.on("request", lambda request: errors.append(request.url))
    page.set_content((BASE.parent / "Viewer.html").read_text(encoding="utf-8"))
    actual = page.evaluate(SWEEP)
    source = viewer.data()
    check(actual.keys() == source.keys(), "request keys")
    for key, (chair, walks) in source.items():
        check(actual[key] == [expected(chair, t) for t in walks], key)
    examples = page.locator("[data-id]")
    check(examples.count() == 5, "examples")
    for width in (320, 360, 390, 520, 555, 556, 768, 860, 861, 1024, 1280, 1440):
        page.set_viewport_size({"width": width, "height": 980})
        for n in range(examples.count()):
            button = examples.nth(n)
            button.click()
            key = button.get_attribute("data-id")
            check(page.locator("#cases").input_value() == key, (width, n))
            check(
                page.evaluate("document.documentElement.scrollWidth<=innerWidth"),
                (width, key),
            )
            if args.images and n in (0, 1) and width in (320, 861, 1280):
                page.screenshot(
                    path=args.images / f"steps-{width}-{n}.png", full_page=True
                )
    page.locator("[data-index='0']").focus()
    page.keyboard.press("Tab")
    page.keyboard.press("Enter")
    check(
        page.locator("[data-index='1']").get_attribute("aria-pressed") == "true",
        "keyboard",
    )
    browser.close()
    check(not errors, errors)
    print(
        "374 itineraries and all link rows match. Five examples at 12 widths, keyboard and offline checks passed."
    )


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--chromium", help="local Chromium executable")
    p.add_argument("--images", type=Path, help="new screenshot directory")
    args = p.parse_args()
    if args.images:
        args.images.mkdir()
    viewer.verify()
    with sync_playwright() as playwright:
        check_page(playwright, args)
