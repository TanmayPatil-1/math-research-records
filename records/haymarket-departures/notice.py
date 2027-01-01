"""Read the two dated public bulletins bundled with the comparison."""

from datetime import datetime, timedelta, timezone
from hashlib import sha256
import json
from pathlib import Path
import re
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
CAPTURES = {
    "alerts_enhanced.json": (
        1798520371,
        "b293e5302b29005ff3f8e4ccf72631a435bc4d548b0353e598afa8178068b7a3",
    ),
    "alerts-second.json": (
        1798520821,
        "cfeb343759c9ca50188ba2a9fa12dedc6212df3ae014b76f20fb137afeba3400",
    ),
}
EST = timezone(-timedelta(hours=5))
ROUTES = {"Orange", "Green-D", "Green-E"}
STOPS = {"70024", "70203", "70204", "place-haecl"}


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def local(ts):
    return datetime.fromtimestamp(ts, EST).isoformat()


def select(doc, ts):
    header = doc["header"]
    check(
        header["timestamp"] == ts and header["incrementality"] == "FULL_DATASET",
        "capture header",
    )
    items = doc["entity"]
    check(len({entity["id"] for entity in items}) == len(items), "duplicate alert ID")
    rows = [item for item in items if item["id"] == "1052129"]
    check(
        len(rows) == 1 and not rows[0].get("is_deleted"),
        "missing or deleted alert 1052129",
    )
    notice = rows[0]["alert"]
    check(
        notice.get("effect_detail") == "ELEVATOR_CLOSURE"
        and notice["cause"] == "MAINTENANCE",
        "effect",
    )
    check(
        notice["active_period"] == [{"start": 1797859262}]
        and notice["created_timestamp"] == 1797859262 <= ts
        and notice.get("closed_timestamp", ts + 1) > ts,
        "period",
    )
    selectors = notice["informed_entity"]
    check(
        len(selectors) == 12
        and {(q["stop_id"], q["route_id"]) for q in selectors}
        == {(s, r) for s in STOPS for r in ROUTES}
        and all(
            q["facility_id"] == "905" and "USING_WHEELCHAIR" in q["activities"]
            for q in selectors
        ),
        "selectors",
    )
    (english,) = [
        t["text"]
        for t in notice["description_text"]["translation"]
        if t["language"] == "en"
    ]
    part = english.partition("To transfer to the Green Line,")[2]
    check(
        re.findall(r"Elevator (\d+)", part) == ["904", "903", "907", "906"]
        and part.index("Elevator 903")
        < part.index("Oak Grove platform")
        < part.index("Elevator 907"),
        "direction or device order",
    )
    return notice


def read():
    notices = []
    with ZipFile(ROOT / "evidence" / "bulletins.zip") as z:
        check(sorted(z.namelist()) == sorted(CAPTURES), "bulletin archive contents")
        for name, (ts, digest) in CAPTURES.items():
            raw = z.read(name)
            check(sha256(raw).hexdigest() == digest, "bulletin digest")
            notices.append(select(json.loads(raw), ts))
    check(notices[0] == notices[1], "alert changed between captures")
    stamps = sorted(t for t, _ in CAPTURES.values())
    check(
        [local(t) for t in stamps]
        == ["2026-12-28T23:59:31-05:00", "2026-12-29T00:07:01-05:00"],
        "bulletin local times",
    )
    check(
        local(notices[0]["created_timestamp"]) == "2026-12-21T08:21:02-05:00",
        "notice start",
    )
    return notices[0], stamps


if __name__ == "__main__":
    alert, times = read()
    print("Data provided by MassDOT. Archived alert 1052129 at both header times.")
    print(*(local(t) for t in times), sep="\n")
    print("Reported start", local(alert["created_timestamp"]))
    for field in ("header_text", "description_text"):
        print(
            next(
                t["text"] for t in alert[field]["translation"] if t["language"] == "en"
            )
        )
    print(
        "The text gives the Orange to Green direction. The reverse direction is a modeled scenario."
    )
