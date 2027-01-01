"""Boundary, scope and negative controls for the published transfer comparison."""

import json
from pathlib import Path
import runpy
import unittest
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
s = runpy.run_path(str(HERE / "sweep.py"))
c = s["c"]
n = c["notice"]
first, clock, grid = s["first"], s["clock"], s["grid"]


class Tests(unittest.TestCase):
    def test_equal_threshold_counts(self):
        self.assertEqual(first([166, 167, 168], 0, 167, 1800), 167)
        self.assertEqual(first([229, 230], 0, 230, 1800), 230)
        self.assertIsNone(first([229], 0, 230, 1800))

    def test_end_boundary(self):
        self.assertEqual(first([2000], 200, 167, 2000), 2000)
        self.assertIsNone(first([2001], 200, 167, 9999))
        self.assertIsNone(first([2000], 200, 167, 1999))
        self.assertIsNone(first([], 200, 167, 9999))

    def test_one_second(self):
        times = [clock(s) for s in ("07:10:00", "07:14:00")]
        a = clock("07:06:00")
        self.assertEqual(first(times, a, 240, 86371), times[0])
        self.assertEqual(first(times, a, 241, 86371), times[1])

    def test_day_does_not_wrap(self):
        self.assertEqual(clock("24:43:00"), 86400 + 43 * 60)
        for value in ("24:60:00", "48:00:00", "7:01:00", "00:00:60"):
            with self.assertRaises(ValueError):
                clock(value)

    def test_grid(self):
        for b in range(3601):
            self.assertEqual(
                grid(b), [m for m in range(65) if 167 + b <= 60 * m < 230 + b]
            )
        self.assertEqual(
            [grid(b) for b in (10, 11, 13, 14)], [[3], [3, 4], [3, 4], [4]]
        )

    def test_closure_threshold_altered(self):
        data = c["files"]()
        for r in data[2]:
            if r["closed_elevators"] == "905" and r["to_stop_id"] == "70024":
                r["elevator_seconds"] = "229"
        with self.assertRaisesRegex(ValueError, "closure matrix"):
            c["choose"](*data, 86371)

    def test_sql_does_not_assume_the_expected_choice(self):
        data = c["files"]()
        row = next(r for r in data[0] if r["trip_id"] == "79951565")
        row["pickup_type"] = "1"
        result = c["sql"](*data)
        self.assertEqual(
            result["through-bulletin", 0, "139269"], (clock("07:01:00"),) * 2
        )

    def test_notice(self):
        name, (ts, digest) = next(iter(n["CAPTURES"].items()))
        with ZipFile(HERE / "evidence" / "bulletins.zip") as z:
            doc = json.loads(z.read(name))
        a = n["select"](doc, ts)
        a["informed_entity"][0]["facility_id"] = "903"
        with self.assertRaisesRegex(ValueError, "selectors"):
            n["select"](doc, ts)

    def test_captures(self):
        p = HERE / "evidence"
        meta = json.loads((p / "captures.json").read_text())
        with ZipFile(p / "bulletins.zip") as z:
            for name, (_, digest) in n["CAPTURES"].items():
                self.assertEqual(digest, meta[name]["sha256"])
                self.assertEqual(len(z.read(name)), meta[name]["size"])
                self.assertEqual(
                    meta[name]["url"],
                    "https://cdn.mbta.com/realtime/Alerts_enhanced.json",
                )

    def test_sample_and_scope(self):
        _, detail = c["compute"]()
        rows = [dict(zip(c["HEAD"].split(), r)) for r in detail]
        self.assertEqual(len(rows), 2266)
        self.assertEqual({r["route"] for r in rows}, {"Green-D", "Green-E"})
        sample = [
            (r["buffer_s"], r["listed_trip"], r["detour_trip"])
            for r in rows
            if r["window"] == "through-bulletin" and r["arrival_trip"] == "80072030"
        ]
        self.assertEqual(
            sample, [(0, "79951565", "79951566"), (90, "79951566", "79951566")]
        )
        missing = [r["arrival_trip"] for r in rows if r["result"] == "no_replacement"]
        self.assertEqual(missing, ["80072600"])


if __name__ == "__main__":
    unittest.main()
