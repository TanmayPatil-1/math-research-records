"""Positive and negative checks of the Haymarket timing and CSV contract."""

import copy
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent
c = runpy.run_path(str(ROOT / "check.py"))
data = json.loads(c["model"]["FILE"].read_bytes())
pairs = c["PAIRS"]
result = c["matrix"](data)
raw = c["FILE"].read_bytes()


class Audit(unittest.TestCase):
    def test_original_snapshot(self):
        self.assertEqual(c["verify"](data), c["parse_csv"](raw))

    def test_order_not_significant(self):
        h, *rows = raw.splitlines()
        other = b"\r\n".join([h, *reversed(rows)]).replace(b"903 904,", b"904 903,")
        self.assertEqual(c["parse_csv"](other), result)

    def test_no_double_count(self):
        for x in [
            raw + raw.splitlines(True)[1],
            raw.replace(b"903,70024", b"903 903,70024", 1),
            b"\n".join(raw.splitlines()[:-1]),
        ]:
            with self.assertRaises(ValueError):
                c["parse_csv"](x)

    def test_invalid_fields(self):
        for orig, bad in [
            (b"903,", b"999,"),
            (b",110\n", b",110.0\n"),
            (b",110\n", b",\n"),
            (b"NO_PATH", b"NA"),
            (b"70203,", b"abc,"),
            (b"closed_elevators", b"closed_ids"),
        ]:
            with self.assertRaises(ValueError):
                c["parse_csv"](raw.replace(orig, bad, 1))

    def test_ignoring_905(self):
        wrong = {(off, u, v): c["formula"](off - {"905"}) for off, u, v in result}
        self.assertEqual(len(c["compare"](wrong, result)), 64)

    def test_ignoring_the_intermediate_platform(self):
        observed = {}
        for off in c["closures"]():
            graph = c["prices"](data, off, "70025")
            for u, v in pairs:
                observed[off, u, v] = c["shortest"](graph, u, v)[0]
        diff = c["compare"](observed, result)
        self.assertEqual(len(diff), 8)
        self.assertTrue(all(x[3:] == (230, None) for x in diff))

    def test_allow_repeated_vertices(self):
        edges = c["prices"](data, {"905"})
        edges["70024"].insert(0, ("70024", 0, "self", ""))
        self.assertEqual(c["shortest"](edges, "70024", "70203")[0], 230)

    def test_parallel_arcs(self):
        edges = c["prices"](data, {"905"})
        edges["70024"].insert(0, ("70203", 250, "slow", "X"))
        self.assertEqual(c["shortest"](edges, "70024", "70203")[0], 230)

    def test_elevator_price(self):
        for field in ["traversal_time", "wheelchair_traversal_time"]:
            bad = copy.deepcopy(data)
            next(e for e in bad["pathways"] if e["facility_id"] == "906")[field] = "49"
            with self.assertRaisesRegex(ValueError, "elevator time"):
                c["verify"](bad)

    def test_source_changes(self):
        for group, field, value in [
            ("calendar", "monday", "0"),
            ("transfers", "min_wheelchair_time", "350"),
            ("stop_times", "timepoint", "1"),
            ("pathways", "is_bidirectional", "1"),
            ("pathways", "to_stop_id", "70025"),
        ]:
            bad = copy.deepcopy(data)
            bad[group][0][field] = value
            with self.assertRaises(ValueError):
                c["verify"](bad)

    def test_directional_paths(self):
        normal = c["prices"](data, set())
        graph = c["prices"](data, {"905"})
        for start, end in pairs:
            for g, want in [
                (normal, ["905", "906"]),
                (graph, ["904", "903", "907", "906"]),
            ]:
                _, steps = c["shortest"](g, start, end)
                self.assertEqual(
                    [s[3] for s in steps if s[3]],
                    want if start == "70024" else list(reversed(want)),
                )

    def test_cli_exit_codes(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "candidate.csv"
            for b, want in [
                (raw, 0),
                (raw.replace(b",110\n", b",111\n", 1), 1),
                (raw.splitlines(True)[0], 2),
            ]:
                p.write_bytes(b)
                r = subprocess.run(
                    [
                        sys.executable,
                        "-IB",
                        str(ROOT / "check.py"),
                        "--compare",
                        str(p),
                    ],
                    capture_output=True,
                )
                self.assertEqual(r.returncode, want, r)
                if want == 1:
                    self.assertIn(b"70024 to 70203 expected 110 got 111", r.stdout)


if __name__ == "__main__":
    unittest.main()
