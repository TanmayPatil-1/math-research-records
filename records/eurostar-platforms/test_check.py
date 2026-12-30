"""Offline tests for time-free assignments, count units, and the static fixture."""
import copy
from dataclasses import replace
import hashlib
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import build_fixture
import check
import plot
import wire


class Study(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.src = check.read("sources.json")
        cls.reports = check.read("validator.json")
        cls.s = check.schedule(check.E/"eurostar.zip", cls.src["eurostar"]["static"]["sha256"],
                               cls.reports["eurostar"])
        cls.u = wire.Update("test", "9423-1229", "20261229", "", 0, 1, "", "paris_nord_10",
                            2, False, False, False, False)

    def test_no_data_has_an_assignment(self):
        self.assertEqual(check.checked_base(self.u, self.s), "paris_nord")
        self.assertEqual(check.timing(self.u), "N")
        self.assertEqual(check.timing(replace(self.u, stop_status=0, departure=True, has_delay=True)), "D")

    def test_delay_zero_is_present(self):
        # StopTimeEvent.delay = 0 is an explicit timing update.
        u = wire.decode_update(("e", "t", "20261229", "", 0),
                               {1:[1], 3:[b"\x08\x00"], 6:[b"\x0a\x01X"]})
        self.assertEqual((u.assigned, check.timing(u)), ("X", "D"))

    def test_reject_bad_context(self):
        for edit in [{"sequence":None}, {"direct":"paris_nord"}, {"day":"19991229"},
                     {"route":"bad"}, {"assigned":"st_pancras_international_8"}]:
            with self.subTest(edit=edit), self.assertRaises(ValueError):
                check.checked_base(replace(self.u, **edit), self.s)
        # An equal stop_id is explicitly permitted by the spec.
        self.assertEqual(check.checked_base(replace(self.u, direct=self.u.assigned), self.s), "paris_nord")

    def test_no_prediction_does_not_mean_no_platform(self):
        with self.assertRaises(ValueError):
            check.timing(replace(self.u, arrival=True))
        with self.assertRaises(ValueError):
            check.timing(replace(self.u, stop_status=1))

    def test_switch_is_one_visit_two_keys(self):
        stream = [(n, [[replace(self.u, assigned="paris_nord_10" if n < 14 else "paris_nord_7")]])
                  for n in range(47)]
        with patch.object(check, "bulletins", return_value=stream):
            out, ledger, changes = check.eurostar(self.src, self.reports["eurostar"])
        self.assertEqual((out["totals"]["positions"], len(ledger), len(changes)), (1, 2, 1))
        self.assertEqual(out["totals"]["changes_only_no_data"], 1)
        self.assertEqual(changes[0][3:5], ["paris_nord_10", "paris_nord_7"])

    def test_canceled_trip_excluded_and_repeats_collapse(self):
        stream = [(0, [[self.u]]), (1, [[self.u]]), (2, [[replace(self.u, trip_status=3)]])]
        with patch.object(check, "bulletins", return_value=stream):
            result, rows, switches = check.eurostar(self.src, self.reports["eurostar"])
        self.assertEqual((result["totals"]["accepted_rows"], len(rows), len(switches)), (2, 1, 0))
        self.assertEqual(rows[0][-1], "NN"+"."*45)

    def test_simultaneous_ids_are_not_changes(self):
        with patch.object(check, "bulletins", return_value=[(0, [[self.u, self.u]])]):
            with self.assertRaises(ValueError):
                check.eurostar(self.src, self.reports["eurostar"])

    def test_warning_identity_and_truncation(self):
        v = copy.deepcopy(self.reports["eurostar"])
        g, = [g for g in v["notices"] if g["code"] == check.CODE]
        g["sampleNotices"].pop()
        with self.assertRaises(ValueError):
            check.warning_rows(v)
        with self.assertRaises(ValueError):
            check.policies({"x": (2, "0", "", "")}, set(), {"x": 3})

    def test_wire_damage(self):
        for msg in (b"\x00", b"\x80", b"\x0a\x05abc", b"\x0b", b"\x80"*11):
            with self.subTest(msg=msg), self.assertRaises(ValueError):
                wire.fields(msg)
        with self.assertRaises(ValueError):
            wire.one({1: [b"a", b"b"]}, 1)

    def test_fixture_and_coded_sibling_control(self):
        with tempfile.TemporaryDirectory() as folder:
            f = Path(folder)/"fixture.zip"
            data = build_fixture.tables()
            build_fixture.pack(data, f)
            self.assertEqual(f.read_bytes(), (check.E/"fixture_cross_mode_2262.zip").read_bytes())
            d = check.schedule(f, self.src["fixture_sha256"], self.reports["fixture"])
            self.assertEqual(len(d["narrow"]), 2)
            data["stops"][2] = (*data["stops"][2][:-1], "B")
            build_fixture.pack(data, f)
            other = check.schedule(f, hashlib.sha256(f.read_bytes()).hexdigest(), self.reports["fixture"])
            self.assertEqual((len(other["broad"]), len(other["narrow"])), (2, 0))

    def test_figure_matches_ledger(self):
        self.assertEqual(plot.draw(), (check.HOME/"changes.svg").read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main(verbosity=2)
