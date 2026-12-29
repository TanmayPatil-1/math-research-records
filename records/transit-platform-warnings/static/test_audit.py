"""Regression and negative controls. Only the standard library is required."""
from copy import deepcopy
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import audit
import example
import independent


class AuditTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.feed = self.root / "synthetic.zip"
        example.build(self.feed)
        self.stops, self.scheduled, self.indirect, count, info = audit.index_feed(self.feed)
        self.assertEqual(count, 5)
        self.baseline, self.changes = audit.compare(self.stops, self.scheduled, self.indirect)
        self.report = {
            "summary": {"validatorVersion": "9.0.1", "dateForValidation": "2026-12-28"},
            "notices": [{"code": "stop_without_stop_time", "severity": "WARNING",
                         "totalNotices": 4, "sampleNotices": [
                             {"stopId": key} for key in sorted(self.baseline)]}],
        }
        self.write(self.report)

    def write(self, body):
        (self.root / "system_errors.json").write_text('{"notices":[]}', encoding="utf-8")
        (self.root / "report.json").write_text(json.dumps(body), encoding="utf-8")

    def test_examples(self):
        self.assertEqual(self.baseline, {"G-1", "M-1", "P-1", "U-1"})
        self.assertEqual({r["stop"] for r in self.changes}, {"M-1", "P-1", "G-1"})
        self.assertEqual({r["stop"] for r in self.changes if r["uncoded_scheduled"]}, {"G-1", "M-1"})
        self.assertEqual([r["stop"] for r in self.changes if r["mode_mismatch"]], ["M-1"])

    def test_qualifying_sibling_can_serve_multiple_modes(self):
        self.scheduled["M-used"].add(("2", "2"))
        _, changes = audit.compare(self.stops, self.scheduled, self.indirect)
        self.assertFalse(any(r["mode_mismatch"] for r in changes))

    def test_actual_trip_mode_takes_precedence(self):
        self.scheduled["M-used"] = {("2", "3")}
        _, changes = audit.compare(self.stops, self.scheduled, self.indirect)
        row, = [r for r in changes if r["stop"] == "M-1"]
        self.assertEqual(row["uncoded_route_modes"], ["2"])
        self.assertTrue(row["mode_mismatch"])

    def test_unknown_mode_is_not_a_mismatch(self):
        self.stops["M-1"]["vehicle_type"] = ""
        _, changes = audit.compare(self.stops, self.scheduled, self.indirect)
        self.assertFalse(any(r["mode_mismatch"] for r in changes))

    def test_no_station_filter_for_blank_parent(self):
        self.stops["G-1"]["parent_station"] = ""
        _, changes = audit.compare(self.stops, self.scheduled, self.indirect)
        self.assertNotIn("G-1", {r["stop"] for r in changes})

    def test_location_group(self):
        target = self.root / "groups.zip"
        with ZipFile(self.feed) as original, ZipFile(target, "x") as z:
            for name in original.namelist():
                data = original.read(name)
                if name == "stop_times.txt":
                    lines = data.decode().splitlines()
                    lines[0] += ",location_group_id"
                    for i in range(1, len(lines)):
                        lines[i] += ","
                    lines[1] = lines[1].replace(",M-used,1,", ",,1,local")
                    data = ("\n".join(lines) + "\n").encode()
                z.writestr(name, data)
            z.writestr("location_group_stops.txt", "location_group_id,stop_id\nlocal,M-used\nlocal,P-1\n")
        stops, direct, indirect, *_ = audit.index_feed(target)
        self.assertEqual(indirect, {"M-used", "P-1"})
        baseline, changes = audit.compare(stops, direct, indirect)
        self.assertEqual(baseline, {"G-1", "M-1", "U-1"})
        self.assertEqual([r["stop"] for r in changes], ["G-1"])
        with self.assertRaisesRegex(ValueError, "location groups"):
            independent.verify(target, self.root, {})

    def test_wrong_total_duplicate_wrong_id_and_truncation(self):
        for change in ["total", "duplicate", "mismatch", "partial"]:
            with self.subTest(change=change):
                body = deepcopy(self.report)
                group = body["notices"][0]
                sample = group["sampleNotices"]
                if change == "total":
                    group["totalNotices"] += 1
                elif change == "duplicate":
                    sample[0] = deepcopy(sample[1])
                elif change == "mismatch":
                    sample[0]["stopId"] = "absent"
                else:
                    sample.pop()
                self.write(body)
                with self.assertRaises(ValueError):
                    audit.verify_official(self.root, self.baseline)

    def test_report_metadata(self):
        audit.verify_official(self.root, self.baseline, "2026-12-28")
        with self.assertRaisesRegex(ValueError, "date"):
            audit.verify_official(self.root, self.baseline, "2025-12-28")
        self.report["summary"]["validatorVersion"] = "other"
        self.write(self.report)
        with self.assertRaisesRegex(ValueError, "version"):
            audit.verify_official(self.root, self.baseline)

    def test_sql_rejects_relabelled_result(self):
        result = audit.analyze(self.feed, self.root)
        self.assertTrue(independent.verify(self.feed, self.root, result)["ids_match"])
        result["changes"][0]["stop"] = "U-1"
        with self.assertRaisesRegex(ValueError, "SQL disagreement"):
            independent.verify(self.feed, self.root, result)


if __name__ == "__main__":
    unittest.main()
