"""Offline unit tests for the source join and the rules that reject false matches."""
import copy
import json
import sys
from tempfile import TemporaryDirectory
from pathlib import Path
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check
from static import example


class PlatformChecks(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "synthetic.zip"
        example.build(self.path)
        self.warn = {"notices": [{"code": "stop_without_stop_time", "totalNotices": 4,
                     "sampleNotices": [{"stopId": s} for s in ("G-1", "M-1", "P-1", "U-1")]}]}
        self.trip = dict(trip_id="TR", start_date="20261228", start_time="09:00:00", route_id="R")
        self.row = dict(stop_id="G-1", stop_sequence=1, departure={"time": 1798466400})
        self.update = dict(trip=self.trip, stop_time_update=[self.row])
        self.data = {"header": {"timestamp": 1798466395}, "entity": [{"id": "e", "trip_update": self.update}]}

    def result(self):
        return check.trace(self.data, self.warn, self.path)[0]

    def reason(self):
        return self.result()["entries"][0]["outcome"]

    def test_offline_record(self):
        ev = check.EVIDENCE
        result, _ = check.trace(check.json_file(ev/"trips.json.gz"), check.json_file(ev/"warnings.json"),
                                projection=check.json_file(ev/"schedule-extract.json"))
        self.assertEqual(result, check.json_file(ev/"expected.json"))
        self.assertEqual((result["matched"], result["warning_references"], result["explicit_assignments"]), (4,6,0))

    def test_actual_and_explicit_modes(self):
        self.assertEqual(self.reason(), "direct-reference")
        self.row.clear()
        self.row.update(stop_sequence=1, stop_time_properties={"assigned_stop_id": "G-1"},
                        schedule_relationship="NO_DATA")
        self.assertEqual(self.reason(), "explicit-assignment")
        self.row["stop_id"] = "P-1"
        self.assertEqual(self.reason(), "inconsistent-stop-ids")

    def test_bus_bay_does_not_justify_a_train_platform(self):
        self.trip.update(trip_id="TB", route_id="B", start_time="08:00:00")
        self.row["stop_id"] = "M-1"
        self.assertEqual(self.reason(), "mode-conflict")
        self.row["stop_id"] = "G-1"
        self.assertEqual(self.reason(), "no-common-station")

    def test_coded_sibling_and_absent_sequence(self):
        self.row.update(stop_id="P-1", stop_sequence=2)
        self.assertEqual(self.reason(), "not-uncoded-to-coded")
        self.row["stop_sequence"] = 222
        self.assertEqual(self.reason(), "unknown-static-stop")
        self.row.pop("stop_sequence")
        self.assertEqual(self.reason(), "unknown-trip-or-sequence")

    def test_status_checks(self):
        for rel in ["CANCELED", "ADDED", "NEW", "DELETED", "REPLACEMENT", "UNSCHEDULED"]:
            self.trip["schedule_relationship"] = rel
            self.assertEqual(self.reason(), "excluded-trip-" + rel)
        self.trip.pop("schedule_relationship")
        for rel in ["SKIPPED", "NO_DATA", "UNSCHEDULED"]:
            self.row["schedule_relationship"] = rel
            self.assertEqual(self.reason(), "excluded-stop-" + rel)
        self.row.pop("schedule_relationship")
        self.row.pop("departure")
        self.assertEqual(self.reason(), "no-timed-prediction")

    def test_unusable_time(self):
        for val in [None, 0, -1]:
            self.row["departure"] = {"time": val}
            self.assertEqual(self.reason(), "no-timed-prediction")
        self.row["arrival"] = {"time": 1798466400}
        self.row.pop("departure")
        self.assertEqual(self.reason(), "direct-reference")

    def test_status_and_id_controls(self):
        self.warn["notices"].append({"code": "unrelated_error", "severity": "ERROR"})
        with self.assertRaisesRegex(ValueError, "Resolve GTFS errors"):
            self.result()
        self.warn["notices"].pop()
        self.data["entity"][0]["is_deleted"] = True
        with self.assertRaisesRegex(ValueError, "deleted entity"):
            self.result()
        del self.data["entity"][0]["is_deleted"]
        _, d = check.trace(self.data, self.warn, self.path)
        d["trips"]["TR"]["direction"] = "0"
        self.trip["direction_id"] = 1
        r = check.trace(self.data, self.warn, projection=d)[0]
        self.assertEqual(r["entries"][0]["outcome"], "wrong-direction")

    def test_service_date_and_exceptions(self):
        row = dict(self.trip)
        self.trip["start_date"] = "20260101"
        self.assertEqual(self.reason(), "unconfirmed-service")
        self.trip.update(row)
        a, s, date = self.result(), "D", "20261228"
        self.assertEqual(a["matched"], 1)
        _, d = check.trace(self.data, self.warn, self.path)
        d["exceptions"][s] = {date:"2"}
        self.assertFalse(check.active(d, s, date))
        d["calendar"][s]["monday"] = "0"
        d["exceptions"][s][date] = "1"
        self.assertTrue(check.active(d, s, date))

    def test_trip_metadata(self):
        self.trip["start_time"] = "00:00:01"
        self.assertEqual(self.reason(), "different-start-time")
        self.trip["route_id"] = "B"
        self.assertEqual(self.reason(), "wrong-route")
        self.trip["trip_id"] = "unknown"
        self.assertEqual(self.reason(), "unknown-trip-or-sequence")

    def test_warning_integrity(self):
        group = self.warn["notices"][0]
        group["sampleNotices"][0]["stopId"] = "S"
        with self.assertRaisesRegex(ValueError,"warning set differ"):
            self.result()
        group["sampleNotices"][0]["stopId"] = "M-1"
        with self.assertRaisesRegex(ValueError,"Incomplete or repeated"):
            self.result()
        group["sampleNotices"].pop(0)
        with self.assertRaisesRegex(ValueError,"Incomplete or repeated"):
            self.result()

    def test_nonobservations(self):
        self.row.update(stop_id="G-used")
        self.assertEqual(self.result()["warning_references"], 0)
        self.data["header"]["incrementality"] = "DIFFERENTIAL"
        with self.assertRaisesRegex(ValueError, "differential"):
            self.result()

    def test_double_count(self):
        other = copy.deepcopy(self.data["entity"][0])
        self.data["entity"].append(other)
        with self.assertRaisesRegex(ValueError,"Duplicate"):
            self.result()
        other["id"] = "different"
        with self.assertRaisesRegex(ValueError,"Repeated qualifying"):
            self.result()

    def test_duplicate_field(self):
        bad = self.path.with_suffix(".json")
        bad.write_text('{"start_date":"a","start_date":"b"}', encoding="utf-8")
        with self.assertRaisesRegex(ValueError,"Duplicate field"):
            check.json_file(bad)


if __name__ == "__main__":
    unittest.main()
