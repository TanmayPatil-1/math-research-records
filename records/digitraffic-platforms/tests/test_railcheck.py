"""Small controls independent of the Finnish observations. Run from the record root."""
import io
import csv
from pathlib import Path
import tempfile
import unittest
from contextlib import redirect_stdout,redirect_stderr
from unittest.mock import patch
from zipfile import ZipFile
import sys

from google.transit import gtfs_realtime_pb2 as gt

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import railcheck


class Checks(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.zip = Path(folder.name)/"schedule.zip"
        self.pb = Path(folder.name)/"feed.pb"
        self.tables = {
            "stops": [["stop_id","stop_name","parent_station","location_type"],
                      ["L","Local","","1"],["L1","Local, 1","L","0"],["L2","Local 2","L","0"],
                      ["R","Remote","","1"],["R1","Remote 1","R",""]],
            "trips": [["trip_id","route_id","direction_id","service_id"],["T","train","0","Week"]],
            "stop_times": [["trip_id","stop_sequence","stop_id"],["T","10","L1"],["T","25","R1"]],
            "calendar": [["service_id","start_date","end_date",*railcheck.WEEK],
                         ["Week","20261201","20261231","1","1","1","1","1","0","0"]]
        }
        self.feed = gt.FeedMessage()
        self.feed.header.gtfs_realtime_version="2.0"
        self.feed.header.timestamp=1798514448
        self.entity = self.feed.entity.add(id="E")
        self.trip = self.entity.trip_update.trip
        self.trip.trip_id="T"
        self.trip.route_id="train"
        self.trip.start_date="20261229"
        self.trip.direction_id=0
        self.stop = self.entity.trip_update.stop_time_update.add(stop_sequence=10)
        self.stop.departure.delay=0

    def files(self):
        with ZipFile(self.zip,"w") as z:
            for name,rows in self.tables.items():
                s=io.StringIO(newline="")
                csv.writer(s).writerows(rows)
                z.writestr(name+".txt",s.getvalue().encode("utf-8-sig"))
        self.pb.write_bytes(self.feed.SerializeToString())

    def result(self):
        self.files()
        return railcheck.analyze(self.zip,[self.pb])

    def row(self):
        return self.result()["bulletins"][0]["rows"][0]

    def test_sequence_does_not_require_stop_id(self):
        self.assertEqual(self.row()["outcome"],"sequence-only")
        self.stop.stop_id=""
        self.assertEqual(self.row()["outcome"],"blank-field")
        self.assertEqual(self.row()["missing"],[])

    def test_nonconsecutive_sequence(self):
        self.stop.stop_id="R1"
        self.stop.stop_sequence=25
        self.assertEqual(self.row()["outcome"],"same-stop")
        self.stop.stop_sequence=2
        self.assertEqual(self.row()["match"],"unknown-sequence")

    def test_quoted_stop_and_direct_sibling(self):
        self.stop.stop_id="L2"
        r=self.row()
        self.assertEqual((r["scheduled_name"],r["outcome"],r["unscheduled_references"]),
                         ("Local, 1","same-station",["L2"]))

    def test_explicit_and_conflicting_platforms(self):
        self.stop.stop_time_properties.assigned_stop_id="L2"
        self.assertEqual(self.row()["outcome"],"same-station")
        self.stop.stop_id="L2"
        self.assertEqual(self.row()["outcome"],"same-station")
        self.stop.stop_id="L1"
        self.assertEqual(self.row()["outcome"],"conflicting-ids")
        self.stop.stop_id="MISSING"
        self.assertEqual(self.row()["missing"],["MISSING"])

    def test_field_present_but_blank(self):
        self.stop.stop_time_properties.assigned_stop_id=""
        self.assertEqual(self.row()["outcome"],"blank-field")

    def test_different_station_and_parent(self):
        self.stop.stop_id="R1"
        self.assertEqual(self.row()["outcome"],"different-parent")
        self.stop.stop_id="L"
        self.assertEqual(self.row()["outcome"],"not-a-platform")

    def test_unknown_reference_even_on_added_trip(self):
        self.trip.schedule_relationship=gt.TripDescriptor.ADDED
        self.stop.stop_id="wrong"
        self.assertEqual((self.row()["match"],self.row()["missing"]),("other-trip-status",["wrong"]))
        self.assertEqual(self.result()["distinct_missing_visits"],0)

    def test_repeated_bulletin_does_not_multiply_unique_visits(self):
        self.stop.stop_time_properties.assigned_stop_id="L7"
        self.files()
        result=railcheck.analyze(self.zip,[self.pb,self.pb])
        self.assertEqual(result["missing_ids"],["L7"])
        self.assertEqual(result["distinct_missing_visits"],1)

    def test_no_data_assignment_and_skip(self):
        self.stop.stop_time_properties.assigned_stop_id="L2"
        self.stop.ClearField("departure")
        self.stop.schedule_relationship=gt.TripUpdate.StopTimeUpdate.NO_DATA
        self.assertEqual(self.row()["match"],"matched")
        self.stop.schedule_relationship=gt.TripUpdate.StopTimeUpdate.SKIPPED
        self.assertEqual(self.row()["match"],"other-stop-status")

    def test_time_table_metadata(self):
        self.trip.route_id="bus"
        self.assertEqual(self.row()["match"],"metadata-conflict")
        self.trip.route_id="train"
        self.trip.direction_id=1
        self.assertEqual(self.row()["match"],"metadata-conflict")
        self.trip.trip_id="Y"
        self.assertEqual(self.row()["match"],"unknown-trip")

    def test_weekly_and_calendar_override(self):
        self.trip.start_date="20261227"
        self.assertEqual(self.row()["match"],"unconfirmed-service")
        self.tables["calendar_dates"]=[["service_id","date","exception_type"],
                                       ["Week","20261227","1"],["Week","20261229","2"]]
        self.assertEqual(self.row()["match"],"matched")
        self.trip.start_date="20261229"
        self.assertEqual(self.row()["match"],"unconfirmed-service")
        self.tables.pop("calendar")
        self.trip.start_date="20261227"
        self.assertEqual(self.row()["match"],"matched")
        self.trip.ClearField("start_date")
        self.assertEqual(self.row()["match"],"unconfirmed-service")

    def test_reject_differential_and_deletions(self):
        self.feed.header.incrementality = gt.FeedHeader.DIFFERENTIAL
        with self.assertRaisesRegex(ValueError,"Differential"):
            self.result()
        self.feed.header.incrementality=gt.FeedHeader.FULL_DATASET
        self.entity.is_deleted=True
        with self.assertRaisesRegex(ValueError,"deleted entity"):
            self.result()

    def test_reject_ambiguous_static_input(self):
        self.tables["stop_times"].append(["T","10","R1"])
        with self.assertRaisesRegex(ValueError,"duplicate key"):
            self.result()

    def test_unsupported_frequencies(self):
        self.tables["frequencies"]=[["trip_id"]]
        with self.assertRaisesRegex(ValueError,"Frequency"):
            self.result()

    def test_status_codes(self):
        def cli():
            with patch.object(sys,"argv",["railcheck",str(self.zip),str(self.pb),"--fail-on-missing"]), \
                 redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                return railcheck.main()
        self.files()
        self.assertEqual(cli(),0)
        self.stop.stop_id="X"
        self.files()
        self.assertEqual(cli(),1)
        self.pb.write_bytes(b"not a protobuf message")
        with self.assertRaises(SystemExit) as out:
            cli()
        self.assertEqual(out.exception.code,2)


if __name__ == "__main__":
    unittest.main()
