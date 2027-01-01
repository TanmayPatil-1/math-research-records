"""Small independent checks of path identity, count semantics and route validation."""

from copy import deepcopy
from dataclasses import replace
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import engine
import itineraries
import nearby
import replay
import schedules
import stations
from project import GATE, PLATFORM


class StationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.s5 = stations.Graph(replay.S5, mapped=True)
        cls.fixture = stations.Graph(replay.FIXTURE, mapped=True)

    def test_both_directions_and_price_difference(self):
        for u, v in ((GATE, PLATFORM), (PLATFORM, GATE)):
            old = stations.Searches(self.s5, "original", "native").best(u, v)
            trial = stations.Searches(self.s5, "mode", "native").best(u, v)
            omitted = stations.Searches(self.s5, "original", "omit").best(u, v)
            self.assertEqual((old.elapsed, old.cost, old.ties), (30_000, 300_000_000, 1))
            self.assertEqual((trial.elapsed, trial.cost, trial.ties), (161_000, 322_000_000, 1))
            self.assertEqual(omitted, trial)
            self.assertTrue(self.s5.stair(old))
            self.assertFalse(self.s5.stair(trial))

    def test_nonzero_counts_use_both_signs(self):
        arc = self.s5.arcs["139053", GATE, "000300817007"]
        self.assertEqual(stations.cost(arc, "original", "native"), (250_000_000, 5000))
        for n in (-19, 19):
            signed = replace(arc, count=n)
            self.assertEqual(stations.cost(signed, "original", "native"), (25_000_000_000, 5000))
            self.assertEqual(stations.cost(signed, "mode", "native"), stations.cost(arc, "mode", "native"))
            historical = 250_000_000 if n < 0 else 25_000_000_000
            self.assertEqual(stations.cost(signed, "positive", "native"), (historical, 5000))

    def test_walk_and_coincident_fallback(self):
        for name, elapsed, weight in (("absent", 5000, 10), ("zero", 0, 1), ("walkway", 5000, 10)):
            edge = self.fixture.arcs[name, name + "A", name + "B"]
            for source in ("mode", "original"):
                self.assertEqual(stations.cost(edge, source, "walk"), (weight * 1_000_000, elapsed))
        zero = self.fixture.arcs["zero", "zeroA", "zeroB"]
        self.assertEqual(stations.cost(zero, "mode", "native"), (1_000_000, 0))

    def test_wrong_mode_cost_is_detected(self):
        data = replay.station_files("mapped", "s5")["original"]
        with self.assertRaisesRegex(ValueError, "sum differs"):
            replay.candidate_probe(replay.S5, "s5", "mapped", data)

    def test_reject_correctly_summed_but_more_expensive_path(self):
        rows = stations.parse(replay.station_files("mapped", "s5")["mode"])
        r = next(v for v in rows if v["origin"] == GATE and v["policy"] == "native")
        with self.assertRaisesRegex(ValueError, "nonminimum Java path"):
            stations.Searches(self.s5, "original", "native").match(GATE, PLATFORM, r)

    def test_reject_disconnected_links(self):
        rows = stations.parse(replay.station_files("mapped", "s5")["original"])
        r = next(v for v in rows if v["origin"] == GATE and v["policy"] == "native")
        r["ids"] = "139059|138988"
        with self.assertRaisesRegex(ValueError, "unknown arc"):
            stations.Searches(self.s5, "original", "native").match(GATE, PLATFORM, r)


class TimetableTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        _, cls.rides = schedules.s5(replay.S5)
        cls.data = itineraries.unpack(replay.EVIDENCE / "original.json.gz")
        cls.variables = dict(engine.tests(True))

    def test_inclusive_boarding_boundary(self):
        for t, expected in (("10:02:24", "314853916"), ("10:02:25", "314853876")):
            key = "time-" + t
            first = itineraries.validate_case(key, self.data[key], self.variables[key], self.rides)
            self.assertEqual(first["trip"], expected)

    def test_reject_skipped_earliest_service(self):
        key = "time-10:02:24"
        with self.assertRaisesRegex(ValueError, "first train differs"):
            itineraries.validate_case(key, self.data["time-10:02:25"], self.variables[key], self.rides)

    def test_reject_unconfirmed_trip_flag(self):
        reply = deepcopy(self.data["gate-chair"])
        train = reply["edges"][0]["node"]["legs"][1]
        train["trip"]["wheelchairAccessible"] = "UNKNOWN"
        with self.assertRaisesRegex(ValueError, "train accessibility"):
            itineraries.validate_case("gate-chair", reply, self.variables["gate-chair"], self.rides)

    def test_reject_wrong_day(self):
        reply = deepcopy(self.data["gate-chair"])
        reply["edges"][0]["node"]["legs"][1]["serviceDate"] = "2026-12-29"
        with self.assertRaisesRegex(ValueError, "service day mismatch"):
            itineraries.validate_case("gate-chair", reply, self.variables["gate-chair"], self.rides)

    def test_nearby_center_and_submetre_examples(self):
        queries = dict(nearby.requests())
        self.assertEqual(len(queries), 441)
        self.assertEqual(queries[nearby.CENTER], self.variables["gate-chair"])
        grid = itineraries.unpack(nearby.SUPPLEMENT / "replies.json.gz")
        for key, expected in (("grid-+00+01", False), ("grid-+01+00", True), ("grid--09-10", True)):
            departures = [grid[n][key]["edges"][0]["node"]["legs"][1]["start"]["scheduledTime"]
                          for n in ("original", "mode")]
            self.assertEqual(departures[0] != departures[1], expected)


if __name__ == "__main__":
    unittest.main()
