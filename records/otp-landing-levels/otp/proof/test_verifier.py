"""Check that selected incorrect copies of the recorded output are rejected."""

from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))

from prepare import PACKET, dump, read
from verify import check_api, check_route, graph, indexed, network, semantics

EVIDENCE = PACKET / "evidence"
CASE = "sparseLevels"
REQUEST = CASE, "G0", "G8", "none"
ROUTE_KEY = ("case_id", "origin", "destination", "filter")
HOP_KEY = ("case_id", "pathway_id", "origin", "destination")


def rows(name):
    return read((EVIDENCE / ("after_" + name + ".csv")).read_bytes())


class VerifierTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.stops, cls.levels, links, _ = network(PACKET / (CASE + ".zip"))
        cls.hops = indexed(rows("hops"), HOP_KEY)
        cls.routes = indexed(rows("routes"), ROUTE_KEY)
        cls.movements = {k[1:]: v for k, v in cls.hops.items() if k[0] == CASE}
        cls.edges, cls.graph = graph(cls.stops, links, cls.movements, "none")
        cls.metrics = indexed(rows("costs"), ROUTE_KEY)[REQUEST]

    def test_hop(self):
        original = self.movements["local", "G0", "G8"]
        semantics(original, self.stops, self.levels, "after")
        for field, wrong in (
            ("levels", "8.0"),
            ("board", "8.0"),
            ("vertical_direction", "UNKNOWN"),
            ("from_name", "Gallery"),
            ("observed_ms", "250000"),
        ):
            with self.subTest(field=field), self.assertRaises(ValueError):
                semantics(original | {field: wrong}, self.stops, self.levels, "after")

    def test_route(self):
        original = self.routes[REQUEST]
        comparison = self.edges, self.graph, self.movements
        check_route(original, self.metrics, *comparison)
        for label, route, cost in (
            ("time", {"elapsed_ms": "99999"}, {}),
            ("cost", {}, {"weight": "237.0"}),
            ("direction", {}, {"elevators": "DOWN"}),
            ("endpoint", {"vertices": "G8|G0"}, {}),
            (
                "higher-cost stairs",
                {"elapsed_ms": "9022", "links": "stairs"},
                {"weight": "451.1", "elevators": ""},
            ),
            (
                "false disconnection",
                {"elapsed_ms": "", "routes": "0", "links": "", "vertices": ""},
                {"weight": "", "elevators": ""},
            ),
        ):
            with self.subTest(case=label), self.assertRaises(ValueError):
                check_route(original | route, self.metrics | cost, *comparison)

    def test_stair_controls(self):
        # Expected costs are expressed in thousandths of a cost unit, like the verifier.
        scenarios = (
            ("shortStairs", 1.0, 250000, "local", "stairs"),
            ("shortStairs", 1.33, 187950, "stairs", "stairs"),
            ("sparseLevels", 1.0, 600000, "local", "local"),
            ("sparseLevels", 1.33, 451100, "local", "stairs"),
            ("countedStairs", 1.0, 60000000, "local", "local"),
            ("countedStairs", 1.33, 45110000, "local", "local"),
        )
        for case, speed, cost, fixed, trial in scenarios:
            folder = EVIDENCE / "mapped" if speed == 1.0 else EVIDENCE
            stops, _, links, _ = network(PACKET / (case + ".zip"))
            movements = {k[1:]: v for k, v in self.hops.items() if k[0] == case}
            edges, _ = graph(stops, links, movements, "none", speed)
            self.assertEqual(edges["stairs", "G0", "G8"][1], cost)
            for stage in ("before", "after", "experimental"):
                with self.subTest(case=case, speed=speed, stage=stage):
                    routes = indexed(
                        read((folder / (stage + "_routes.csv")).read_bytes()), ROUTE_KEY
                    )
                    for a, b in (("G0", "G8"), ("G8", "G0")):
                        winner = trial if stage == "experimental" else fixed
                        self.assertEqual(routes[case, a, b, "none"]["links"], winner)
                        self.assertEqual(routes[case, a, b, "stepFree"]["links"], "local")

    def test_graphql(self):
        original = list(rows("api"))
        check_api(EVIDENCE / "after_api.csv", self.hops, self.routes)
        with TemporaryDirectory() as folder:
            copy = Path(folder) / "copy.csv"
            copy.write_bytes(dump([original[0] | {"from_name": "Missing"}, *original[1:]]))
            with self.assertRaisesRegex(ValueError, "GraphQL mismatch"):
                check_api(copy, self.hops, self.routes)
            copy.write_bytes(dump(original[1:]))
            with self.assertRaisesRegex(ValueError, "GraphQL coverage"):
                check_api(copy, self.hops, self.routes)


if __name__ == "__main__":
    unittest.main()
