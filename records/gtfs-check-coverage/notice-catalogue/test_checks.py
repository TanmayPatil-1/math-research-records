"""Negative controls. Run with python3 -IB test_checks.py from the extracted archive."""
import contextlib
import io
import json
import runpy
import shutil
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
LOOKUP = runpy.run_path(str(HERE / "lookup.py"))
VERIFY = runpy.run_path(str(HERE / "verify.py"))
DATA = HERE / "evidence"


class NegativeControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.by_key, cls.names = VERIFY["inventory"](DATA)

    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.path = Path(scratch.name) / "data"
        shutil.copytree(DATA, self.path)

    def test_dropped_factory_pair(self):
        candidate = self.path / "pairs.tsv"
        rows = candidate.read_text(encoding="utf-8").splitlines()
        candidate.write_text("\n".join(r for r in rows if "forbidden_real_time_booking_field_value" not in r)
                             + "\n", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "forbidden_real_time_booking_field_value"):
            VERIFY["compare"](candidate, self.by_key)

    def test_duplicate_candidate(self):
        candidate = self.path / "pairs.tsv"
        rows = candidate.read_text(encoding="utf-8").splitlines()
        candidate.write_text("\n".join(rows + [rows[-1]]) + "\n", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "duplicate"):
            VERIFY["compare"](candidate, self.by_key)

    def test_misattributed_share(self):
        path = self.path / "parse_error.tsv"
        text = path.read_text(encoding="utf-8")
        path.write_text(text.replace(VERIFY["TRIP"], VERIFY["AGENCY"]), encoding="utf-8")
        attempts, observed = VERIFY["runtime"](self.path, self.by_key)
        # Both classes can emit this code, but only one ran in this fixture.
        with self.assertRaisesRegex(ValueError, "emission while skipped"):
            VERIFY["controls"](self.path, self.names, attempts, observed)

    def test_mismatched_reports(self):
        path = self.path / "reports.json"
        data = json.loads(path.read_text(encoding="utf-8"))
        data["absent"]["instrumented"]["notices"][0]["totalNotices"] += 1
        path.write_text(json.dumps(data), encoding="utf-8")
        attempts, observed = VERIFY["runtime"](self.path, self.by_key)
        with self.assertRaisesRegex(ValueError, "probe perturbed CLI"):
            VERIFY["controls"](self.path, self.names, attempts, observed)

    def test_no_truncated_log(self):
        with self.assertRaisesRegex(ValueError, "complete"):
            LOOKUP["classify"]("INFO: Validation took 0.01 seconds\n")

    def test_unknown_and_conflicting_labels(self):
        for blocked, absent in [(["FutureValidator"], []), ([VERIFY["TRIP"]], [VERIFY["TRIP"]])]:
            with self.subTest(blocked=blocked), contextlib.redirect_stdout(io.StringIO()):
                with self.assertRaises(ValueError):
                    LOOKUP["describe"](self.names, {"parse_blocked": blocked, "absent": absent})


if __name__ == "__main__":
    unittest.main()
