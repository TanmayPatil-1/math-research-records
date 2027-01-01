"""Negative controls for the local evidence reader. Never edits the saved records."""

from pathlib import Path
from zipfile import ZipFile
from copy import deepcopy
import runpy
import json
import unittest

S = runpy.run_path(str(Path(__file__).with_name("verify.py")))
E = S["E"]
KEY, PARTIAL = S["KEY"], S["PARTIAL"]


class Controls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.reader = ZipFile(E / "runs.zip")
        cls.obs = S["observations"]()
        cls.lookup = S["pairs"]()
        cls.field = S["load"]((E / "field.json").read_bytes())

    @classmethod
    def tearDownClass(cls):
        cls.reader.close()

    def corrupt(self, file, old, new, message, fixture="visible_bad", arm="candidate"):
        name = f"{arm}/{fixture}/{file}"
        data = self.reader.read(name).decode()
        self.assertIn(old, data)

        def read(k):
            return (
                data.replace(old, new, 1).encode() if k == name else self.reader.read(k)
            )

        with self.assertRaisesRegex(ValueError, message):
            S["check_case"](
                read, arm, fixture, self.obs[arm][fixture + ".zip"], self.lookup
            )

    def mutate(
        self, fn, message, fixture="visible_bad", out="report.json", arm="candidate"
    ):
        name = f"{arm}/{fixture}/{out}"
        data = S["load"](self.reader.read(name))
        fn(data)
        with self.assertRaisesRegex(ValueError, message):
            S["check_case"](
                lambda k: json.dumps(data).encode()
                if k == name
                else self.reader.read(k),
                arm,
                fixture,
                self.obs[arm][fixture + ".zip"],
                self.lookup,
            )

    def test_partial_missing(self):
        self.mutate(lambda r: r.pop(PARTIAL), "optional keys")

    def test_invented_clean_map(self):
        self.mutate(
            lambda r: r.update({KEY: {}}), "optional keys", fixture="visible_fixed"
        )

    def test_blocked_is_partial(self):
        self.mutate(lambda r: r[PARTIAL].update(r[KEY]), "incorrect")

    def test_absent_check_leak(self):
        self.mutate(
            lambda r: r[KEY].update({"UnusableStopInTripValidator": []}), "incorrect"
        )

    def test_report_code_changed(self):
        self.mutate(
            lambda r: r[PARTIAL].update({"RouteNameValidator": ["invalid_url"]}),
            "incorrect",
            out="stdout.out",
        )

    def test_order_changed(self):
        self.mutate(
            lambda r: r.update({PARTIAL: dict(reversed(list(r[PARTIAL].items())))}),
            "incorrect",
        )

    def test_shared_code_count(self):
        self.mutate(
            lambda r: r["notices"][0].update(totalNotices=2),
            "notice samples",
            "parse_error",
        )

    def test_missing_actual_partial_warning(self):
        self.mutate(lambda r: r["notices"].pop(), "notice samples", out="stdout.out")

    def test_false_original_clean(self):
        self.mutate(
            lambda r: r["notices"].append({"code": "invalid_geometry"}),
            "notice samples",
            "broken_ring",
            arm="baseline",
        )

    def test_row_changed(self):
        self.mutate(
            lambda r: r["notices"][0]["sampleNotices"][0].update(csvRowNumber=2),
            "notice samples",
        )

    def test_wrong_date(self):
        self.mutate(
            lambda r: r["summary"].update(dateForValidation="2027-01-01"),
            "run settings",
        )

    def test_class_missing_stderr(self):
        self.corrupt(
            "file.err", "\n   RouteColorContrastValidator\n", "\n", "log and loader"
        )

    def test_html_wrong_caption(self):
        self.corrupt(
            "report.html",
            "Checks that ran on some rows",
            "Skipped checks",
            "HTML count",
        )

    def test_html_bad_class(self):
        self.corrupt(
            "report.html",
            "<td>RouteColorContrastValidator</td>",
            "<td>RouteNameValidator</td>",
            "HTML class",
        )

    def test_system_error(self):
        self.corrupt("system_errors.json", "[]", "[{}]", "system errors")

    def test_duplicate_key(self):
        self.corrupt(
            "report.json", '{"summary":', '{"summary":{},"summary":', "duplicate keys"
        )

    def test_bad_coverage_overlap(self):
        f = deepcopy(self.obs["candidate"]["visible_bad.zip"])
        f["partial"].append("DuplicateRouteNameValidator")
        with self.assertRaisesRegex(ValueError, "overlapping coverage"):
            S["maps"](f, self.lookup)

    def test_archive_missing(self):
        f = deepcopy(self.field)
        del f["mdb-3473"]
        with self.assertRaisesRegex(ValueError, "missing archive"):
            S["check_field"](f)

    def test_archive_sample_change(self):
        f = deepcopy(self.field)
        f["mdb-3473"]["candidate"]["notices_sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "archived notice changes"):
            S["check_field"](f)

    def test_archive_claimed_coverage(self):
        f = deepcopy(self.field)
        f["mdb-3473"]["candidate"].pop(PARTIAL)
        with self.assertRaisesRegex(ValueError, "archived mapping"):
            S["check_field"](f)


if __name__ == "__main__":
    unittest.main()
