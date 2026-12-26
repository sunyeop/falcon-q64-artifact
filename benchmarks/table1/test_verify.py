"""Regression checks against a recorded campaign. Also run with python3 -O."""
import json
import unittest
from pathlib import Path

import verify


ARCHIVE = Path(__file__).resolve().parents[2] / "results/campaign_20261213_d507414"


class VerificationTests(unittest.TestCase):
    def setUp(self):
        self.summary = json.loads((ARCHIVE / "avx2-sign/summary.json").read_bytes())

    def test_recorded_campaign(self):
        summaries = []
        for profile in ("scalar", "avx2"):
            for kind in ("sign", "expand"):
                summary, _ = verify.load(ARCHIVE / f"{profile}-{kind}", kind, profile)
                verify.verify_linking(summary, kind)
                summaries.append(summary)
        self.assertTrue(verify.common_conditions(summaries, False)[1])

    def test_wrong_directory(self):
        with self.assertRaisesRegex(ValueError, "profile"):
            verify.load(ARCHIVE / "avx2-expand", "expand", "scalar")

    def test_overridden_target(self):
        self.summary["flags"]["ours"].append("-march=x86-64")
        with self.assertRaisesRegex(ValueError, "flags"):
            verify.verify_profile(self.summary, "sign", "avx2")

    def test_wrong_leaf_build(self):
        make = next(c for c in self.summary["manifest"]["commands"] if c["argv"][0] == "make")
        make["executed"] = [line.replace("-c src/direct_leaf_group.c",
                                         "-DFALCON_INDEPENDENT80 -c src/direct_leaf_group.c")
                            for line in make["executed"]]
        with self.assertRaisesRegex(ValueError, "direct_leaf_group"):
            verify.verify_profile(self.summary, "sign", "avx2")

    def test_dirty_requires_opt_in(self):
        self.summary["manifest"]["source"]["clean"] = False
        with self.assertRaisesRegex(ValueError, "uncommitted"):
            verify.common_conditions([self.summary], False)
        self.assertFalse(verify.common_conditions([self.summary], True)[1])


if __name__ == "__main__":
    unittest.main()
