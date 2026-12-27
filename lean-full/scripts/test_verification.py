"""Regression tests for the full proof report, including cold and cached builds."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stdout
from io import StringIO
import unittest

from full_build import log_build
import compare_profiles as cmp
import verify_full as v


MATH = "FalconQ64.Math.Example"
RUST = "FalconQ64.Refine.Example"
NAMES = [MATH, RUST]
MATH_REPORT = f"'{MATH}' depends on axioms: [propext,\n Classical.choice]"
RUST_REPORT = f"'{RUST}' depends on axioms: [Quot.sound, shake.Shake256]"
INVENTORY = "INVENTORY modules=2 declarations=30 proofs=11 external=9 axioms=8"
CLOSURE = "FalconQ64 source closure sha256 " + "5d" * 32
FINISHED = "ok shared (2 dependencies and targets)"
MARKER = "Checked axiom allowlist for 2 declarations"
COMPILED = "built FalconQ64.Test (1.3s)\nbuilt FalconQ64 (0.1s)"
LOG = "\n".join([COMPILED, INVENTORY, MATH_REPORT, RUST_REPORT, MARKER, CLOSURE, FINISHED])


class Interfaces(unittest.TestCase):
    def test_order_and_output(self):
        tasks = [("type", MATH), ("def", RUST)]
        log = f"@@type {MATH}\nx\n@@def {RUST}\ny\n"
        self.assertEqual(list(cmp.parse(tasks, log).values()), ["x", "y"])
        for changed in [log + log, "warning\n" + log, log.replace("\ny", ""),
                        log.replace("@@def", "@@type"), log.replace(MATH, RUST)]:
            with self.assertRaises(SystemExit):
                cmp.parse(tasks, changed)

    def test_public_and_profile_differences(self):
        tasks, _ = cmp.commands(cmp.PUBLIC)
        a = {key: "same" for key in tasks}
        leaf = ("def", cmp.LEAF)
        b = {**a, leaf: "different"}
        ax = {name: ["Quot.sound"] for name in cmp.PUBLIC}
        result = cmp.compare(a, b, ax, ax)
        self.assertEqual(result["public_types"], 10)
        self.assertEqual(result["type_differences"], [])
        with self.assertRaises(SystemExit):
            cmp.compare(a, b, ax, {**ax, cmp.PUBLIC[0]: ["propext"]})
        for key in tasks:
            changed = {**b, key: "same" if key == leaf else "changed"}
            with self.subTest(key=key), self.assertRaises(SystemExit):
                cmp.compare(a, changed, ax, ax)
            del changed[key]
            with self.subTest(missing=key), self.assertRaises(SystemExit):
                cmp.compare(a, changed, ax, ax)


class Reports(unittest.TestCase):
    def inspect(self, log):
        with redirect_stdout(StringIO()):
            return v.inspect_reports("shared", log, NAMES)

    def test_parallel_module_reports(self):
        # Stress separate text and newline writes as in an unbuffered run.
        from time import sleep

        class YieldingOutput(StringIO):
            def write(self, s):
                n = super().write(s)
                sleep(0)
                return n

        reports = [f"built FalconQ64.Test{i} (0.1s)\nwarning {i}" for i in range(120)]
        with redirect_stdout(YieldingOutput()) as output:
            with ThreadPoolExecutor(max_workers=6) as pool:
                list(pool.map(log_build, reports))
        lines = output.getvalue().splitlines()
        self.assertEqual(len(lines), 2 * len(reports))
        self.assertCountEqual(["\n".join(lines[i:i+2]) for i in range(0, len(lines), 2)], reports)

    def test_inline_and_final(self):
        early = [MATH_REPORT, "'helper' does not depend on any axioms", RUST_REPORT]
        report = self.inspect("\n".join([*early, LOG]) + "\n")
        self.assertEqual(report["module_axiom_reports"], 3)
        self.assertEqual(list(report["printed_axioms"]), NAMES)
        self.assertEqual(report["printed_axioms"][MATH], ["Classical.choice", "propext"])
        self.assertEqual(report["root_sha256"], "5d" * 32)

    def test_lean_warnings(self):
        prefix = "\n".join([
            "Some Folder/A.lean:7:3: warning: unused argument",
            "Hint: prefix the name to silence this warning:",
            "B.lean:25:0: warning(deprecated): use the new name",
            "warning: unknown option",
        ])
        self.assertEqual(self.inspect(prefix + "\n" + LOG)["lean_warnings"], 3)
        self.assertEqual(self.inspect(LOG)["lean_warnings"], 0)

    def test_cached(self):
        self.assertEqual(self.inspect(LOG.replace(COMPILED, ""))["module_axiom_reports"], 0)

    def test_missing_duplicate_or_malformed(self):
        for line in [INVENTORY, MATH_REPORT, RUST_REPORT, MARKER, CLOSURE, FINISHED]:
            for replacement in ["", line + "\n" + line, line[:-1]]:
                with self.subTest(line=line, replacement=replacement), self.assertRaises(SystemExit):
                    self.inspect(LOG.replace(line, replacement))

    def test_wrong_order(self):
        with self.assertRaises(SystemExit):
            self.inspect(LOG.replace(MATH_REPORT + "\n" + RUST_REPORT,
                                     RUST_REPORT + "\n" + MATH_REPORT))

    def test_inline_cannot_replace_final(self):
        with self.assertRaises(SystemExit):
            self.inspect(MATH_REPORT + "\n" + LOG.replace(MATH_REPORT, ""))

    def test_inconsistent_inline(self):
        with self.assertRaises(SystemExit):
            self.inspect(MATH_REPORT.replace("propext", "Quot.sound") + "\n" + LOG)

    def test_untrusted_axioms(self):
        for bad in ["sorryAx", "other.assumption", "shake.Shake256Reader.read"]:
            changed = MATH_REPORT.replace("propext", bad)
            for log in [LOG.replace(MATH_REPORT, changed), changed + "\n" + LOG]:
                with self.subTest(bad=bad), self.assertRaises(SystemExit):
                    self.inspect(log)
        with self.assertRaises(SystemExit):
            self.inspect(LOG.replace("shake.Shake256", "shake.unknown"))

    def test_mismatched_counts_or_profile(self):
        for old, new in [("modules=2", "modules=3"), ("proofs=11", "proofs=31"),
                         ("external=9", "external=5"), ("axioms=8", "axioms=7"),
                         ("ok shared", "ok independent80")]:
            with self.subTest(old=old), self.assertRaises(SystemExit):
                self.inspect(LOG.replace(old, new))

    def test_final_theorems(self):
        finals = ["Inputs.full", "Inputs.paper", "Oracle.paper", "Inputs.integer", "Oracle.integer",
                  "Inputs.theorem5", "Oracle.theorem5",
                  "Inputs.theorem5_reached", "Oracle.theorem5_reached"]
        names = [f"FalconQ64.Refine.FullRust.Forgery.{f}_{n}" for f in finals for n in (512, 1024)]
        names += [f"FalconQ64.Refine.FullRust.Forgery.{kind}.theorem5_public"
                  for kind in ("Inputs", "Oracle")]
        for profile in v.PROFILES:
            self.assertTrue(set(names) <= set(v.read_declarations(profile)))
        axioms = ", ".join(sorted(v.STANDARD | v.EXTERNAL))
        rows = [f"'{n}' depends on axioms: [{axioms}]" for n in names]
        log = "\n".join([COMPILED, INVENTORY, *rows, MARKER.replace("2", str(len(names))),
                          CLOSURE, FINISHED])
        with redirect_stdout(StringIO()):
            result = v.inspect_build("shared", log, names, fresh=True)
            self.assertEqual(result["compiled_modules"], 2)
            for broken in [log.replace(COMPILED, ""), log.replace("FalconQ64.Test", "FalconQ64"),
                           log.replace(COMPILED, COMPILED.replace("\n", "")),
                           log.replace(axioms, "propext", 1),
                           log.replace(rows[-1], rows[-1].replace(axioms, "propext"))]:
                with self.assertRaises(SystemExit):
                    v.inspect_build("shared", broken, names, fresh=True)


if __name__ == "__main__":
    unittest.main()
