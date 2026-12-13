#!/usr/bin/env python3
"""Regression tests for declaration-specific R10 evidence parsing."""
import importlib.util
from pathlib import Path
import unittest

spec = importlib.util.spec_from_file_location("gate", Path(__file__).with_name("f8u_verify_gate.py"))
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)

NAME = "F8Final.euler_1747_unconditional"
GOOD = "'" + NAME + "' depends on axioms: [propext, Classical.choice, Quot.sound]"
BAD = "'" + NAME + "' depends on axioms: [propext, Unauthorized.test]"
NONE = "'" + NAME + "' does not depend on any axioms"

class AxiomReports(unittest.TestCase):
    def test_standard(self):
        self.assertEqual(gate.axiom_set(GOOD, NAME), gate.STD)

    def test_multiline(self):
        self.assertEqual(gate.axiom_set(GOOD.replace(", ", ",\n "), NAME), gate.STD)

    def test_no_axioms(self):
        self.assertEqual(gate.axiom_set(NONE, NAME), set())

    def test_missing(self):
        self.assertIsNone(gate.axiom_set("", NAME))

    def test_duplicate_identical(self):
        self.assertTrue(gate.axiom_failures(GOOD+"\n"+GOOD, [NAME]))

    def test_conflict_after(self):
        self.assertTrue(gate.axiom_failures(GOOD+"\n"+BAD, [NAME]))

    def test_conflict_before(self):
        self.assertTrue(gate.axiom_failures(BAD+"\n"+GOOD, [NAME]))

    def test_conflict_no_axioms(self):
        self.assertTrue(gate.axiom_failures(GOOD+"\n"+NONE, [NAME]))

    def test_empty_entry(self):
        self.assertTrue(gate.axiom_failures(GOOD.replace("propext,", "propext,,"), [NAME]))

    def test_repeated_axiom(self):
        self.assertTrue(gate.axiom_failures(GOOD.replace("propext,", "propext, propext,"), [NAME]))

    def test_unanchored(self):
        self.assertTrue(gate.axiom_failures("prefix "+GOOD, [NAME]))

    def test_mixed_unanchored_after(self):
        self.assertTrue(gate.axiom_failures(GOOD+"\n"+"prefix "+BAD, [NAME]))

    def test_mixed_unanchored_before(self):
        self.assertTrue(gate.axiom_failures("prefix "+BAD+"\n"+GOOD, [NAME]))

    def test_unterminated(self):
        self.assertTrue(gate.axiom_failures(GOOD[:-1], [NAME]))

    def test_disallowed(self):
        self.assertTrue(gate.axiom_failures(BAD, [NAME]))

    def test_other_declaration(self):
        self.assertEqual(gate.axiom_set(GOOD+"\n"+BAD.replace(NAME, "Other.target"), NAME), gate.STD)

    def test_no_axioms_followed_by_other_report(self):
        other = "'Other.target' depends on axioms: [propext]"
        self.assertEqual(gate.axiom_set(NONE + "\n" + other, NAME), set())
        self.assertEqual(gate.axiom_set(NONE + "\n" + other, "Other.target"), {"propext"})
        self.assertFalse(gate.axiom_failures(NONE + "\n" + other, [NAME, "Other.target"]))

    def test_no_axioms_between_other_reports(self):
        before = "'Before.x' depends on axioms: [propext]"
        after = "'After.y' does not depend on any axioms"
        log = "\n".join([before, NONE, after])
        self.assertEqual(gate.axiom_set(log, NAME), set())
        self.assertEqual(gate.axiom_set(log, "After.y"), set())

    def test_no_axioms_trailing_junk_still_rejected(self):
        self.assertIsNone(gate.axiom_set(NONE + " extra\n'Other.target' depends on axioms: [propext]", NAME))

    def test_no_axioms_duplicate_still_rejected(self):
        self.assertTrue(gate.axiom_failures(NONE + "\n" + NONE, [NAME]))

    def test_negative_control(self):
        name = "F8Verify.NegC.t"
        log = GOOD.replace(NAME, name).replace("Quot.sound", "F8Verify.NegC.cheat")
        self.assertIn("F8Verify.NegC.cheat", gate.axiom_set(log, name))
        self.assertTrue(gate.axiom_failures(log, [name]))

if __name__ == "__main__":
    unittest.main(verbosity=2)
