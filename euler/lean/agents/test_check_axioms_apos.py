"""Fixtures cover false-positive/false-negative risks in unattended axiom gates."""

import unittest

from check_axioms_apos import check_reports


class AxiomGateFixtures(unittest.TestCase):
    def test_adjacent_standard_report_cannot_hide_first_external_axiom(self):
        log = "'ED.first' depends on axioms: [External.RP]\n" \
              "'ED.second' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        result = check_reports(log, ["ED.first", "ED.second"])
        self.assertFalse(result["ok"])
        self.assertEqual(result["targets"][0]["axioms"], ["External.RP"])
        self.assertTrue(result["targets"][1]["ok"])

    def test_wrapped_list_is_one_report(self):
        log = "'ED.wrapped' depends on axioms:\n [propext,\n Classical.choice,\n Quot.sound]\n"
        self.assertTrue(check_reports(log, ["ED.wrapped"])["ok"])

    def test_missing_report_fails_even_when_neighbor_is_allowed(self):
        result = check_reports("'ED.other' depends on axioms: [propext]\n", ["ED.missing"])
        self.assertFalse(result["ok"])
        self.assertIn("missing", result["targets"][0]["error"])

    def test_sorry_ax_fails(self):
        result = check_reports("'ED.bad' depends on axioms: [propext, sorryAx]\n", ["ED.bad"])
        self.assertFalse(result["ok"])
        self.assertIn("sorryAx", result["targets"][0]["error"])

    def test_native_decide_axiom_fails_standard_allowlist(self):
        result = check_reports("'ED.bad' depends on axioms: [Lean.ofReduceBool]\n", ["ED.bad"])
        self.assertFalse(result["ok"])

    def test_duplicate_report_fails(self):
        result = check_reports("'ED.dup' depends on axioms: [propext]\n" * 2, ["ED.dup"])
        self.assertFalse(result["ok"])
        self.assertIn("duplicate", result["targets"][0]["error"])

    def test_declaration_names_are_exact_not_regexes(self):
        result = check_reports("'EDXtarget' depends on axioms: [propext]\n", ["ED.target"])
        self.assertFalse(result["ok"])

    def test_unterminated_list_cannot_borrow_neighbors_bracket(self):
        log = "'ED.first' depends on axioms: [propext\n" \
              "'ED.second' depends on axioms: [Quot.sound]\n"
        result = check_reports(log, ["ED.first", "ED.second"])
        self.assertFalse(result["ok"])
        self.assertIn("unterminated", result["targets"][0]["error"])
        self.assertTrue(result["targets"][1]["ok"])

    def test_no_axioms_report_is_valid(self):
        self.assertTrue(check_reports("'ED.pure' does not depend on any axioms\n", ["ED.pure"])["ok"])

    def test_nonreport_text_does_not_count(self):
        result = check_reports("warning: 'ED.fake' depends on axioms: [propext]\n", ["ED.fake"])
        self.assertFalse(result["ok"])

    def test_empty_entry_fails(self):
        result = check_reports("'ED.bad' depends on axioms: [propext,]\n", ["ED.bad"])
        self.assertFalse(result["ok"])


class PrimedNameFixtures(unittest.TestCase):
    """Declaration names may contain apostrophes; reports must still be matched exactly."""

    STD = "[propext, Classical.choice, Quot.sound]"

    def test_single_prime_name_is_accepted(self):
        log = f"'ED.Psi_T'' depends on axioms: {self.STD}\n"
        result = check_reports(log, ["ED.Psi_T'"])
        self.assertTrue(result["ok"])
        self.assertEqual(result["targets"][0]["axioms"], ["propext", "Classical.choice", "Quot.sound"])

    def test_multiple_apostrophes_are_accepted(self):
        for name in ["ED.f''", "ED.f'''", "ED.a'b", "ED.a'b'", "ED.f'_g'"]:
            with self.subTest(name=name):
                log = f"'{name}' depends on axioms: {self.STD}\n"
                self.assertTrue(check_reports(log, [name])["ok"])

    def test_primed_and_unprimed_reports_stay_distinct(self):
        log = "'ED.Psi_T' depends on axioms: [propext]\n'ED.Psi_T'' depends on axioms: [sorryAx]\n"
        result = check_reports(log, ["ED.Psi_T", "ED.Psi_T'"])
        self.assertTrue(result["targets"][0]["ok"])
        self.assertFalse(result["targets"][1]["ok"])
        self.assertIn("sorryAx", result["targets"][1]["error"])
        self.assertFalse(result["ok"])

    def test_unprimed_report_cannot_satisfy_primed_target(self):
        result = check_reports(f"'ED.Psi_T' depends on axioms: {self.STD}\n", ["ED.Psi_T'"])
        self.assertFalse(result["ok"])
        self.assertIn("missing", result["targets"][0]["error"])

    def test_primed_report_cannot_satisfy_unprimed_or_other_prime_count(self):
        log = f"'ED.f'' depends on axioms: {self.STD}\n"
        for target in ["ED.f", "ED.f'''", "ED.f'a"]:
            with self.subTest(target=target):
                result = check_reports(log, [target])
                self.assertFalse(result["ok"])
                self.assertIn("missing", result["targets"][0]["error"])

    def test_missing_primed_receipt_fails_next_to_present_neighbors(self):
        log = f"'ED.a' depends on axioms: {self.STD}\n'ED.c' depends on axioms: {self.STD}\n"
        result = check_reports(log, ["ED.a", "ED.b'", "ED.c"])
        self.assertFalse(result["ok"])
        self.assertEqual([t["ok"] for t in result["targets"]], [True, False, True])

    def test_duplicate_primed_receipts_fail(self):
        log = f"'ED.f'' depends on axioms: {self.STD}\n" * 2
        result = check_reports(log, ["ED.f'"])
        self.assertFalse(result["ok"])
        self.assertIn("duplicate", result["targets"][0]["error"])

    def test_unexpected_axiom_on_primed_name_fails(self):
        for bad in ["sorryAx", "External.RP", "Lean.ofReduceBool"]:
            with self.subTest(axiom=bad):
                log = f"'ED.f'' depends on axioms: [propext, {bad}]\n"
                result = check_reports(log, ["ED.f'"])
                self.assertFalse(result["ok"])
                self.assertIn(bad, result["targets"][0]["error"])

    def test_malformed_primed_reports_fail(self):
        cases = {
            "unterminated": "'ED.f'' depends on axioms: [propext\n'ED.g' depends on axioms: [Quot.sound]\n",
            "no_bracket": "'ED.f'' depends on axioms: propext\n",
            "empty_entry": "'ED.f'' depends on axioms: [propext,]\n",
            "nested_bracket": "'ED.f'' depends on axioms: [propext, [Quot.sound]]\n",
        }
        for label, log in cases.items():
            with self.subTest(case=label):
                self.assertFalse(check_reports(log, ["ED.f'"])["ok"])

    def test_primed_no_axioms_report_is_valid(self):
        self.assertTrue(check_reports("'ED.f'' does not depend on any axioms\n", ["ED.f'"])["ok"])
        self.assertFalse(check_reports("'ED.f'' does not depend on any axioms extra\n", ["ED.f'"])["ok"])

    def test_wrapped_primed_list_is_one_report(self):
        log = "'ED.f'' depends on axioms:\n [propext,\n Classical.choice,\n Quot.sound]\n"
        self.assertTrue(check_reports(log, ["ED.f'"])["ok"])

    def test_primed_report_cannot_borrow_neighbors_bracket(self):
        log = "'ED.f'' depends on axioms: [propext\n" \
              f"'ED.g'' depends on axioms: {self.STD}\n"
        result = check_reports(log, ["ED.f'", "ED.g'"])
        self.assertFalse(result["targets"][0]["ok"])
        self.assertIn("unterminated", result["targets"][0]["error"])
        self.assertTrue(result["targets"][1]["ok"])

    def test_nonreport_text_with_primed_name_does_not_count(self):
        log = f"warning: 'ED.f'' depends on axioms: {self.STD}\n"
        self.assertFalse(check_reports(log, ["ED.f'"])["ok"])

    def test_names_remain_exact_for_primed_targets(self):
        result = check_reports(f"'EDXf'' depends on axioms: {self.STD}\n", ["ED.f'"])
        self.assertFalse(result["ok"])

    def test_regex_metacharacters_in_target_do_not_match(self):
        result = check_reports(f"'ED.f'' depends on axioms: {self.STD}\n", ["ED.f.*"])
        self.assertFalse(result["ok"])

    def test_adjacent_primed_reports_do_not_merge_into_one_name(self):
        log = f"'ED.a'' depends on axioms: {self.STD}\n'ED.b'' depends on axioms: {self.STD}\n"
        self.assertTrue(check_reports(log, ["ED.a'", "ED.b'"])["ok"])
        self.assertFalse(check_reports(log, ["ED.a' depends on axioms: [propext, Classical.choice, Quot.sound]"])["ok"])


if __name__ == "__main__":
    unittest.main()
