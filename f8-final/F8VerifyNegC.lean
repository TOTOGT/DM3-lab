import Mathlib
import F8Final
-- NEGATIVE CONTROL C (unauthorized axiom). This file elaborates, but its axiom report contains
-- `F8VerifyNegC.cheat`; the allow-list gate MUST reject that report.
axiom F8VerifyNegC.cheat :
    ∀ n : ℕ, n % 4 = 2 → ∃ a b : ℕ, Euler1747.EulerGood a ∧ Euler1747.EulerGood b ∧ a + b = n
theorem F8VerifyNegC.t :
    ∀ n : ℕ, n % 4 = 2 → ∃ a b : ℕ, Euler1747.EulerGood a ∧ Euler1747.EulerGood b ∧ a + b = n :=
  F8VerifyNegC.cheat
#print axioms F8VerifyNegC.t
