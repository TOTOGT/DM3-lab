import Mathlib
import F8Final
-- NEGATIVE CONTROL A (wrong conclusion: n % 4 = 0). This file MUST fail to elaborate.
theorem F8VerifyNegA.wrong :
    ∀ n : ℕ, n % 4 = 0 → ∃ a b : ℕ, Euler1747.EulerGood a ∧ Euler1747.EulerGood b ∧ a + b = n :=
  F8Final.euler_1747_unconditional
