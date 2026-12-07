import Mathlib
import F8Final
-- NEGATIVE CONTROL B (additional hypothesis). A theorem that carries an extra hypothesis must not be
-- accepted at the unconditional type. This file MUST fail to elaborate.
theorem F8VerifyNegB.extra (n : ℕ) (h : n % 4 = 2) (hbig : 100 < n) :
    ∃ a b : ℕ, Euler1747.EulerGood a ∧ Euler1747.EulerGood b ∧ a + b = n :=
  F8Final.euler_1747_unconditional n h
theorem F8VerifyNegB.bad :
    ∀ n : ℕ, n % 4 = 2 → ∃ a b : ℕ, Euler1747.EulerGood a ∧ Euler1747.EulerGood b ∧ a + b = n :=
  F8VerifyNegB.extra
