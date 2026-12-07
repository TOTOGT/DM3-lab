import Mathlib
import F8Final

/-!
# F8Verify — R9 verification assertion (separate file; F8Final.lean is frozen and untouched)

Lean itself checks that the certified theorem has the intended type, so the gate no longer depends on
how a `#check` happens to be printed. The target statement and the meaning of `EulerGood` are written
below independently of F8Final.lean. If the certified theorem had a different type (different
conclusion, an extra hypothesis) or `EulerGood` meant something else, this file would not elaborate.

Target: HHKK Theorem 1.1 (hexagon:2611.00370v1): "Every positive integer n ≡ 2 (mod 4) admits a
decomposition n = a + b, a, b ∈ A", with A = {a ∈ ℤ>0 : p ∣ a ⟹ p ≡ 1 (mod 4)} (p prime).
-/
namespace F8Verify

/-- `EulerGood` is, definitionally, the set A of HHKK Theorem 1.1. -/
theorem eulerGood_is_A (a : ℕ) :
    Euler1747.EulerGood a ↔ (0 < a ∧ ∀ p : ℕ, p.Prime → p ∣ a → p % 4 = 1) := Iff.rfl

/-- The certified theorem has exactly this type. -/
theorem statement_matches :
    ∀ n : ℕ, n % 4 = 2 → ∃ a b : ℕ, Euler1747.EulerGood a ∧ Euler1747.EulerGood b ∧ a + b = n :=
  F8Final.euler_1747_unconditional

end F8Verify

#print axioms F8Verify.eulerGood_is_A
#print axioms F8Verify.statement_matches
