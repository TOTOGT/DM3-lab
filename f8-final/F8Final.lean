import Mathlib
import RPCert.SinglePrime
import HurwitzL8g
import EDd6

/-!
# F8Final — canonical entry point (Lean 4.35.0, Mathlib 56a00585).
`L8g.SinglePrimeRP` and `RPCert.SinglePrimeRP` are the same proposition after unfolding `L8e.HeckeAt … 2 c`
(exponent `((2:ℤ) - 1)` in both). The adapter applies the CERTIFIED theorem `RPCert.singlePrimeRP_certified`;
the statement is not assumed. No other hypothesis occurs.
-/
namespace F8Final

theorem singlePrime_adapter : L8g.SinglePrimeRP :=
  fun N G ℓ hℓ hN h1 c hc => RPCert.singlePrimeRP_certified N G ℓ hℓ hN h1 c hc

theorem euler_1747_unconditional (n : ℕ) (hn4 : n % 4 = 2) :
    ∃ a b : ℕ, Euler1747.EulerGood a ∧ Euler1747.EulerGood b ∧ a + b = n :=
  EDd6.euler_1747_of_rpeigenAll (L8g.rpEigenAll_of_singlePrime singlePrime_adapter) n hn4

end F8Final

#check @F8Final.euler_1747_unconditional
#print axioms RPCert.singlePrimeRP_certified
#print axioms F8Final.singlePrime_adapter
#print axioms F8Final.euler_1747_unconditional
