import Mathlib
import HurwitzL8g
import EDd6

/-!
# F8Join — the join test (hypothesis form).
`L8g.SinglePrimeRP` is the ONLY hypothesis; `L8g.rpEigenAll_of_singlePrime` must have exactly the type
`EDd6.RPEigenAll`. The unconditional theorem is `F8Final.euler_1747_unconditional` (f8-final/), which discharges
the hypothesis from `RPCert.singlePrimeRP_certified`.
-/
namespace F8Join

theorem rpEigenAll_eq (hRP : L8g.SinglePrimeRP) : EDd6.RPEigenAll :=
  L8g.rpEigenAll_of_singlePrime hRP

theorem euler_1747_of_singlePrime (hRP : L8g.SinglePrimeRP) (n : ℕ) (hn4 : n % 4 = 2) :
    ∃ a b : ℕ, Euler1747.EulerGood a ∧ Euler1747.EulerGood b ∧ a + b = n :=
  EDd6.euler_1747_of_rpeigenAll (rpEigenAll_eq hRP) n hn4

end F8Join

#check @F8Join.euler_1747_of_singlePrime
#print axioms F8Join.rpEigenAll_eq
#print axioms F8Join.euler_1747_of_singlePrime
