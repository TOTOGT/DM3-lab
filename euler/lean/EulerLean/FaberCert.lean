/-
  FaberCert.lean  -- UNTESTED (no Lean toolchain available to the author; CI is the only compiler).

  WHAT THIS IS.  A finite, exact certificate for the Faber polynomials P_1..P_4 of
      f = q^-1 + c1 q + c2 q^2 + ...,   P_m(f) = q^-m + O(q).
  Laurent series are NOT formalised.  Instead we multiply by q^m: with F := q*f = 1 + c1 q^2 + c2 q^3 + ...,
      q^m * P_m(f)  =  sum_k a_k q^(m-k) F^k   (X^k -> q^(m-k) F^k, constant a_0 -> a_0 q^m),
  and  P_m(f) = q^-m + O(q)  <=>  q^m P_m(f) - 1 is divisible by q^(m+1).
  F is modelled as  1 + c1 q^2 + ... + c_{m-1} q^m + q^(m+1) * h  with an ARBITRARY tail h
  (h absorbs c_m, c_{m+1}, ...), in an arbitrary commutative ring S, q arbitrary in S.
  Each theorem exhibits an explicit cofactor r with  (q^m P_m(f) - 1) = q^(m+1) * r  (computed by sympy,
  checked here by `ring`).  The polynomials P_m themselves were computed independently (faber.py, sympy,
  exact) and appear in the definitions below; the content of the theorem is that they have the defining property.
  NOT covered: uniqueness of P_m, the link to an actual formal Laurent series (only the finite bookkeeping above),
  and any statement about replicability / modularity.
-/
import Mathlib

open Polynomial

namespace FaberCert
variable {S : Type*} [CommRing S]

/-- q^1 * P_1(f), with P_1(X) = X  and F = q*f. -/
def H1 (q F : S) : S :=
  F

theorem faber1_cert (q h : S) :
    H1 q (1 + q^2 * h) - 1
      = q^2 * (h) := by
  unfold H1; ring

theorem faber1_dvd (q h : S) :
    q^2 ∣ H1 q (1 + q^2 * h) - 1 :=
  ⟨_, faber1_cert q h⟩

#print axioms faber1_cert
#print axioms faber1_dvd

/-- q^2 * P_2(f), with P_2(X) = X^2 - 2*c1  and F = q*f. -/
def H2 (q F : S) (c1 : S) : S :=
  F^2 - 2*c1*q^2

theorem faber2_cert (q h : S) (c1 : S) :
    H2 q (1 + c1 * q^2 + q^3 * h) c1 - 1
      = q^3 * (c1^2*q + 2*c1*h*q^2 + h^2*q^3 + 2*h) := by
  unfold H2; ring

theorem faber2_dvd (q h : S) (c1 : S) :
    q^3 ∣ H2 q (1 + c1 * q^2 + q^3 * h) c1 - 1 :=
  ⟨_, faber2_cert q h c1⟩

#print axioms faber2_cert
#print axioms faber2_dvd

/-- q^3 * P_3(f), with P_3(X) = X^3 - 3*X*c1 - 3*c2  and F = q*f. -/
def H3 (q F : S) (c1 : S) (c2 : S) : S :=
  F^3 - 3*F*c1*q^2 - 3*c2*q^3

theorem faber3_cert (q h : S) (c1 : S) (c2 : S) :
    H3 q (1 + c1 * q^2 + c2 * q^3 + q^4 * h) c1 c2 - 1
      = q^4 * (c1^3*q^2 + 3*c1^2*c2*q^3 + 3*c1^2*h*q^4 + 3*c1*c2^2*q^4 + 6*c1*c2*h*q^5 + 3*c1*c2*q + 3*c1*h^2*q^6 + 3*c1*h*q^2 + c2^3*q^5 + 3*c2^2*h*q^6 + 3*c2^2*q^2 + 3*c2*h^2*q^7 + 6*c2*h*q^3 + h^3*q^8 + 3*h^2*q^4 + 3*h) := by
  unfold H3; ring

theorem faber3_dvd (q h : S) (c1 : S) (c2 : S) :
    q^4 ∣ H3 q (1 + c1 * q^2 + c2 * q^3 + q^4 * h) c1 c2 - 1 :=
  ⟨_, faber3_cert q h c1 c2⟩

#print axioms faber3_cert
#print axioms faber3_dvd

/-- q^4 * P_4(f), with P_4(X) = X^4 - 4*X^2*c1 - 4*X*c2 + 2*c1^2 - 4*c3  and F = q*f. -/
def H4 (q F : S) (c1 : S) (c2 : S) (c3 : S) : S :=
  F^4 - 4*F^2*c1*q^2 - 4*F*c2*q^3 + q^4*(2*c1^2 - 4*c3)

theorem faber4_cert (q h : S) (c1 : S) (c2 : S) (c3 : S) :
    H4 q (1 + c1 * q^2 + c2 * q^3 + c3 * q^4 + q^5 * h) c1 c2 c3 - 1
      = q^5 * (c1^4*q^3 + 4*c1^3*c2*q^4 + 4*c1^3*c3*q^5 + 4*c1^3*h*q^6 + 6*c1^2*c2^2*q^5 + 12*c1^2*c2*c3*q^6 + 12*c1^2*c2*h*q^7 + 4*c1^2*c2*q^2 + 6*c1^2*c3^2*q^7 + 12*c1^2*c3*h*q^8 + 4*c1^2*c3*q^3 + 6*c1^2*h^2*q^9 + 4*c1^2*h*q^4 + 4*c1*c2^3*q^6 + 12*c1*c2^2*c3*q^7 + 12*c1*c2^2*h*q^8 + 8*c1*c2^2*q^3 + 12*c1*c2*c3^2*q^8 + 24*c1*c2*c3*h*q^9 + 16*c1*c2*c3*q^4 + 12*c1*c2*h^2*q^10 + 16*c1*c2*h*q^5 + 4*c1*c3^3*q^9 + 12*c1*c3^2*h*q^10 + 8*c1*c3^2*q^5 + 12*c1*c3*h^2*q^11 + 16*c1*c3*h*q^6 + 4*c1*c3*q + 4*c1*h^3*q^12 + 8*c1*h^2*q^7 + 4*c1*h*q^2 + c2^4*q^7 + 4*c2^3*c3*q^8 + 4*c2^3*h*q^9 + 4*c2^3*q^4 + 6*c2^2*c3^2*q^9 + 12*c2^2*c3*h*q^10 + 12*c2^2*c3*q^5 + 6*c2^2*h^2*q^11 + 12*c2^2*h*q^6 + 2*c2^2*q + 4*c2*c3^3*q^10 + 12*c2*c3^2*h*q^11 + 12*c2*c3^2*q^6 + 12*c2*c3*h^2*q^12 + 24*c2*c3*h*q^7 + 8*c2*c3*q^2 + 4*c2*h^3*q^13 + 12*c2*h^2*q^8 + 8*c2*h*q^3 + c3^4*q^11 + 4*c3^3*h*q^12 + 4*c3^3*q^7 + 6*c3^2*h^2*q^13 + 12*c3^2*h*q^8 + 6*c3^2*q^3 + 4*c3*h^3*q^14 + 12*c3*h^2*q^9 + 12*c3*h*q^4 + h^4*q^15 + 4*h^3*q^10 + 6*h^2*q^5 + 4*h) := by
  unfold H4; ring

theorem faber4_dvd (q h : S) (c1 : S) (c2 : S) (c3 : S) :
    q^5 ∣ H4 q (1 + c1 * q^2 + c2 * q^3 + c3 * q^4 + q^5 * h) c1 c2 c3 - 1 :=
  ⟨_, faber4_cert q h c1 c2 c3⟩

#print axioms faber4_cert
#print axioms faber4_dvd

/-- Corollary in R[X] (coefficient form) for m = 4 : coefficients 0..4 of q^4 P_4(f) - 1 vanish
    where F = 1 + c1 q^2 + c2 q^3 + c3 q^4 + q^5 h. -/
theorem faber4_coeffs {R : Type*} [CommRing R] (c1 c2 c3 : R) (h : R[X]) :
    ∀ d < 5, (H4 (X : R[X]) (1 + C c1 * X^2 + C c2 * X^3 + C c3 * X^4 + X^5 * h)
                (C c1) (C c2) (C c3) - 1).coeff d = 0 := by
  have hd := faber4_dvd (X : R[X]) h (C c1) (C c2) (C c3)
  exact Polynomial.X_pow_dvd_iff.mp hd

#print axioms faber4_coeffs

end FaberCert
