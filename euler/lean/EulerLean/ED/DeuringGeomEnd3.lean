import Mathlib
import DeuringAut
import DeuringGeomEnd
import DeuringGeomEnd2

/-!
# DeuringGeomEnd3.lean   (UNTESTED when written: CI is the only compiler)

The pointwise identity  `C(P) + C(P) + P + I(P) + J(P) + K(P) = O`  on Mathlib's point group of
`y^2 + y = x^3` over a field `K` of characteristic 2 containing a root `ω` of `ω^2 + ω + 1`, proved
from Mathlib's chord-tangent addition (no division-ring hypothesis, no centralizer theorem).

Route: `P + IP` has chord slope `x + ω²`; `JP + KP` has slope `x`; their sum has slope `ω x² + ω²`; and
`2·CP` is a tangent doubling.  The final x-coordinates agree and the y-coordinates are opposite, so the
sum is zero.  Each coordinate identity is a polynomial identity modulo `y² + y = x³`, `ω² + ω + 1 = 0`, `2 = 0`.

## NOT proved here
That `AddMonoid.End` is a division ring or equals the algebraic endomorphism ring; the action on `E[3]`;
degree and duality.
-/

open WeierstrassCurve WeierstrassCurve.Affine DeuringAut DeuringGeomEnd DeuringGeomEnd2

namespace DeuringGeomEnd3

section
variable {K : Type*} [Field K] [DecidableEq K] [CharP K 2] {ω : K}

lemma add_ne {x1 y1 x2 y2 : K} (h1 : (E K).Nonsingular x1 y1) (h2 : (E K).Nonsingular x2 y2)
    (hx : x1 ≠ x2) (l : K) (hl : l * (x1 - x2) = y1 - y2) :
    ∃ h3 : (E K).Nonsingular (l ^ 2 - x1 - x2) (l * (l ^ 2 - x1 - x2 - x1) + y1 + 1),
      Point.some x1 y1 h1 + Point.some x2 y2 h2 = Point.some _ _ h3 := by
  have hs : (E K).slope x1 x2 y1 y2 = l := by
    rw [slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx)]
    exact hl.symm
  have hns := nonsingular_add h1 h2 (fun hxy => hx hxy.1)
  rw [hs, addX_E, addY_E] at hns
  refine ⟨hns, ?_⟩
  rw [Point.add_of_X_ne hx]
  apply some_eq
  · rw [hs, addX_E]
  · rw [hs, addY_E]

lemma dbl {x y : K} (h : (E K).Nonsingular x y) :
    ∃ h3 : (E K).Nonsingular ((x ^ 2) ^ 2 - x - x) (x ^ 2 * ((x ^ 2) ^ 2 - x - x - x) + y + 1),
      Point.some x y h + Point.some x y h = Point.some _ _ h3 := by
  have hne : y ≠ (E K).negY x y := ne_negY x y
  have hns := nonsingular_add h h (fun hxy => hne hxy.2)
  rw [slope_tan, addX_E, addY_E] at hns
  refine ⟨hns, ?_⟩
  rw [Point.add_self_of_Y_ne hne]
  apply some_eq
  · rw [slope_tan, addX_E]
  · rw [slope_tan, addY_E]

lemma abstract_sum (A B C D P : (E K).Point) :
    A + A + P + B + C + D = (A + A) + ((P + B) + (C + D)) := by abel

lemma omega_ne (hω : ω ^ 2 + ω + 1 = 0) : ω ≠ 0 := by
  intro h0
  rw [h0] at hω
  norm_num at hω

theorem sum_zero (hω : ω ^ 2 + ω + 1 = 0) (P : (E K).Point) :
    actPt (admC hω) P + actPt (admC hω) P + P + actPt (admI hω) P + actPt (admJ hω) P
      + actPt (admK hω) P = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · show (0 : (E K).Point) + 0 + 0 + 0 + 0 + 0 = 0
    simp
  · have e := (ns_iff x y).1 h
    have hω0 := omega_ne hω
    rw [actPt_some (admC hω) h, actPt_some (admI hω) h, actPt_some (admJ hω) h,
      actPt_some (admK hω) h, abstract_sum]
    obtain ⟨hD2, eD2⟩ := dbl (nsPres (admC hω) h)
    obtain ⟨hA, eA⟩ := add_ne h (nsPres (admI hω) h)
      (fun hh => one_ne_zero (show (1 : K) = 0 by linear_combination (-1) * hh))
      (x + ω ^ 2) (by linear_combination 0*e)
    obtain ⟨hB, eB⟩ := add_ne (nsPres (admJ hω) h) (nsPres (admK hω) h)
      (fun hh => one_ne_zero (show (1 : K) = 0 by linear_combination (-1) * hh + (0) * e + (-ω^2 + ω + 1) * hω + (-ω) * (two_zero (K := K))))
      x (by linear_combination (-ω^2*x + ω*x + 2*x) * hω + (-2*ω*x - x) * (two_zero (K := K)))
    obtain ⟨hD, eD⟩ := add_ne hA hB
      (fun hh => hω0 (by linear_combination hh - (0) * e - (2*ω^2 - 2*ω + 2*x + 1) * hω - (-ω*x - x - 1) * (two_zero (K := K))))
      (ω * x ^ 2 + ω ^ 2) (by linear_combination (ω^4 + 2*ω^3*x^2 - ω^3 - 2*ω^2*x^2 - 2*ω^2*x + ω^2 + 2*ω*x^3 + ω*x^2 + 2*ω*x - 2*x^3 - 2*x^2 + x) * hω + (-ω*x + x^3 + x^2) * (two_zero (K := K)))
    rw [eD2, eA, eB, eD]
    exact Point.add_of_Y_eq (by linear_combination (ω^6*x^4 - ω^5*x^4 + ω^3*x^4 - ω^2*x^4 - ω^2 - 2*ω*x^2 + ω + 2*x^2 - 1) * hω + (-2*x) * (two_zero (K := K))) (by rw [negY_E]; linear_combination (ω^10*x^6 - ω^9*x^6 + ω^7*x^6 - ω^6*x^6 + ω^4*x^6 - 3*ω^4*x^3 - ω^4 - ω^3*x^6 + 3*ω^3*x^3 - 2*ω^3*x^2 + ω^3 - 3*ω^2*x^4 + 2*ω^2*x^2 + ω^2*x - ω^2 + 3*ω*x^4 + ω*x^3 - ω*x^2 - ω*x + ω*y - x^3 - x^2 - 3*x - y) * hω + (-3*ω*x^3 + 2*ω*x + 2*x^2 + 2*x - 1) * (two_zero (K := K)))

/-- The pointwise identity as an equality of additive endomorphisms:
`C + C + 1 + I + J + K = 0` in `AddMonoid.End (E K).Point`. -/
theorem relCS (hω : ω ^ 2 + ω + 1 = 0) :
    aE (admC hω) + aE (admC hω) + 1 + aE (admI hω) + aE (admJ hω) + aE (admK hω) = 0 := by
  refine AddMonoidHom.ext fun P => ?_
  first | exact sum_zero hω P | simpa [aE] using sum_zero hω P

end

end DeuringGeomEnd3

#print axioms DeuringGeomEnd3.add_ne
#print axioms DeuringGeomEnd3.dbl
#print axioms DeuringGeomEnd3.sum_zero
#print axioms DeuringGeomEnd3.relCS
