import Mathlib

/-!
# DeuringSmooth.lean   (UNTESTED when written: CI is the only compiler)

Non-singularity of `E : Y^2 Z + Y Z^2 = X^3` (equivalently `y^2 + y = x^3`) in characteristic 2.

The partial derivatives are written out as explicit polynomials (`FX, FY, FZ`); this file does NOT use
`MvPolynomial.pderiv`, so "these are the partials of `Fc`" is a hand computation recorded in `euler_identity`
(Euler's relation `X FX + Y FY + Z FZ = 3 Fc`, checked as a ring identity), not a derived fact.

## Proved here (if CI is green)
* Affine: `∂/∂y (y^2 + y - x^3) = 2y + 1 = 1` when `2 = 0`, so no affine point is singular, over ANY comm. ring
  with `2 = 0` (`affine_dy`, `affine_nonsingular`).
* Projective: with `FX = 3X^2`, `FY = 2YZ + Z^2`, `FZ = Y^2 + 2YZ`; in a domain of characteristic 2 the
  partials vanish simultaneously only at `X = Y = Z = 0` (`proj_nonsingular`).
* `euler_identity`.

## NOT proved here
Genus 1, the discriminant as a Weierstrass invariant, that `E` is an elliptic curve in the sense of any library,
supersingularity, the group law.
-/

namespace DeuringSmooth

def Fc {R : Type*} [CommRing R] (X Y Z : R) : R := Y ^ 2 * Z + Y * Z ^ 2 - X ^ 3
def FX {R : Type*} [CommRing R] (X _Y _Z : R) : R := -(3 * X ^ 2)
def FY {R : Type*} [CommRing R] (_X Y Z : R) : R := 2 * Y * Z + Z ^ 2
def FZ {R : Type*} [CommRing R] (_X Y Z : R) : R := Y ^ 2 + 2 * Y * Z

theorem euler_identity {R : Type*} [CommRing R] (X Y Z : R) :
    X * FX X Y Z + Y * FY X Y Z + Z * FZ X Y Z = 3 * Fc X Y Z := by
  unfold FX FY FZ Fc; ring

/-- `∂/∂y (y^2 + y - x^3) = 2y + 1`. -/
def affine_dy {R : Type*} [CommRing R] (y : R) : R := 2 * y + 1

theorem affine_nonsingular {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (y : R) :
    affine_dy y = 1 := by
  unfold affine_dy; rw [h2]; ring

theorem proj_nonsingular {R : Type*} [CommRing R] [IsDomain R] (h2 : (2 : R) = 0) (X Y Z : R)
    (hx : FX X Y Z = 0) (hy : FY X Y Z = 0) (hz : FZ X Y Z = 0) : X = 0 ∧ Y = 0 ∧ Z = 0 := by
  unfold FX FY FZ at *
  have hX : X ^ 2 = 0 := by linear_combination (-1 : R) * hx + (-(X ^ 2)) * h2
  have hZ : Z ^ 2 = 0 := by linear_combination hy + (-(Y * Z)) * h2
  have hY : Y ^ 2 = 0 := by linear_combination hz + (-(Y * Z)) * h2
  exact ⟨pow_eq_zero_iff (two_ne_zero) |>.mp hX, pow_eq_zero_iff (two_ne_zero) |>.mp hY,
    pow_eq_zero_iff (two_ne_zero) |>.mp hZ⟩

end DeuringSmooth

#print axioms DeuringSmooth.euler_identity
#print axioms DeuringSmooth.affine_nonsingular
#print axioms DeuringSmooth.proj_nonsingular
