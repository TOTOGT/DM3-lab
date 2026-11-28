import Mathlib
import DeuringAut

/-!
# DeuringGeomEnd.lean   (UNTESTED when written: CI is the only compiler)

First GEOMETRIC step: the 24 admissible parameters `(u, s, t)` of `DeuringAut` act on Mathlib's own
group of nonsingular points `W.Point` of `W : y^2 + y = x^3` (over ANY field `K` of characteristic 2)
by group endomorphisms, i.e. `AddMonoidHom`s for the Mathlib chord-tangent addition (NOT the hand-rolled
law of `DeuringTorsion3`).

## Proved here (if CI is green)
* `E K` : the Mathlib `WeierstrassCurve.Affine K` with `a1=a2=a4=a6=0`, `a3=1`.
* `actPt` : the map `(x,y) ↦ (u²x+s², u³y+u²sx+t)` on `(E K).Point` (well defined: `nsPres`).
* `slope_act` : the Mathlib `slope` transforms as `ℓ ↦ uℓ + s`.
* `actPt_add` : `actPt (P + Q) = actPt P + actPt Q` for Mathlib's addition (all cases).
* `actHom` : the resulting `AddMonoidHom`.

## NOT proved here
Composition law `actHom p ∘ actHom q = actHom (p*q)` (next), surjectivity/automorphism, the ring structure
of End(E), degree, dual, the action on E[3] agreeing with `Mq`, any isogeny that is not an automorphism.
-/

open WeierstrassCurve WeierstrassCurve.Affine DeuringAut

namespace DeuringGeomEnd

/-- `y^2 + y = x^3` as a Mathlib Weierstrass curve. -/
def E (K : Type*) [Field K] : WeierstrassCurve.Affine K :=
  { a₁ := 0, a₂ := 0, a₃ := 1, a₄ := 0, a₆ := 0 }

section
variable {K : Type*} [Field K] [DecidableEq K] [CharP K 2]

lemma two_zero : (2 : K) = 0 := by
  first
    | exact CharTwo.two_eq_zero
    | exact_mod_cast CharP.cast_eq_zero K 2

lemma negY_E (x y : K) : (E K).negY x y = y + 1 := by
  simp only [negY]
  show -y - 0 * x - 1 = y + 1
  linear_combination (-(y + 1)) * (two_zero (K := K))

lemma ne_negY (x y : K) : y ≠ (E K).negY x y := by
  rw [negY_E]
  intro h
  have h1 : (1 : K) = 0 := by linear_combination -h
  exact one_ne_zero h1

lemma eq_iff (x y : K) : (E K).Equation x y ↔ y ^ 2 + y = x ^ 3 := by
  rw [equation_iff]
  simp [E]

lemma ns_iff (x y : K) : (E K).Nonsingular x y ↔ y ^ 2 + y = x ^ 3 := by
  rw [nonsingular_iff', eq_iff]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, Or.inr ?_⟩
    simp [E, two_zero (K := K)]

lemma addX_E (x1 x2 l : K) : (E K).addX x1 x2 l = l ^ 2 - x1 - x2 := by
  simp [addX, E]

lemma addY_E (x1 x2 y1 l : K) :
    (E K).addY x1 x2 y1 l = l * (l ^ 2 - x1 - x2 - x1) + y1 + 1 := by
  rw [addY, negY_E, negAddY, addX_E]

/-- Slope of the tangent line on `E`: `x²` (char 2). -/
lemma slope_tan (x y : K) : (E K).slope x x y y = x ^ 2 := by
  rw [slope_of_Y_ne rfl (ne_negY x y), negY_E]
  have hd : y - (y + 1) = -1 := by ring
  have h1 : (3 * x ^ 2 + 2 * (E K).a₂ * x + (E K).a₄ - (E K).a₁ * y) = x ^ 2 := by
    show 3 * x ^ 2 + 2 * 0 * x + 0 - 0 * y = x ^ 2
    linear_combination x ^ 2 * (two_zero (K := K))
  rw [h1, hd]
  have : (-1 : K) = 1 := by linear_combination (-1 : K) * (two_zero (K := K))
  rw [this, div_one]

variable {u s t : K}

structure AdmK (u s t : K) : Prop where
  hu : u ^ 3 = 1
  hs : s ^ 4 = s
  ht : t ^ 2 + t = s ^ 6

lemma AdmK.u_ne (h : AdmK u s t) : u ≠ 0 := by
  intro h0
  have := h.hu
  rw [h0] at this
  norm_num at this

lemma nsPres (h : AdmK u s t) {x y : K} (hxy : (E K).Nonsingular x y) :
    (E K).Nonsingular (u ^ 2 * x + s ^ 2) (u ^ 3 * y + u ^ 2 * s * x + t) := by
  rw [ns_iff] at hxy ⊢
  exact aut_preserves (two_zero (K := K)) (r := s ^ 2) h.hu rfl
    (h.hs.symm.trans (by ring)) (h.ht.trans (by ring)) hxy

/-- The action of an admissible parameter triple on the Mathlib point group of `E`. -/
def actPt (h : AdmK u s t) : (E K).Point → (E K).Point
  | Point.zero => Point.zero
  | Point.some x y hxy =>
      Point.some (u ^ 2 * x + s ^ 2) (u ^ 3 * y + u ^ 2 * s * x + t) (nsPres h hxy)

lemma actPt_zero (h : AdmK u s t) : actPt h (0 : (E K).Point) = 0 := rfl

lemma actPt_some (h : AdmK u s t) {x y : K} (hxy : (E K).Nonsingular x y) :
    actPt h (Point.some x y hxy) =
      Point.some (u ^ 2 * x + s ^ 2) (u ^ 3 * y + u ^ 2 * s * x + t) (nsPres h hxy) := rfl

lemma some_eq {x y x' y' : K} {h1 : (E K).Nonsingular x y} {h2 : (E K).Nonsingular x' y'}
    (hx : x = x') (hy : y = y') : Point.some x y h1 = Point.some x' y' h2 := by
  subst hx
  subst hy
  rfl

lemma slope_act (h : AdmK u s t) {x1 y1 x2 y2 : K} (e1 : y1 ^ 2 + y1 = x1 ^ 3)
    (e2 : y2 ^ 2 + y2 = x2 ^ 3) (hxy : ¬(x1 = x2 ∧ y1 = (E K).negY x2 y2)) :
    (E K).slope (u ^ 2 * x1 + s ^ 2) (u ^ 2 * x2 + s ^ 2) (u ^ 3 * y1 + u ^ 2 * s * x1 + t)
        (u ^ 3 * y2 + u ^ 2 * s * x2 + t) = u * (E K).slope x1 x2 y1 y2 + s := by
  have hu0 := h.u_ne
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  by_cases hx : x1 = x2
  · rw [← hx] at e2 hxy ⊢
    have hy : y1 ≠ (E K).negY x1 y2 := fun hy => hxy ⟨rfl, hy⟩
    have hsum : (y1 + y2) * (y1 + y2 + 1) = 0 := by
      linear_combination e1 + e2 + (x1 ^ 3 + y1 * y2) * (two_zero (K := K))
    have hy12 : y1 = y2 := by
      rcases mul_eq_zero.mp hsum with h0 | h0
      · linear_combination h0 - y2 * (two_zero (K := K))
      · exfalso
        apply hy
        rw [negY_E]
        linear_combination h0 - (y2 + 1) * (two_zero (K := K))
    rw [← hy12]
    rw [slope_tan, slope_tan]
    linear_combination (x1 ^ 2 * u) * h.hu + h.hs + (u ^ 2 * x1 * s ^ 2) * (two_zero (K := K))
  · have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
    have hx' : u ^ 2 * x1 + s ^ 2 ≠ u ^ 2 * x2 + s ^ 2 := by
      intro hc
      apply hx
      exact mul_left_cancel₀ hu2 (by linear_combination hc)
    have hd' : (u ^ 2 * x1 + s ^ 2) - (u ^ 2 * x2 + s ^ 2) ≠ 0 := sub_ne_zero.mpr hx'
    rw [slope_of_X_ne hx, slope_of_X_ne hx', div_eq_iff hd']
    have key : (y1 - y2) / (x1 - x2) * (x1 - x2) = y1 - y2 := div_mul_cancel₀ _ hd
    linear_combination (-u ^ 3) * key

theorem actPt_add (h : AdmK u s t) (P Q : (E K).Point) :
    actPt h (P + Q) = actPt h P + actPt h Q := by
  rcases P with _ | ⟨x1, y1, h1⟩
  · change actPt h ((0 : (E K).Point) + Q) = actPt h 0 + actPt h Q
    rw [zero_add, actPt_zero, zero_add]
  rcases Q with _ | ⟨x2, y2, h2⟩
  · change actPt h (Point.some x1 y1 h1 + (0 : (E K).Point)) =
      actPt h (Point.some x1 y1 h1) + actPt h 0
    rw [add_zero, actPt_zero, add_zero]
  have e1 := (ns_iff x1 y1).1 h1
  have e2 := (ns_iff x2 y2).1 h2
  have hu0 := h.u_ne
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  by_cases hxy : x1 = x2 ∧ y1 = (E K).negY x2 y2
  · have hx : u ^ 2 * x1 + s ^ 2 = u ^ 2 * x2 + s ^ 2 := by rw [hxy.1]
    have hy : u ^ 3 * y1 + u ^ 2 * s * x1 + t =
        (E K).negY (u ^ 2 * x2 + s ^ 2) (u ^ 3 * y2 + u ^ 2 * s * x2 + t) := by
      obtain ⟨hx1, hy1⟩ := hxy
      rw [negY_E] at hy1 ⊢
      rw [hy1, hx1]
      linear_combination h.hu
    rw [Point.add_of_Y_eq hxy.1 hxy.2, actPt_zero, actPt_some, actPt_some,
      Point.add_of_Y_eq hx hy]
  · have hxy' : ¬(u ^ 2 * x1 + s ^ 2 = u ^ 2 * x2 + s ^ 2 ∧
        u ^ 3 * y1 + u ^ 2 * s * x1 + t =
          (E K).negY (u ^ 2 * x2 + s ^ 2) (u ^ 3 * y2 + u ^ 2 * s * x2 + t)) := by
      rintro ⟨a, b⟩
      apply hxy
      have hx1 : x1 = x2 := mul_left_cancel₀ hu2 (by linear_combination a)
      refine ⟨hx1, ?_⟩
      rw [negY_E] at b ⊢
      linear_combination b - (u ^ 2 * s) * hx1 - (y1 - y2) * h.hu
    rw [Point.add_some hxy, actPt_some, actPt_some, actPt_some, Point.add_some hxy']
    apply some_eq
    · rw [slope_act h e1 e2 hxy]
      simp only [addX_E]
      linear_combination
        (s ^ 2 - u * (E K).slope x1 x2 y1 y2 * s) * (two_zero (K := K))
    · rw [slope_act h e1 e2 hxy]
      simp only [addX_E, addY_E]
      linear_combination h.hu +
        (s ^ 3 - (E K).slope x1 x2 y1 y2 ^ 2 * s * u ^ 2) * (two_zero (K := K))

/-- Each admissible parameter triple gives a group endomorphism of Mathlib's `(E K).Point`. -/
def actHom (h : AdmK u s t) : (E K).Point →+ (E K).Point :=
  AddMonoidHom.mk' (actPt h) (actPt_add h)

end

end DeuringGeomEnd

#print axioms DeuringGeomEnd.two_zero
#print axioms DeuringGeomEnd.negY_E
#print axioms DeuringGeomEnd.ne_negY
#print axioms DeuringGeomEnd.eq_iff
#print axioms DeuringGeomEnd.ns_iff
#print axioms DeuringGeomEnd.addX_E
#print axioms DeuringGeomEnd.addY_E
#print axioms DeuringGeomEnd.slope_tan
#print axioms DeuringGeomEnd.nsPres
#print axioms DeuringGeomEnd.actPt_zero
#print axioms DeuringGeomEnd.actPt_some
#print axioms DeuringGeomEnd.some_eq
#print axioms DeuringGeomEnd.slope_act
#print axioms DeuringGeomEnd.actPt_add
#print axioms DeuringGeomEnd.actHom
