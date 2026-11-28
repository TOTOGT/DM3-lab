import Mathlib

/-!
# DeuringFrobenius.lean   (UNTESTED when written: CI is the only compiler)

Generic (any field of characteristic 2) algebra for `E : y^2 + y = x^3`, using the explicit Weierstrass
chord-tangent formulas `addG` (`a1 = a2 = 0`, `a3 = 1`, as in `DeuringTorsion3`, now over an arbitrary field).

## Proved here (if CI is green)
* `dbl_formula` : `P + P = (x^4, y^4 + 1)` for `P = (x, y)` on the curve (derived from `addG`).
* `neg_dbl` : `-(P + P) = (x^4, y^4)`.  In other words the 4-power Frobenius equals the map `P ↦ -(2P)`
  (`frob_eq_negdbl`), so over F4 Frobenius acts as multiplication by -2.
* `map_addG` : `addG` commutes with any ring homomorphism of fields (in particular with Frobenius powers).
* `frob_iter_eq` : `(Frob_4)^k = (P ↦ -(P+P))^k` on curve points, for all `k`.

## NOT proved here
1. That `addG` is the group law of the elliptic curve (associativity etc.) over a general field: cited
   (Silverman III.2.3), not formalized.  Consequently the statement "`(−2)^k` is multiplication by the
   integer `(−2)^k`" and the field-degree formula `d_p = ord_{F_p^×}(−2)` are NOT proved here; only the
   iterate identity `frob_iter_eq` is.
2. Anything about torsion: see `DeuringTorsion7` for the finite model at `p = 7`.
-/

namespace DeuringFrobenius

variable {K L : Type*} [Field K] [Field L]

abbrev Pt (K : Type*) := Option (K × K)

def OnCurve (P : Pt K) : Prop :=
  match P with
  | none => True
  | some (x, y) => y ^ 2 + y = x ^ 3

def third (x1 y1 lam x3 : K) : Pt K := some (x3, lam * x3 + (y1 + lam * x1) + 1)

/-- chord-tangent addition in characteristic 2 on `y^2 + y = x^3`. -/
def addG [DecidableEq K] : Pt K → Pt K → Pt K
  | none, Q => Q
  | some P, none => some P
  | some (x1, y1), some (x2, y2) =>
    if x1 = x2 then
      (if y1 + y2 = 1 then none else third x1 y1 (x1 * x1) ((x1 * x1) * (x1 * x1)))
    else
      third x1 y1 ((y1 + y2) / (x1 + x2))
        ((((y1 + y2) / (x1 + x2)) * ((y1 + y2) / (x1 + x2))) + x1 + x2)

def negG : Pt K → Pt K
  | none => none
  | some (x, y) => some (x, y + 1)

/-- the doubling-then-negation map -/
def negdbl [DecidableEq K] (P : Pt K) : Pt K := negG (addG P P)

def mapPt (φ : K →+* L) : Pt K → Pt L
  | none => none
  | some (x, y) => some (φ x, φ y)

theorem dbl_formula [DecidableEq K] [CharP K 2] {x y : K} (hc : y ^ 2 + y = x ^ 3) :
    addG (some (x, y)) (some (x, y)) = some (x ^ 4, y ^ 4 + 1) := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h1 : y + y = 0 := by linear_combination y * h2
  have hn : ¬ (y + y = 1) := by rw [h1]; exact zero_ne_one
  have e : addG (some (x, y)) (some (x, y)) = third x y (x * x) ((x * x) * (x * x)) := by
    simp [addG, hn]
  rw [e]
  simp only [third, Option.some.injEq, Prod.mk.injEq]
  constructor
  · ring
  · linear_combination (-(x ^ 3 + y ^ 2 + y + 1)) * hc + (y ^ 3 + y ^ 2 + y) * h2

theorem neg_dbl [DecidableEq K] [CharP K 2] {x y : K} (hc : y ^ 2 + y = x ^ 3) :
    negdbl (some (x, y)) = some (x ^ 4, y ^ 4) := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h3 : y ^ 4 + 1 + 1 = y ^ 4 := by linear_combination h2
  unfold negdbl
  rw [dbl_formula hc]
  simp only [negG, h3]

theorem negdbl_none [DecidableEq K] : negdbl (none : Pt K) = none := rfl

/-- Frobenius (4-power) equals `P ↦ -(2P)` on points of the curve. -/
theorem frob_eq_negdbl [DecidableEq K] [CharP K 2] (φ : K →+* K) (hφ : ∀ z, φ z = z ^ 4)
    (P : Pt K) (hP : OnCurve P) : mapPt φ P = negdbl P := by
  rcases P with _ | ⟨x, y⟩
  · rfl
  · rw [neg_dbl hP]
    simp [mapPt, hφ]

theorem onCurve_map (φ : K →+* L) {P : Pt K} (hP : OnCurve P) : OnCurve (mapPt φ P) := by
  rcases P with _ | ⟨x, y⟩
  · trivial
  · have hP' : y ^ 2 + y = x ^ 3 := hP
    have := congrArg φ hP'
    simpa [OnCurve, mapPt, map_add, map_pow] using this

theorem map_addG [DecidableEq K] [DecidableEq L] (φ : K →+* L) (P Q : Pt K) :
    addG (mapPt φ P) (mapPt φ Q) = mapPt φ (addG P Q) := by
  rcases P with _ | ⟨x1, y1⟩ <;> rcases Q with _ | ⟨x2, y2⟩ <;> try rfl
  have e1 : (φ y1 + φ y2 = 1) ↔ (y1 + y2 = 1) := by
    rw [← map_add, ← map_one φ, φ.injective.eq_iff]
  by_cases hx : x1 = x2
  · subst hx
    by_cases hy : y1 + y2 = 1
    · simp [addG, mapPt, e1, hy]
    · simp [addG, mapPt, e1, hy, third, map_add, map_mul]
  · have hx' : φ x1 ≠ φ x2 := fun h => hx (φ.injective h)
    simp [addG, mapPt, hx, hx', third, map_add, map_mul, map_div₀]

/-- iterates of the 4-power Frobenius agree with iterates of `P ↦ -(2P)` -/
theorem frob_iter_eq [DecidableEq K] [CharP K 2] (φ : K →+* K) (hφ : ∀ z, φ z = z ^ 4)
    (P : Pt K) (hP : OnCurve P) :
    ∀ k : ℕ, (mapPt φ)^[k] P = (negdbl (K := K))^[k] P := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : OnCurve ((mapPt φ)^[k] P) := by
      clear ih
      induction k with
      | zero => exact hP
      | succ j ihj =>
        rw [Function.iterate_succ_apply']
        exact onCurve_map φ ihj
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact frob_eq_negdbl φ hφ _ hk

end DeuringFrobenius

#print axioms DeuringFrobenius.dbl_formula
#print axioms DeuringFrobenius.neg_dbl
#print axioms DeuringFrobenius.frob_eq_negdbl
#print axioms DeuringFrobenius.onCurve_map
#print axioms DeuringFrobenius.map_addG
#print axioms DeuringFrobenius.frob_iter_eq
