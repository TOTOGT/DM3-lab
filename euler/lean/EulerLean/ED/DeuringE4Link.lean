import Mathlib
import DeuringAut
import DeuringTorsion3
import DeuringHecke3Arithmetic
import DeuringGeomEnd
import DeuringGeomEnd2
import DeuringGeomEnd3

/-!
# DeuringE4Link.lean   (UNTESTED when written: CI is the only compiler)

Identifies Mathlib's elliptic-curve point group `(E F4).Point` (for `E : y^2 + y = x^3`) with the explicit
nine-point model `E4` of `DeuringTorsion3`, as an additive equivalence, and shows that the geometric action of the
admissible parameters on Mathlib points corresponds to `DeuringTorsion3.actE`.  Consequently the matrices of
`aE I, aE J, aE K, aE C` on `E(F4)` in the basis `(P3, Q3)` are exactly the certified matrices
`MI, MJ, MK, MC` of `DeuringHecke3Arithmetic`.

* `Field F4`, `CharP F4 2` instances for the custom `F4` of `DeuringAut` (with `x⁻¹ = x²`).
* `ptEquiv : (E F4).Point ≃+ E4`.
* `toE4_actPt`: compatibility of the two actions; `matOf_aE_*`: generator matrices.

## NOT proved here
`E4 = E[3](F4-bar)` (cited in `DeuringTorsion3`); algebraic endomorphisms; degree; duality.
-/

open WeierstrassCurve WeierstrassCurve.Affine DeuringAut DeuringTorsion3 DeuringGeomEnd DeuringGeomEnd2
  DeuringGeomEnd3

namespace DeuringE4Link

instance instFieldF4 : Field F4 where
  __ := (inferInstance : CommRing F4)
  inv a := a * a
  mul_inv_cancel := by decide +kernel
  inv_zero := by decide +kernel
  exists_pair_ne := ⟨0, 1, by decide +kernel⟩
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

instance instCharP2F4 : CharP F4 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero (by decide +kernel) F4.two_eq_zero

theorem w_root : DeuringTorsion3.w ^ 2 + DeuringTorsion3.w + 1 = 0 := by decide +kernel

/-! ## Finite F4 facts -/

lemma ysplit : ∀ x y1 y2 : F4, y1 * y1 + y1 = x * x * x → y2 * y2 + y2 = x * x * x →
    y1 = y2 ∨ y1 = y2 + 1 := by decide +kernel

lemma chord_slope : ∀ x1 x2 y1 y2 : F4, x1 ≠ x2 →
    ((y1 + y2) * ((x1 + x2) * (x1 + x2))) * (x1 - x2) = y1 - y2 := by decide +kernel

lemma chord_x : ∀ l x1 x2 : F4, l ^ 2 - x1 - x2 = l * l + x1 + x2 := by decide +kernel

lemma chord_y : ∀ l x1 y1 x2 : F4, l * (l ^ 2 - x1 - x2 - x1) + y1 + 1
    = l * (l * l + x1 + x2) + (y1 + l * x1) + 1 := by decide +kernel

lemma dbl_x : ∀ x : F4, (x ^ 2) ^ 2 - x - x = (x * x) * (x * x) := by decide +kernel

lemma dbl_y : ∀ x y : F4, x ^ 2 * ((x ^ 2) ^ 2 - x - x - x) + y + 1
    = (x * x) * ((x * x) * (x * x)) + (y + (x * x) * x) + 1 := by decide +kernel

lemma neg_sum : ∀ y1 y2 : F4, y1 = y2 + 1 → y1 + y2 = 1 := by decide +kernel

lemma addPt_same : ∀ x y : F4, addPt (some (x, y)) (some (x, y))
    = third x y (x * x) ((x * x) * (x * x)) := by decide +kernel

lemma addPt_neg : ∀ x y1 y2 : F4, y1 = y2 + 1 → addPt (some (x, y1)) (some (x, y2)) = none := by
  decide +kernel

lemma addPt_chord : ∀ x1 y1 x2 y2 : F4, x1 ≠ x2 → addPt (some (x1, y1)) (some (x2, y2))
    = third x1 y1 ((y1 + y2) * ((x1 + x2) * (x1 + x2)))
        ((((y1 + y2) * ((x1 + x2) * (x1 + x2))) * ((y1 + y2) * ((x1 + x2) * (x1 + x2)))) + x1 + x2) := by
  decide +kernel

/-! ## The identification -/

lemma eqm {x y : F4} (h : (E F4).Nonsingular x y) : y * y + y = x * x * x := by
  have e1 := (ns_iff x y).1 h
  calc y * y + y = y ^ 2 + y := by ring
    _ = x ^ 3 := e1
    _ = x * x * x := by ring

lemma onE {x y : F4} (h : (E F4).Nonsingular x y) : onB (some (x, y)) = true := by
  simp only [onB, decide_eq_true_eq]
  exact eqm h

def toE4 : (E F4).Point → E4
  | Point.zero => ⟨none, rfl⟩
  | Point.some x y h => ⟨some (x, y), onE h⟩

lemma ns_of_onB {x y : F4} (hp : onB (some (x, y)) = true) : (E F4).Nonsingular x y := by
  rw [ns_iff]
  have h1 : y * y + y = x * x * x := by simpa [onB] using hp
  calc y ^ 2 + y = y * y + y := by ring
    _ = x * x * x := h1
    _ = x ^ 3 := by ring

def ofE4 : E4 → (E F4).Point
  | ⟨none, _⟩ => Point.zero
  | ⟨some (x, y), hp⟩ => Point.some x y (ns_of_onB hp)

theorem ofE4_toE4 (P : (E F4).Point) : ofE4 (toE4 P) = P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

theorem toE4_ofE4 (Q : E4) : toE4 (ofE4 Q) = Q := by
  rcases Q with ⟨_ | ⟨x, y⟩, hp⟩ <;> rfl

theorem toE4_add (P Q : (E F4).Point) : toE4 (P + Q) = toE4 P + toE4 Q := by
  rcases P with _ | ⟨x1, y1, h1⟩
  · show toE4 (0 + Q) = toE4 0 + toE4 Q
    rw [zero_add]
    apply Subtype.ext
    rfl
  rcases Q with _ | ⟨x2, y2, h2⟩
  · show toE4 (Point.some x1 y1 h1 + 0) = toE4 (Point.some x1 y1 h1) + toE4 0
    rw [add_zero]
    apply Subtype.ext
    rfl
  by_cases hx : x1 = x2
  · subst hx
    rcases ysplit x1 y1 y2 (eqm h1) (eqm h2) with hy | hy
    · subst hy
      obtain ⟨h3, e3⟩ := dbl h1
      rw [e3]
      apply Subtype.ext
      show some (_, _) = addPt (some (x1, y1)) (some (x1, y1))
      rw [addPt_same]
      show some _ = some _
      refine congrArg some (Prod.ext ?_ ?_)
      · exact dbl_x x1
      · exact dbl_y x1 y1
    · have e0 : Point.some x1 y1 h1 + Point.some x1 y2 h2 = 0 :=
        Point.add_of_Y_eq rfl (by rw [negY_E]; exact hy)
      rw [e0]
      apply Subtype.ext
      show none = addPt (some (x1, y1)) (some (x1, y2))
      rw [addPt_neg x1 y1 y2 hy]
  · obtain ⟨h3, e3⟩ := add_ne h1 h2 hx ((y1 + y2) * ((x1 + x2) * (x1 + x2)))
      (chord_slope x1 x2 y1 y2 hx)
    rw [e3]
    apply Subtype.ext
    show some (_, _) = addPt (some (x1, y1)) (some (x2, y2))
    rw [addPt_chord x1 y1 x2 y2 hx]
    show some _ = some _
    refine congrArg some (Prod.ext ?_ ?_)
    · exact chord_x _ x1 x2
    · exact chord_y _ x1 y1 x2

/-- `E(F4)` in Mathlib's group law is the nine-point model -/
noncomputable def ptEquiv : (E F4).Point ≃+ E4 :=
  AddEquiv.ofBijective (AddMonoidHom.mk' toE4 toE4_add)
    ⟨fun P Q h => by
        have h' : toE4 P = toE4 Q := h
        have h'' := congrArg ofE4 h'
        rwa [ofE4_toE4, ofE4_toE4] at h'',
     fun Q => ⟨ofE4 Q, toE4_ofE4 Q⟩⟩

theorem card_pt : Nat.card (E F4).Point = 9 := by
  rw [Nat.card_congr ptEquiv.toEquiv]
  rw [Nat.card_eq_fintype_card]
  exact card_E4

/-! ## Compatibility of the two actions -/

theorem toE4_actPt {u s t : F4} (h : AdmK u s t) (hA : Adm (⟨u, s, t⟩ : Par F4))
    (P : (E F4).Point) :
    toE4 (DeuringGeomEnd.actPt h P) = actE ⟨⟨u, s, t⟩, hA⟩ (toE4 P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  · rfl

lemma admC_w : Adm (⟨DeuringTorsion3.w, 0, 0⟩ : Par F4) := by decide +kernel
lemma admI_w : Adm (⟨1, 1, DeuringTorsion3.w ^ 2⟩ : Par F4) := by decide +kernel
lemma admJ_w : Adm (⟨1, DeuringTorsion3.w, DeuringTorsion3.w ^ 2⟩ : Par F4) := by decide +kernel
lemma admK_w : Adm (⟨1, DeuringTorsion3.w ^ 2, DeuringTorsion3.w ^ 2⟩ : Par F4) := by decide +kernel

open DeuringHecke3Arithmetic in
theorem el_I : (⟨⟨1, 1, DeuringTorsion3.w ^ 2⟩, admI_w⟩ : AutE) = Iel := by decide +kernel
open DeuringHecke3Arithmetic in
theorem el_J : (⟨⟨1, DeuringTorsion3.w, DeuringTorsion3.w ^ 2⟩, admJ_w⟩ : AutE) = Jel := by decide +kernel
open DeuringHecke3Arithmetic in
theorem el_K : (⟨⟨1, DeuringTorsion3.w ^ 2, DeuringTorsion3.w ^ 2⟩, admK_w⟩ : AutE) = Kel := by
  decide +kernel
open DeuringHecke3Arithmetic in
theorem el_C : (⟨⟨DeuringTorsion3.w, 0, 0⟩, admC_w⟩ : AutE) = Cel := by decide +kernel

/-- matrix of an additive endomorphism of `E(F4)` in the basis `(P3, Q3)` -/
noncomputable def matOf (f : AddMonoid.End (E F4).Point) : Mat2 :=
  ⟨(coord (toE4 (f (ofE4 P3)))).1, (coord (toE4 (f (ofE4 Q3)))).1,
   (coord (toE4 (f (ofE4 P3)))).2, (coord (toE4 (f (ofE4 Q3)))).2⟩

theorem matOf_one : matOf 1 = Mat2.I := by
  show (⟨(coord (toE4 (ofE4 P3))).1, (coord (toE4 (ofE4 Q3))).1,
         (coord (toE4 (ofE4 P3))).2, (coord (toE4 (ofE4 Q3))).2⟩ : Mat2) = Mat2.I
  rw [toE4_ofE4, toE4_ofE4]
  have h1 : coord P3 = (1, 0) := by decide +kernel
  have h2 : coord Q3 = (0, 1) := by decide +kernel
  rw [h1, h2]
  try rfl

theorem matOf_act {u s t : F4} (h : AdmK u s t) (hA : Adm (⟨u, s, t⟩ : Par F4)) :
    matOf (aE h) = mat ⟨⟨u, s, t⟩, hA⟩ := by
  show (⟨(coord (toE4 (DeuringGeomEnd.actPt h (ofE4 P3)))).1, (coord (toE4 (DeuringGeomEnd.actPt h (ofE4 Q3)))).1,
         (coord (toE4 (DeuringGeomEnd.actPt h (ofE4 P3)))).2, (coord (toE4 (DeuringGeomEnd.actPt h (ofE4 Q3)))).2⟩ : Mat2) = _
  rw [toE4_actPt h hA, toE4_actPt h hA, toE4_ofE4, toE4_ofE4]
  try rfl

open DeuringHecke3Arithmetic in
theorem matOf_aE_I : matOf (aE (admI w_root)) = MI := by
  rw [matOf_act (admI w_root) admI_w, el_I]
  try rfl

open DeuringHecke3Arithmetic in
theorem matOf_aE_J : matOf (aE (admJ w_root)) = MJ := by
  rw [matOf_act (admJ w_root) admJ_w, el_J]
  try rfl

open DeuringHecke3Arithmetic in
theorem matOf_aE_K : matOf (aE (admK w_root)) = MK := by
  rw [matOf_act (admK w_root) admK_w, el_K]
  try rfl

open DeuringHecke3Arithmetic in
theorem matOf_aE_C : matOf (aE (admC w_root)) = MC := by
  rw [matOf_act (admC w_root) admC_w, el_C]
  try rfl

end DeuringE4Link

#print axioms DeuringE4Link.instFieldF4
#print axioms DeuringE4Link.toE4_add
#print axioms DeuringE4Link.ptEquiv
#print axioms DeuringE4Link.card_pt
#print axioms DeuringE4Link.toE4_actPt
#print axioms DeuringE4Link.matOf_one
#print axioms DeuringE4Link.matOf_aE_I
#print axioms DeuringE4Link.matOf_aE_J
#print axioms DeuringE4Link.matOf_aE_K
#print axioms DeuringE4Link.matOf_aE_C
