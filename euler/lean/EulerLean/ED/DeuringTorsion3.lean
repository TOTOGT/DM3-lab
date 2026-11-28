import Mathlib
import DeuringAut

/-!
# DeuringTorsion3.lean   (UNTESTED when written: CI is the only compiler)

Geometric TEST CASE at the prime `p = 3` for `E : y^2 + y = x^3` over `F4`.
NOTE: `p = 3` is OUTSIDE the admissible range `p > 3` of `RPEigen`; the first admissible prime is `p = 7`
and is not treated here.

## What is proved (if CI is green)
* `E4` = the `F4`-rational points of `E` (with `O` = `none`), carrying the explicit Weierstrass chord-tangent
  law specialised to this curve (char 2, `a1 = a2 = 0`, `a3 = 1`).  `card_E4 : 9`.
* `tangent_poly` (any comm. ring with `2 = 0`) and `tangent_h3` (over `F4`): the tangent line at an affine
  point `(a, b)` of slope `a^2` meets the curve in `h^3 = 0`, because `a^4 = a` in `F4`.
* `E4` is an abelian group (assoc/comm/neg by exhaustive kernel check on the 9 points), `three_P`: `3P = O`
  for every rational point, `Q3 ∉ <P3>`, and `phi3 : (Z/3)^2 → E4`, `phi3 (a,b) = a P3 + b Q3`, is an additive
  bijection (`phi3_add`, `phi3_inj`, `phi3_surj`).
* The 24 `DeuringAut` parameter triples act on `E4` by group automorphisms (`actE_add`, `actE_comp`); in the
  basis `(P3, Q3)` they give matrices `mat p` with `det = 1` (`mat_det`), multiplicative (`mat_mul`), injective
  (`mat_inj`), onto `{A | det A = 1}` (`mat_surj`), and this set has exactly 24 elements (`card_SL2F3`);
  the elements acting as `±I` number 2 (`card_scalar`).

## NOT proved here (do not cite this file as establishing any of these)
1. That the chord-tangent formulas define a group law on the projective curve (Silverman III.2.3) is CITED:
   here associativity etc. is verified only on the nine rational points by computation.
2. That `E4` equals the full geometric `E[3](F4-bar)`: this uses `#E[3] = 9` in characteristic 2 (separability
   of `[3]`), which is cited, not formalized.  The Lean content is `E(F4) ≅ (Z/3)^2`.
3. The Weil pairing: `det = 1` of the matrices is CONSISTENT WITH the pairing being preserved but does not
   construct it.  No `PairingV` is built; `WeilPairingAlg`/`WeilBridge` hypotheses (2) Deuring identification
   `Y_p ≃ Vx` and (3) pairing + intertwining are untouched.  Only the finite level-structure datum `phi_3`
   at ONE curve and `p = 3` is exhibited; `p = 3` is not in the range of `RPEigen`.
4. The identification `AutE / {±1} ≅ A_4` with the projective Hurwitz units (only the orders 24, 2, 12=24/2
   are available here), endomorphism ring, Frobenius, Eichler–Shimura, purity.
-/

open DeuringAut

namespace DeuringTorsion3

/-! ## The curve over F4 and its group law -/

/-- points: `none` is `O`, `some (x, y)` an affine pair. -/
abbrev Pt := Option (F4 × F4)

/-- membership in `E`, as a `Bool` -/
def onB : Pt → Bool
  | none => true
  | some (x, y) => decide (y * y + y = x * x * x)

/-- negation: `-(x, y) = (x, y + 1)` -/
def negPt : Pt → Pt
  | none => none
  | some (x, y) => some (x, y + 1)

/-- `lam` is the slope, and the third point is `(x3, lam x3 + (y1 + lam x1) + 1)` -/
def third (x1 y1 lam x3 : F4) : Pt := some (x3, lam * x3 + (y1 + lam * x1) + 1)

/-- chord-tangent addition for `y^2 + y = x^3` in characteristic 2.
Tangent: slope `x1^2`, `x3 = lam^2`.  Chord: slope `(y1+y2)(x1+x2)^2` (`d^{-1} = d^2` for `d ≠ 0` in F4). -/
def addPt : Pt → Pt → Pt
  | none, Q => Q
  | some P, none => some P
  | some (x1, y1), some (x2, y2) =>
    if x1 = x2 then
      (if y1 + y2 = 1 then none
       else third x1 y1 (x1 * x1) ((x1 * x1) * (x1 * x1)))
    else
      third x1 y1 ((y1 + y2) * ((x1 + x2) * (x1 + x2)))
        ((((y1 + y2) * ((x1 + x2) * (x1 + x2))) * ((y1 + y2) * ((x1 + x2) * (x1 + x2)))) + x1 + x2)

theorem addPt_closed : ∀ P Q : Pt, onB P = true → onB Q = true → onB (addPt P Q) = true := by
  decide +kernel

theorem negPt_closed : ∀ P : Pt, onB P = true → onB (negPt P) = true := by decide +kernel

/-- the rational points -/
def E4 : Type := {P : Pt // onB P = true}

instance : DecidableEq E4 := inferInstanceAs (DecidableEq {P : Pt // onB P = true})
instance : Fintype E4 := inferInstanceAs (Fintype {P : Pt // onB P = true})

theorem card_points : (Finset.univ.filter (fun P : Pt => onB P = true)).card = 9 := by decide +kernel

theorem card_E4 : Fintype.card E4 = 9 := by
  show Fintype.card {P : Pt // onB P = true} = 9
  rw [Fintype.card_subtype]
  exact card_points

instance : Add E4 := ⟨fun P Q => ⟨addPt P.1 Q.1, addPt_closed _ _ P.2 Q.2⟩⟩
instance : Zero E4 := ⟨⟨none, rfl⟩⟩
instance : Neg E4 := ⟨fun P => ⟨negPt P.1, negPt_closed _ P.2⟩⟩

theorem E4.add_assoc' : ∀ a b c : E4, a + b + c = a + (b + c) := by decide +kernel
theorem E4.zero_add' : ∀ a : E4, 0 + a = a := by decide +kernel
theorem E4.add_zero' : ∀ a : E4, a + 0 = a := by decide +kernel
theorem E4.add_comm' : ∀ a b : E4, a + b = b + a := by decide +kernel
theorem E4.neg_add' : ∀ a : E4, -a + a = 0 := by decide +kernel

instance : AddCommGroup E4 where
  add := (· + ·)
  add_assoc := E4.add_assoc'
  zero := 0
  zero_add := E4.zero_add'
  add_zero := E4.add_zero'
  nsmul := nsmulRec
  neg := Neg.neg
  zsmul := zsmulRec
  neg_add_cancel := E4.neg_add'
  add_comm := E4.add_comm'

/-! ## Tangent calculation: every rational point is a flex -/

/-- the tangent line `y = b + a^2 (x - a)`, at `x = a + h`, meets `y^2 + y = x^3` in
`(a^4 + a) h^2 + h^3` (generic polynomial identity, `2 = 0`). -/
theorem tangent_poly {R : Type*} [CommRing R] (h2 : (2 : R) = 0) {a b : R} (hc : b ^ 2 + b = a ^ 3)
    (h : R) :
    (b + a ^ 2 * h) ^ 2 + (b + a ^ 2 * h) - (a + h) ^ 3 = (a ^ 4 + a) * h ^ 2 + h ^ 3 := by
  linear_combination hc + (a ^ 2 * b * h - a ^ 2 * h - 2 * a * h ^ 2 - h ^ 3) * h2

/-- over `F4`, `a^4 = a`, so the intersection polynomial is `h^3` -/
theorem tangent_h3 : ∀ a b : F4, b * b + b = a * a * a → ∀ h : F4,
    (b + a * a * h) * (b + a * a * h) + (b + a * a * h) + (a + h) * (a + h) * (a + h) = h * h * h := by
  decide +kernel

/-- every rational point has order dividing 3 (by the explicit law; the flex computation above is the
geometric reason, but this theorem is proved by exhaustive check of `addPt`). -/
theorem three_P : ∀ P : E4, P + P + P = 0 := by decide +kernel

/-! ## The level structure `phi_3` -/

def w : F4 := ⟨0, 1⟩

/-- `P = (0, 0)` -/
def P3 : E4 := ⟨some (0, 0), by decide +kernel⟩
/-- `Q = (1, w)` -/
def Q3 : E4 := ⟨some (1, w), by decide +kernel⟩

theorem P3_ne_zero : P3 ≠ 0 := by decide +kernel
theorem Q3_indep : Q3 ≠ 0 ∧ Q3 ≠ P3 ∧ Q3 ≠ P3 + P3 := by decide +kernel

/-- `phi_3 (a, b) = a P + b Q` -/
def phi3 (v : ZMod 3 × ZMod 3) : E4 := v.1.val • P3 + v.2.val • Q3

theorem phi3_add : ∀ v u : ZMod 3 × ZMod 3, phi3 (v + u) = phi3 v + phi3 u := by decide +kernel
theorem phi3_inj : Function.Injective phi3 := by decide +kernel
theorem phi3_surj : Function.Surjective phi3 := by decide +kernel

/-- as an additive isomorphism -/
noncomputable def phi3Equiv : (ZMod 3 × ZMod 3) ≃+ E4 :=
  AddEquiv.ofBijective (AddMonoidHom.mk' phi3 phi3_add) ⟨phi3_inj, phi3_surj⟩

/-! ## The 24 automorphisms act on `E[3]` -/

def actPt (p : Par F4) : Pt → Pt
  | none => none
  | some (x, y) => some (act p.u p.s p.t x y)

theorem actPt_closed : ∀ p : AutE, ∀ P : Pt, onB P = true → onB (actPt p.1 P) = true := by
  decide +kernel

def actE (p : AutE) (P : E4) : E4 := ⟨actPt p.1 P.1, actPt_closed p P.1 P.2⟩

theorem actE_add : ∀ (p : AutE) (P Q : E4), actE p (P + Q) = actE p P + actE p Q := by
  decide +kernel

theorem actE_comp : ∀ (p q : AutE) (P : E4), actE (p * q) P = actE p (actE q P) := by
  decide +kernel

theorem actE_one : ∀ P : E4, actE 1 P = P := by decide +kernel

/-! ## Matrices over `F3` -/

structure Mat2 where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  d : ZMod 3
  deriving DecidableEq, Fintype

def Mat2.mul (A B : Mat2) : Mat2 :=
  ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d, A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d⟩

def Mat2.det (A : Mat2) : ZMod 3 := A.a * A.d - A.b * A.c

def Mat2.act (A : Mat2) (v : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 :=
  (A.a * v.1 + A.b * v.2, A.c * v.1 + A.d * v.2)

def Mat2.I : Mat2 := ⟨1, 0, 0, 1⟩

def vecs : List (ZMod 3 × ZMod 3) :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]

/-- coordinates of a point in the basis `(P3, Q3)` (explicit search) -/
def coord (P : E4) : ZMod 3 × ZMod 3 := (vecs.find? (fun v => decide (phi3 v = P))).getD (0, 0)

theorem coord_phi3 : ∀ v : ZMod 3 × ZMod 3, coord (phi3 v) = v := by decide +kernel
theorem phi3_coord : ∀ P : E4, phi3 (coord P) = P := by decide +kernel

/-- the matrix of `p` in the basis `(P3, Q3)`; columns are the coordinates of the images -/
def mat (p : AutE) : Mat2 :=
  ⟨(coord (actE p P3)).1, (coord (actE p Q3)).1, (coord (actE p P3)).2, (coord (actE p Q3)).2⟩

theorem mat_act : ∀ (p : AutE) (v : ZMod 3 × ZMod 3), actE p (phi3 v) = phi3 ((mat p).act v) := by
  decide +kernel

theorem mat_det : ∀ p : AutE, (mat p).det = 1 := by decide +kernel
theorem mat_one : mat 1 = Mat2.I := by decide +kernel
theorem mat_mul : ∀ p q : AutE, mat (p * q) = (mat p).mul (mat q) := by decide +kernel
theorem mat_inj : ∀ p q : AutE, mat p = mat q → p = q := by decide +kernel
theorem mat_surj : ∀ A : Mat2, A.det = 1 → ∃ p : AutE, mat p = A := by decide +kernel

theorem card_SL2F3 : (Finset.univ.filter (fun A : Mat2 => A.det = 1)).card = 24 := by decide +kernel

theorem card_scalar :
    (Finset.univ.filter (fun p : AutE => mat p = Mat2.I ∨ mat p = ⟨2, 0, 0, 2⟩)).card = 2 := by
  decide +kernel

end DeuringTorsion3

#print axioms DeuringTorsion3.addPt_closed
#print axioms DeuringTorsion3.card_points
#print axioms DeuringTorsion3.card_E4
#print axioms DeuringTorsion3.tangent_poly
#print axioms DeuringTorsion3.tangent_h3
#print axioms DeuringTorsion3.three_P
#print axioms DeuringTorsion3.P3_ne_zero
#print axioms DeuringTorsion3.Q3_indep
#print axioms DeuringTorsion3.phi3_add
#print axioms DeuringTorsion3.phi3_inj
#print axioms DeuringTorsion3.phi3_surj
#print axioms DeuringTorsion3.phi3Equiv
#print axioms DeuringTorsion3.actE_add
#print axioms DeuringTorsion3.actE_comp
#print axioms DeuringTorsion3.mat_act
#print axioms DeuringTorsion3.mat_det
#print axioms DeuringTorsion3.mat_mul
#print axioms DeuringTorsion3.mat_inj
#print axioms DeuringTorsion3.mat_surj
#print axioms DeuringTorsion3.card_SL2F3
#print axioms DeuringTorsion3.card_scalar
