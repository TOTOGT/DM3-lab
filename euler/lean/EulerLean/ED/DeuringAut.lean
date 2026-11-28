import Mathlib

/-!
# DeuringAut.lean   (UNTESTED: not compiled anywhere; CI is the only compiler)

Stage 1 of the Deuring construction: the automorphisms of the supersingular curve
`E : y^2 + y = x^3` fixing the point at infinity, in characteristic 2, with parameters in F4 = F2[w]/(w^2+w+1).
Finite algebra only.  This file does NOT construct the endomorphism ring, any torsion group E[p], the
Hurwitz-order isomorphism, the vertex identification `Yp ≃ Vx`, or anything about Frobenius, purity or `RPEigen`.

## Transformations (Silverman, Appendix A; dossier 011)
`act u s t (x, y) = (u^2 x + s^2, u^3 y + u^2 s x + t)`  with  `u^3 = 1`, `r = s^2`, `s = r^2`, `t^2 + t = r^3`.
Over F4 the admissible `(u, s, t)` number 3 * 4 * 2 = 24 (here `s^4 = s` holds for all of F4, and
`t^2 + t = s^6` has two roots in F4 for every `s`).

## Proved here (if CI is green)
* `aut_preserves` : for ANY commutative ring `R` with `2 = 0`, the formulas map solutions of `y^2 + y = x^3`
  to solutions (a polynomial identity, not a check on finitely many points).
* `act_comp` : generic composition law, `act p ∘ act q = act (comp p q)` when `u^3 = 1` and `2 = 0`, with
  `comp (u1,s1,t1) (u2,s2,t2) = (u1 u2, u1 s2 + s1, t1 + t2 + u1^2 s1 s2^2)`.
* `F4` with an explicit `CommRing` instance (all axioms by `decide`).
* `card_adm : 24` admissible parameter triples over F4.
* `AutE` : the admissible triples with `comp` form a `Group` (explicit inverse); `AutE` has 24 elements.
* `act_faithful_F4` : two admissible triples that act identically on all points `(x, y)` of `E` over F4
  are equal.  (Checked by computation: 24 distinct permutations of the 8 affine points of `E(F4)`.)

## NOT proved here (do not cite this file as establishing any of these)
1. That these maps extend to automorphisms of the projective curve (the formulas are affine; the point at
   infinity is fixed by definition of the group `Aut(E, O)`).  No projective closure is built.
2. That this is the FULL automorphism group of `E` over the algebraic closure: only the count of
   F4-parameters is proved; completeness of the list (Silverman A.1) is cited, not formalized.
3. The isomorphism `AutE ≃* (Hurwitz unit group)`.  Orders of elements were checked by computation
   (1, 2, 3 x 8, 4 x 6, 6 x 8, nonabelian); an explicit homomorphism is future work (Stage 1, item 5).
4. Stages 2-5 of the dossier: endomorphism ring, `E[p]`, level-structure quotient, Hecke compatibility.

## Mathlib names NOT checked (no toolchain)
`deriving Fintype` for a structure, `CommRing` field names (`neg_add_cancel`), `nsmulRec`/`zsmulRec`,
`decide +kernel` on `∀` over `Fintype`s, `Subtype.fintype`, `Group` field names (`inv_mul_cancel`).
-/

namespace DeuringAut

/-! ## Generic algebra over any commutative ring of characteristic 2 -/

/-- The transformation `(x, y) ↦ (u² x + s², u³ y + u² s x + t)`. -/
def act {R : Type*} [CommRing R] (u s t x y : R) : R × R :=
  (u ^ 2 * x + s ^ 2, u ^ 3 * y + u ^ 2 * s * x + t)

/-- The transformation maps points of `y² + y = x³` to points of the same curve (polynomial identity;
needs `2 = 0`, `u³ = 1`, `r = s²`, `s = r²`, `t² + t = r³`). -/
theorem aut_preserves {R : Type*} [CommRing R] (h2 : (2 : R) = 0) {u r s t x y : R}
    (hu : u ^ 3 = 1) (hr : r = s ^ 2) (hs : s = r ^ 2) (ht : t ^ 2 + t = r ^ 3)
    (hc : y ^ 2 + y = x ^ 3) :
    (u ^ 3 * y + u ^ 2 * s * x + t) ^ 2 + (u ^ 3 * y + u ^ 2 * s * x + t) = (u ^ 2 * x + r) ^ 3 := by
  linear_combination
    ((u ^ 3 + 1) * (y ^ 2 - x ^ 3) + y + u * s ^ 2 * x ^ 2 - 3 * u * r * x ^ 2) * hu
      + (-(u * x ^ 2)) * hr + (u ^ 2 * x) * hs + ht + hc
      + (u ^ 5 * s * x * y + u ^ 3 * y * t + u ^ 2 * s * x * t - u ^ 2 * r ^ 2 * x - r * u * x ^ 2) * h2

/-- Parameters `(u, s, t)`; the value `r = s²` is determined. -/
structure Par (K : Type*) where
  u : K
  s : K
  t : K
  deriving DecidableEq

/-- The composition law on parameters. -/
def comp {K : Type*} [CommRing K] (p q : Par K) : Par K :=
  ⟨p.u * q.u, p.u * q.s + p.s, p.t + q.t + p.u ^ 2 * p.s * q.s ^ 2⟩

/-- `act p ∘ act q = act (comp p q)` for `u₁³ = 1` in characteristic 2. -/
theorem act_comp {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (p q : Par R) (hp : p.u ^ 3 = 1)
    (x y : R) :
    (act p.u p.s p.t (act q.u q.s q.t x y).1 (act q.u q.s q.t x y).2)
      = act (comp p q).u (comp p q).s (comp p q).t x y := by
  unfold act comp
  refine Prod.ext ?_ ?_
  · dsimp only
    linear_combination (-(p.u * p.s * q.s)) * h2
  · dsimp only
    linear_combination q.t * hp

/-! ## F4 = F2[w] / (w² + w + 1) -/

/-- The element `a + b w`. -/
@[ext] structure F4 where
  a : ZMod 2
  b : ZMod 2
  deriving DecidableEq, Fintype

namespace F4

instance : Zero F4 := ⟨⟨0, 0⟩⟩
instance : One F4 := ⟨⟨1, 0⟩⟩
instance : Add F4 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg F4 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
/-- `(a + b w)(c + d w) = (ac + bd) + (ad + bc + bd) w`, using `w² = w + 1`. -/
instance : Mul F4 := ⟨fun x y => ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩

instance : CommRing F4 where
  add := (· + ·)
  mul := (· * ·)
  zero := 0
  one := 1
  neg := Neg.neg
  add_assoc := by decide +kernel
  zero_add := by decide +kernel
  add_zero := by decide +kernel
  add_comm := by decide +kernel
  neg_add_cancel := by decide +kernel
  left_distrib := by decide +kernel
  right_distrib := by decide +kernel
  zero_mul := by decide +kernel
  mul_zero := by decide +kernel
  mul_assoc := by decide +kernel
  one_mul := by decide +kernel
  mul_one := by decide +kernel
  mul_comm := by decide +kernel
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem two_eq_zero : (2 : F4) = 0 := by decide +kernel

end F4

/-! ## The 24 admissible parameters over F4 -/

/-- Admissible: `u³ = 1` and `t² + t = s⁶` (equivalently `t² + t = r³` with `r = s²`; `s = r²` is automatic
in F4 because `s⁴ = s`). -/
def Adm (p : Par F4) : Prop :=
  p.u * p.u * p.u = 1 ∧ p.t * p.t + p.t = (p.s * p.s * p.s) * (p.s * p.s * p.s)

instance (p : Par F4) : Decidable (Adm p) := by unfold Adm; infer_instance

instance : Fintype (Par F4) :=
  Fintype.ofEquiv (F4 × F4 × F4)
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2⟩
      invFun := fun p => (p.u, p.s, p.t)
      left_inv := fun x => rfl
      right_inv := fun p => rfl }

theorem card_adm : (Finset.univ.filter (fun p : Par F4 => Adm p)).card = 24 := by decide +kernel

/-! ## The group -/

/-- The admissible parameters. -/
def AutE : Type := {p : Par F4 // Adm p}

instance : DecidableEq AutE := inferInstanceAs (DecidableEq {p : Par F4 // Adm p})
instance : Fintype AutE := inferInstanceAs (Fintype {p : Par F4 // Adm p})

theorem card_AutE : Fintype.card AutE = 24 := by
  show Fintype.card {p : Par F4 // Adm p} = 24
  rw [Fintype.card_subtype]
  exact card_adm

/-- identity parameters -/
def e : Par F4 := ⟨1, 0, 0⟩

/-- inverse: `u⁻¹ = u²`, `s' = u² s`, `t' = t + s³` (all `u³ = 1`, characteristic 2). -/
def inv' (p : Par F4) : Par F4 := ⟨p.u * p.u, p.u * p.u * p.s, p.t + p.s * p.s * p.s⟩

theorem adm_e : Adm e := by decide +kernel
theorem adm_comp : ∀ p q : Par F4, Adm p → Adm q → Adm (comp p q) := by decide +kernel
theorem adm_inv : ∀ p : Par F4, Adm p → Adm (inv' p) := by decide +kernel

instance : Mul AutE := ⟨fun p q => ⟨comp p.1 q.1, adm_comp _ _ p.2 q.2⟩⟩
instance : One AutE := ⟨⟨e, adm_e⟩⟩
instance : Inv AutE := ⟨fun p => ⟨inv' p.1, adm_inv _ p.2⟩⟩

theorem AutE.mul_assoc' : ∀ a b c : AutE, a * b * c = a * (b * c) := by decide +kernel
theorem AutE.one_mul' : ∀ a : AutE, 1 * a = a := by decide +kernel
theorem AutE.mul_one' : ∀ a : AutE, a * 1 = a := by decide +kernel
theorem AutE.inv_mul' : ∀ a : AutE, a⁻¹ * a = 1 := by decide +kernel

/-- the 24 parameter triples form a group under composition -/
instance : Group AutE where
  mul_assoc := AutE.mul_assoc'
  one_mul := AutE.one_mul'
  mul_one := AutE.mul_one'
  inv_mul_cancel := AutE.inv_mul'

/-- the group is not commutative -/
theorem AutE.not_comm : ∃ a b : AutE, a * b ≠ b * a := by decide +kernel

/-- elements of order dividing 2: only the identity and one more (a unique involution, as in `SL₂(F₃)`) -/
theorem AutE.card_sq_eq_one :
    (Finset.univ.filter (fun a : AutE => a * a = 1)).card = 2 := by decide +kernel

/-! ## Faithfulness on the F4-points of E -/

/-- the action of a parameter triple on a pair of F4 coordinates -/
def actF4 (p : Par F4) (x y : F4) : F4 × F4 := act p.u p.s p.t x y

/-- two admissible parameter triples acting identically on all F4-points of the curve are equal -/
theorem act_faithful_F4 :
    ∀ p q : AutE, (∀ x y : F4, y * y + y = x * x * x → actF4 p.1 x y = actF4 q.1 x y) → p = q := by
  decide +kernel

/-- the action maps F4-points of the curve to F4-points of the curve (finite check) -/
theorem actF4_mem :
    ∀ p : AutE, ∀ x y : F4, y * y + y = x * x * x →
      (actF4 p.1 x y).2 * (actF4 p.1 x y).2 + (actF4 p.1 x y).2
        = (actF4 p.1 x y).1 * (actF4 p.1 x y).1 * (actF4 p.1 x y).1 := by
  decide +kernel

end DeuringAut

#print axioms DeuringAut.aut_preserves
#print axioms DeuringAut.act_comp
#print axioms DeuringAut.F4.two_eq_zero
#print axioms DeuringAut.card_adm
#print axioms DeuringAut.card_AutE
#print axioms DeuringAut.adm_comp
#print axioms DeuringAut.adm_inv
#print axioms DeuringAut.AutE.not_comm
#print axioms DeuringAut.AutE.card_sq_eq_one
#print axioms DeuringAut.act_faithful_F4
#print axioms DeuringAut.actF4_mem
