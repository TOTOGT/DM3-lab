import Mathlib
import DeuringAut
import DeuringGeomEnd
import DeuringGeomEnd2
import DeuringGeomEnd3

/-!
# DeuringHurwitzAction.lean   (UNTESTED when written: CI is the only compiler)

The integral Hurwitz order `O_H = Z{1, i, j, c}`, `c = (-1-i-j-k)/2`, acts on the point group of
`y^2 + y = x^3` through a unital ring homomorphism into `AddMonoid.End (E K).Point`,
for every characteristic-2 field `K` containing a root `ω` of `ω^2 + ω + 1`.

* Part A (abstract): a ring `R` with elements `I J C K` satisfying the relations proved in `DeuringGeomEnd2` /
  `DeuringGeomEnd3`, and `f + f = 0 → f = 0`, receives a ring homomorphism from `Hur`.  No division by two is
  performed in `R`; the 2-torsion-freeness is used only to PROVE the products `I C`, `J C`, `C C`.
* Part B (Hurwitz order): `Hur : Subring (Quaternion ℚ)` with carrier all `a + b i + d j + e c`, `a b d e ∈ Z`.
* Part C: instance for `AddMonoid.End (E K).Point`.

## NOT proved here
Faithfulness (a finite group cannot carry an injective action of the infinite order), that `AddMonoid.End` equals
the algebraic endomorphism ring, degree, duality, any geometric Hecke statement.
-/

open WeierstrassCurve WeierstrassCurve.Affine DeuringAut DeuringGeomEnd DeuringGeomEnd2 DeuringGeomEnd3

namespace DeuringHurwitzAction

/-! ## Part A: abstract relations -/

structure HRel {R : Type*} [Ring R] (I J C K : R) : Prop where
  hII : I * I = -1
  hJJ : J * J = -1
  hKK : K * K = -1
  hIJ : I * J = K
  hJK : J * K = I
  hKI : K * I = J
  hJI : J * I = -K
  hKJ : K * J = -I
  hIK : I * K = -J
  hCI : C * I = J * C
  hCJ : C * J = K * C
  hCK : C * K = I * C
  hS : C + C + 1 + I + J + K = 0
  h2 : ∀ f : R, f + f = 0 → f = 0

section
variable {R : Type*} [Ring R] {I J C K : R}

theorem HRel.cancel2 (h : HRel I J C K) {f g : R} (hfg : f + f = g + g) : f = g := by
  have h1 : (f - g) + (f - g) = 0 := by
    calc (f - g) + (f - g) = (f + f) - (g + g) := by abel
      _ = 0 := by rw [hfg]; abel
  exact sub_eq_zero.mp (h.h2 _ h1)

theorem HRel.K_eq (h : HRel I J C K) : K = -(C + C + 1 + I + J) :=
  eq_neg_of_add_eq_zero_right h.hS

theorem HRel.C2 (h : HRel I J C K) : C + C = -(1 + I + J + K) := by
  apply eq_neg_of_add_eq_zero_left
  calc (C + C) + (1 + I + J + K) = C + C + 1 + I + J + K := by abel
    _ = 0 := h.hS

theorem HRel.IJ' (h : HRel I J C K) : I * J = -(C + C + 1 + I + J) := by
  rw [h.hIJ]; exact h.K_eq

theorem HRel.JI' (h : HRel I J C K) : J * I = C + C + 1 + I + J := by
  rw [h.hJI, h.K_eq, neg_neg]

theorem HRel.IC (h : HRel I J C K) : I * C = 1 + J + C := by
  apply h.cancel2
  have e : I * C + I * C = I * (C + C) := by rw [mul_add]
  rw [e, h.C2]
  have e2 : I * (-(1 + I + J + K)) = -(I + I * I + I * J + I * K) := by noncomm_ring
  rw [e2, h.hII, h.hIJ, h.hIK, h.K_eq]
  abel

theorem HRel.JC (h : HRel I J C K) : J * C = -I - J - C := by
  apply h.cancel2
  have e : J * C + J * C = J * (C + C) := by rw [mul_add]
  rw [e, h.C2]
  have e2 : J * (-(1 + I + J + K)) = -(J + J * I + J * J + J * K) := by noncomm_ring
  rw [e2, h.hJI, h.hJJ, h.hJK, h.K_eq]
  abel

theorem HRel.S_sq (h : HRel I J C K) :
    (I + J + K) * (I + J + K) = -(1 + 1 + 1) := by
  have e : (I + J + K) * (I + J + K) =
      I * I + I * J + I * K + J * I + J * J + J * K + K * I + K * J + K * K := by noncomm_ring
  rw [e, h.hII, h.hIJ, h.hIK, h.hJI, h.hJJ, h.hJK, h.hKI, h.hKJ, h.hKK]
  abel

theorem HRel.CC (h : HRel I J C K) : C * C = -1 - C := by
  have hs : I + J + K = -(1 + C + C) := by
    apply eq_neg_of_add_eq_zero_left
    calc (I + J + K) + (1 + C + C) = C + C + 1 + I + J + K := by abel
      _ = 0 := h.hS
  have h1 : (1 + C + C) * (1 + C + C) = -(1 + 1 + 1) := by
    have e : (1 + C + C) * (1 + C + C) = (I + J + K) * (I + J + K) := by
      rw [hs]; noncomm_ring
    rw [e]; exact h.S_sq
  have h4 : (C * C + C + 1) + (C * C + C + 1) + ((C * C + C + 1) + (C * C + C + 1)) = 0 := by
    have e : (1 + C + C) * (1 + C + C) = 1 + C + C + C + C + (C * C + C * C + C * C + C * C) := by
      noncomm_ring
    rw [e] at h1
    calc (C * C + C + 1) + (C * C + C + 1) + ((C * C + C + 1) + (C * C + C + 1))
        = (1 + C + C + C + C + (C * C + C * C + C * C + C * C)) + (1 + 1 + 1) := by abel
      _ = 0 := by rw [h1]; abel
  have hu2 : (C * C + C + 1) + (C * C + C + 1) = 0 := h.h2 _ h4
  have hu : C * C + C + 1 = 0 := h.h2 _ hu2
  calc C * C = (C * C + C + 1) - (C + 1) := by abel
    _ = 0 - (C + 1) := by rw [hu]
    _ = -1 - C := by abel

theorem HRel.CI' (h : HRel I J C K) : C * I = -I - J - C := by rw [h.hCI]; exact h.JC

theorem HRel.CJ' (h : HRel I J C K) : C * J = 1 + I + C := by
  rw [h.hCJ, h.K_eq]
  have e : (-(C + C + 1 + I + J)) * C = -(C * C + C * C + C + I * C + J * C) := by noncomm_ring
  rw [e, h.CC, h.IC, h.JC]
  abel

/-- the element `a + b I + d J + e C` -/
def ev (I J C : R) (a b d e : ℤ) : R := a • (1 : R) + b • I + d • J + e • C

theorem HRel.ev_mul (h : HRel I J C K) (a b d e a' b' d' e' : ℤ) :
    ev I J C a b d e * ev I J C a' b' d' e' =
      ev I J C (a*a' - b*b' - b*d' + b*e' + b'*d - d*d' + d'*e - e*e')
        (a*b' + a'*b - b*d' + b'*d - b'*e - d*e' + d'*e)
        (a*d' + a'*d - b*d' + b*e' + b'*d - b'*e - d*e')
        (a*e' + a'*e - 2*b*d' + b*e' + 2*b'*d - b'*e - d*e' + d'*e - e*e') := by
  have hII := h.hII
  have hIJ := h.IJ'
  have hIC := h.IC
  have hJI := h.JI'
  have hJJ := h.hJJ
  have hJC := h.JC
  have hCI := h.CI'
  have hCJ := h.CJ'
  have hCC := h.CC
  unfold ev
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    hII, hIJ, hIC, hJI, hJJ, hJC, hCI, hCJ, hCC]
  module

end

/-! ## Part B: the Hurwitz order -/

section Hurwitz
open Quaternion

/-- `a + b i + d j + e c` with `c = (-1-i-j-k)/2` -/
def comb (a b d e : ℤ) : Quaternion ℚ :=
  ⟨(a : ℚ) - (e : ℚ) / 2, (b : ℚ) - (e : ℚ) / 2, (d : ℚ) - (e : ℚ) / 2, -((e : ℚ) / 2)⟩

theorem comb_mul (a b d e a' b' d' e' : ℤ) :
    comb a b d e * comb a' b' d' e' =
      comb (a*a' - b*b' - b*d' + b*e' + b'*d - d*d' + d'*e - e*e')
        (a*b' + a'*b - b*d' + b'*d - b'*e - d*e' + d'*e)
        (a*d' + a'*d - b*d' + b*e' + b'*d - b'*e - d*e')
        (a*e' + a'*e - 2*b*d' + b*e' + 2*b'*d - b'*e - d*e' + d'*e - e*e') := by
  ext <;> simp [comb] <;> push_cast <;> ring

theorem comb_add (a b d e a' b' d' e' : ℤ) :
    comb a b d e + comb a' b' d' e' = comb (a + a') (b + b') (d + d') (e + e') := by
  ext <;> simp [comb] <;> push_cast <;> ring

theorem comb_neg (a b d e : ℤ) : -comb a b d e = comb (-a) (-b) (-d) (-e) := by
  ext <;> simp [comb] <;> push_cast <;> ring

theorem comb_one : (1 : Quaternion ℚ) = comb 1 0 0 0 := by
  ext <;> simp [comb]

theorem comb_zero : (0 : Quaternion ℚ) = comb 0 0 0 0 := by
  ext <;> simp [comb]

/-- the Hurwitz order, as the subring of `ℍ[ℚ]` with integral basis `{1, i, j, c}` -/
def Hur : Subring (Quaternion ℚ) where
  carrier := {q | ∃ a b d e : ℤ, q = comb a b d e}
  mul_mem' := by
    rintro _ _ ⟨a, b, d, e, rfl⟩ ⟨a', b', d', e', rfl⟩
    exact ⟨_, _, _, _, comb_mul _ _ _ _ _ _ _ _⟩
  one_mem' := ⟨1, 0, 0, 0, comb_one⟩
  add_mem' := by
    rintro _ _ ⟨a, b, d, e, rfl⟩ ⟨a', b', d', e', rfl⟩
    exact ⟨_, _, _, _, comb_add _ _ _ _ _ _ _ _⟩
  zero_mem' := ⟨0, 0, 0, 0, comb_zero⟩
  neg_mem' := by
    rintro _ ⟨a, b, d, e, rfl⟩
    exact ⟨_, _, _, _, comb_neg _ _ _ _⟩

variable {R : Type*} [Ring R] (I J C : R)

/-- coordinate extraction, junk off `Hur` -/
def phi0 (q : Quaternion ℚ) : R :=
  (q.re - q.imK).num • (1 : R) + (q.imI - q.imK).num • I + (q.imJ - q.imK).num • J
    + (-2 * q.imK).num • C

theorem num_cast (n : ℤ) : ((n : ℚ)).num = n := by
  first | exact Rat.num_intCast n | simp

theorem phi0_comb (a b d e : ℤ) : phi0 I J C (comb a b d e) = ev I J C a b d e := by
  have h1 : (comb a b d e).re - (comb a b d e).imK = (a : ℚ) := by
    show ((a : ℚ) - (e : ℚ) / 2) - (-((e : ℚ) / 2)) = (a : ℚ)
    ring
  have h2 : (comb a b d e).imI - (comb a b d e).imK = (b : ℚ) := by
    show ((b : ℚ) - (e : ℚ) / 2) - (-((e : ℚ) / 2)) = (b : ℚ)
    ring
  have h3 : (comb a b d e).imJ - (comb a b d e).imK = (d : ℚ) := by
    show ((d : ℚ) - (e : ℚ) / 2) - (-((e : ℚ) / 2)) = (d : ℚ)
    ring
  have h4 : -2 * (comb a b d e).imK = (e : ℚ) := by
    show (-2 : ℚ) * (-((e : ℚ) / 2)) = (e : ℚ)
    ring
  unfold phi0 ev
  rw [h1, h2, h3, h4, num_cast, num_cast, num_cast, num_cast]

variable {K : R}

/-- THE ring homomorphism `O_H → R` -/
def hurHom (h : HRel I J C K) : Hur →+* R where
  toFun x := phi0 I J C x.1
  map_one' := by
    show phi0 I J C (1 : Quaternion ℚ) = 1
    rw [comb_one, phi0_comb]
    simp [ev]
  map_zero' := by
    show phi0 I J C (0 : Quaternion ℚ) = 0
    rw [comb_zero, phi0_comb]
    simp [ev]
  map_mul' := by
    intro x y
    obtain ⟨a, b, d, e, hx⟩ : ∃ a b d e : ℤ, x.1 = comb a b d e := x.2
    obtain ⟨a', b', d', e', hy⟩ : ∃ a b d e : ℤ, y.1 = comb a b d e := y.2
    show phi0 I J C (x.1 * y.1) = phi0 I J C x.1 * phi0 I J C y.1
    rw [hx, hy, comb_mul, phi0_comb, phi0_comb, phi0_comb]
    exact (h.ev_mul a b d e a' b' d' e').symm
  map_add' := by
    intro x y
    obtain ⟨a, b, d, e, hx⟩ : ∃ a b d e : ℤ, x.1 = comb a b d e := x.2
    obtain ⟨a', b', d', e', hy⟩ : ∃ a b d e : ℤ, y.1 = comb a b d e := y.2
    show phi0 I J C (x.1 + y.1) = phi0 I J C x.1 + phi0 I J C y.1
    rw [hx, hy, comb_add, phi0_comb, phi0_comb, phi0_comb]
    unfold ev
    module

/-- on the integral basis -/
theorem hurHom_comb (h : HRel I J C K) (a b d e : ℤ) (q : Hur) (hq : q.1 = comb a b d e) :
    hurHom I J C h q = a • (1 : R) + b • I + d • J + e • C := by
  show phi0 I J C q.1 = _
  rw [hq, phi0_comb]
  try rfl

end Hurwitz

/-! ## Part C: the point group -/

section Curve
variable {K : Type*} [Field K] [DecidableEq K] [CharP K 2] {ω : K}

theorem pt_two (Q : (E K).Point) (hQ : Q + Q = 0) : Q = 0 := by
  rcases Q with _ | ⟨x, y, h⟩
  · rfl
  · exfalso
    rw [Point.add_self_of_Y_ne (ne_negY x y)] at hQ
    have hQ' : (Point.some _ _ _ : (E K).Point) = Point.zero := hQ
    cases hQ'

theorem end_two (f : AddMonoid.End (E K).Point) (hf : f + f = 0) : f = 0 := by
  refine AddMonoidHom.ext fun P => ?_
  have h1 : f P + f P = 0 := by
    have := DFunLike.congr_fun hf P
    first | exact this | simpa using this
  first | exact pt_two _ h1 | exact (pt_two _ h1 : f P = 0)

/-- the five relations of `DeuringGeomEnd2` / `DeuringGeomEnd3` packaged -/
theorem hrel (hω : ω ^ 2 + ω + 1 = 0) :
    HRel (aE (admI hω)) (aE (admJ hω)) (aE (admC hω)) (aE (admK hω)) where
  hII := relII hω
  hJJ := relJJ hω
  hKK := relKK hω
  hIJ := relIJ hω
  hJK := relJK hω
  hKI := relKI hω
  hJI := relJI hω
  hKJ := relKJ hω
  hIK := relIK hω
  hCI := relCI hω
  hCJ := relCJ hω
  hCK := relCK hω
  hS := relCS hω
  h2 := fun f hf => end_two f hf

/-- THE integral Hurwitz ring action on the point group -/
def hurAct (hω : ω ^ 2 + ω + 1 = 0) : Hur →+* AddMonoid.End (E K).Point :=
  hurHom (aE (admI hω)) (aE (admJ hω)) (aE (admC hω)) (hrel hω)

end Curve

end DeuringHurwitzAction

#print axioms DeuringHurwitzAction.HRel.CC
#print axioms DeuringHurwitzAction.HRel.ev_mul
#print axioms DeuringHurwitzAction.comb_mul
#print axioms DeuringHurwitzAction.hurHom
#print axioms DeuringHurwitzAction.hrel
#print axioms DeuringHurwitzAction.hurAct
