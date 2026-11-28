import Mathlib
import DeuringAut

/-!
# DeuringProj.lean   (UNTESTED when written: CI is the only compiler)

Projective extension of the 24 automorphisms of `E : y^2 + y = x^3` over F4.

For a parameter triple `(u, s, t)` (with `r = s^2`) the matrix acts on column vectors `(X, Y, Z)` by
`M_g = [[u^2, 0, r], [u^2 s, 1, t], [0, 0, 1]]`.

## Proved here (if CI is green)
* `proj_preserves` (any comm. ring with `2 = 0`): if `u^3 = 1`, `r = s^2`, `s^4 = s`, `t^2 + t = s^6` then
  the homogeneous cubic `F = Y^2 Z + Y Z^2 - X^3` satisfies `F (M v) = F v` as a POLYNOMIAL identity in `X, Y, Z`.
  This is homogeneous polynomial preservation (the cubic form is literally invariant, not just up to scalar).
* `proj_fixes_O`: `M (0,1,0) = (0,1,0)`, so the point `O = [0:1:0]` is fixed.
* `det_M : det M_g = u^2` (a unit when `u^3 = 1`), so `M_g` is invertible and defines a projective automorphism.
* `projMat_comp`: `M_{comp p q} = M_p * M_q` for admissible triples over any comm. ring with `2 = 0`.
* `pact_comp`: the linear action is compatible with composition: `pact (comp p q) = pact p ∘ pact q`.
* `proj_affine`: on `Z = 1` it agrees with `DeuringAut.act` (using `u^3 = 1`).
* Over F4: for all 24 elements of `AutE`, `proj_preserves_F4` (F invariant for all `(X,Y,Z)` over F4) and
  `projMat_params_inj` (the matrices determine the element).

## Distinction (stated, not blurred)
Invariance of the homogeneous polynomial `F` under an invertible linear map gives an automorphism of the
projective plane cubic curve `F = 0` as a morphism, over any field containing the entries.  What is NOT built:
smoothness of the curve, the group law, that these are ALL automorphisms of `E` fixing `O`, or anything about
`End(E)`.
-/

open DeuringAut

namespace DeuringProj

/-- The cubic form `Y^2 Z + Y Z^2 - X^3`. -/
def Fc {R : Type*} [CommRing R] (X Y Z : R) : R := Y ^ 2 * Z + Y * Z ^ 2 - X ^ 3

/-- The action of `M_g` on `(X, Y, Z)`. -/
def pact {R : Type*} [CommRing R] (u s t X Y Z : R) : R × R × R :=
  (u ^ 2 * X + s ^ 2 * Z, u ^ 2 * s * X + Y + t * Z, Z)

theorem proj_preserves {R : Type*} [CommRing R] (h2 : (2 : R) = 0) {u r s t : R}
    (hu : u ^ 3 = 1) (hr : r = s ^ 2) (hs4 : s ^ 4 = s) (ht : t ^ 2 + t = s ^ 6) (X Y Z : R) :
    Fc (u ^ 2 * X + r * Z) (u ^ 2 * s * X + Y + t * Z) Z = Fc X Y Z := by
  unfold Fc
  linear_combination
    (-X ^ 3 * u ^ 3 - X ^ 3 - 3 * X ^ 2 * Z * r * u + X ^ 2 * Z * s ^ 2 * u) * hu
    + (-3 * X ^ 2 * Z * u - 3 * X * Z ^ 2 * r * u ^ 2 - 3 * X * Z ^ 2 * s ^ 2 * u ^ 2
        - Z ^ 3 * r ^ 2 - Z ^ 3 * r * s ^ 2 - Z ^ 3 * s ^ 4) * hr
    + (-3 * X * Z ^ 2 * u ^ 2) * hs4
    + Z ^ 3 * ht
    + (-X ^ 2 * Z * s ^ 2 * u + X * Y * Z * s * u ^ 2 + X * Z ^ 2 * s * t * u ^ 2
        - X * Z ^ 2 * s * u ^ 2 + Y * Z ^ 2 * t) * h2

/-- Same statement with `r = s^2` substituted. -/
theorem proj_preserves_sq {R : Type*} [CommRing R] (h2 : (2 : R) = 0) {u s t : R}
    (hu : u ^ 3 = 1) (hs4 : s ^ 4 = s) (ht : t ^ 2 + t = s ^ 6) (X Y Z : R) :
    Fc (u ^ 2 * X + s ^ 2 * Z) (u ^ 2 * s * X + Y + t * Z) Z = Fc X Y Z :=
  proj_preserves h2 hu rfl hs4 ht X Y Z

/-- `O = [0:1:0]` is fixed. -/
theorem proj_fixes_O {R : Type*} [CommRing R] (u s t : R) :
    pact u s t 0 1 0 = (0, 1, 0) := by
  simp [pact]

/-- The matrix `M_g`. -/
def projMat {R : Type*} [CommRing R] (p : Par R) : Matrix (Fin 3) (Fin 3) R :=
  !![p.u ^ 2, 0, p.s ^ 2; p.u ^ 2 * p.s, 1, p.t; 0, 0, 1]

theorem det_M {R : Type*} [CommRing R] (p : Par R) : (projMat p).det = p.u ^ 2 := by
  simp [projMat, Matrix.det_fin_three]

theorem projMat_isUnit {R : Type*} [CommRing R] (p : Par R) (hu : p.u ^ 3 = 1) :
    IsUnit (projMat p).det := by
  rw [det_M]
  have h : p.u ^ 2 * p.u = 1 := by rw [← pow_succ]; exact hu
  exact ⟨⟨p.u ^ 2, p.u, h, by rw [mul_comm]; exact h⟩, rfl⟩

/-- Composition: `M_{comp p q} = M_p * M_q` (char 2, `u_p^3 = 1`). -/
theorem projMat_comp {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (p q : Par R) (hp : p.u ^ 3 = 1) :
    projMat (comp p q) = projMat p * projMat q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projMat, comp, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first
      | ring1
      | linear_combination (p.u * q.s * p.s) * h2
      | linear_combination (q.u ^ 2 * q.s) * hp
      | linear_combination (p.u * q.s * p.s) * h2 + (q.u ^ 2 * q.s) * hp

/-- Action-level composition law (robust form of the same statement). -/
theorem pact_comp {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (p q : Par R) (hp : p.u ^ 3 = 1)
    (X Y Z : R) :
    pact (comp p q).u (comp p q).s (comp p q).t X Y Z =
      pact p.u p.s p.t (pact q.u q.s q.t X Y Z).1 (pact q.u q.s q.t X Y Z).2.1
        (pact q.u q.s q.t X Y Z).2.2 := by
  simp only [pact, comp, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (p.u * q.s * p.s * Z) * h2
  · linear_combination (q.u ^ 2 * q.s * X) * hp
  · trivial

/-- Agreement with the affine action on `Z = 1`. -/
theorem proj_affine {R : Type*} [CommRing R] (u s t x y : R) (hu : u ^ 3 = 1) :
    pact u s t x y 1 = ((act u s t x y).1, (act u s t x y).2, 1) := by
  simp only [pact, act, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · ring
  · linear_combination (-y) * hu
  · trivial

/-! ## Over F4, for all 24 elements -/

theorem adm_facts : ∀ p : AutE,
    p.1.u ^ 3 = 1 ∧ p.1.s ^ 4 = p.1.s ∧ p.1.t ^ 2 + p.1.t = p.1.s ^ 6 := by decide +kernel

theorem proj_preserves_F4 (p : AutE) (X Y Z : F4) :
    Fc (p.1.u ^ 2 * X + p.1.s ^ 2 * Z) (p.1.u ^ 2 * p.1.s * X + Y + p.1.t * Z) Z = Fc X Y Z := by
  obtain ⟨h1, h2, h3⟩ := adm_facts p
  exact proj_preserves_sq F4.two_eq_zero h1 h2 h3 X Y Z

theorem projMat_params_inj : ∀ a b : AutE,
    a.1.u ^ 2 = b.1.u ^ 2 → a.1.s ^ 2 = b.1.s ^ 2 → a.1.t = b.1.t → a = b := by decide +kernel

end DeuringProj

#print axioms DeuringProj.proj_preserves
#print axioms DeuringProj.proj_preserves_sq
#print axioms DeuringProj.proj_fixes_O
#print axioms DeuringProj.det_M
#print axioms DeuringProj.projMat_isUnit
#print axioms DeuringProj.projMat_comp
#print axioms DeuringProj.pact_comp
#print axioms DeuringProj.proj_affine
#print axioms DeuringProj.adm_facts
#print axioms DeuringProj.proj_preserves_F4
#print axioms DeuringProj.projMat_params_inj
