import Mathlib
import EulerP2K
import HurwitzL6b
open Section71d EulerP2 Complex Real Matrix MatrixGroups

noncomputable section

namespace L7
open EulerP2G

section inv
variable (P : ℕ) [NeZero P]

theorem Psi_delta0 (X V : A P) :
    Psi P (delta0 P) (X, V) = (P : ℂ)⁻¹ * (if X = 0 then 1 else 0) := by
  simp only [Psi, delta0, Prod.mk_eq_zero]
  congr 1
  by_cases hX : X = 0
  · simp only [hX, true_and, if_true]
    rw [Finset.sum_eq_single (0 : A P)]
    · simp
    · intro z _ hz; simp [hz]
    · simp
  · simp [hX]

/-- the linear equivalence of `A P` given by an invertible matrix -/
def mvEquiv (g : Matrix (Fin 2) (Fin 2) (ZMod P)) (hg : IsUnit g.det) : A P ≃ A P where
  toFun := g.mulVec
  invFun := g⁻¹.mulVec
  left_inv v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hg, Matrix.one_mulVec]
  right_inv v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hg, Matrix.one_mulVec]

theorem mulVec_eq_zero_iff (g : Matrix (Fin 2) (Fin 2) (ZMod P)) (hg : IsUnit g.det) (y : A P) :
    g.mulVec y = 0 ↔ y = 0 := by
  constructor
  · intro h
    have := congrArg g⁻¹.mulVec h
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hg, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  · intro h; rw [h, Matrix.mulVec_zero]

theorem rhoP_delta0_apply (γ : Matrix (Fin 2) (Fin 2) ℤ) (x w : A P) :
    rhoP P γ (delta0 P) (x, w) =
      (P : ℂ)⁻¹ * ∑ v : A P, e P (-(v ⬝ᵥ w)) *
        ((P : ℂ)⁻¹ * (if (γ 0 0 • x + γ 1 0 • v : A P) = 0 then 1 else 0)) := by
  simp only [rhoP, Phi, pullM, Function.comp, act, Matrix.transpose_apply, Psi_delta0]

theorem rhoP_delta0_inv (γ : Matrix (Fin 2) (Fin 2) ℤ) (p : ℕ)
    (g h : Matrix (Fin 2) (Fin 2) (ZMod P)) (hg : IsUnit g.det)
    (hgh : ∀ y : A P, (p : ZMod P) • (gᵀ.mulVec (h.mulVec y)) = (p : ZMod P) • y)
    (x w0 : A P) :
    rhoP P γ (delta0 P) (g.mulVec x, h.mulVec ((p : ZMod P) • w0)) =
      rhoP P γ (delta0 P) (x, (p : ZMod P) • w0) := by
  rw [rhoP_delta0_apply, rhoP_delta0_apply]
  congr 1
  rw [← Equiv.sum_comp (mvEquiv P g hg)]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  have hph : (mvEquiv P g hg v) ⬝ᵥ h.mulVec ((p : ZMod P) • w0) = v ⬝ᵥ ((p : ZMod P) • w0) := by
    show g.mulVec v ⬝ᵥ _ = _
    have h1 : g.mulVec v ⬝ᵥ h.mulVec ((p : ZMod P) • w0) =
        v ⬝ᵥ (gᵀ.mulVec (h.mulVec ((p : ZMod P) • w0))) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    rw [h1, Matrix.mulVec_smul, Matrix.mulVec_smul, hgh]
  have hcond : ((γ 0 0 • g.mulVec x + γ 1 0 • (mvEquiv P g hg v) : A P) = 0) ↔
      ((γ 0 0 • x + γ 1 0 • v : A P) = 0) := by
    have : (γ 0 0 • g.mulVec x + γ 1 0 • (mvEquiv P g hg v) : A P) =
        g.mulVec (γ 0 0 • x + γ 1 0 • v) := by
      show _ = _
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; rfl
    rw [this, mulVec_eq_zero_iff P g hg]
  rw [hph]
  simp only [hcond]

end inv

section lift
variable (P : ℕ) [NeZero P] (p : ℕ) [Fact p.Prime] (hP : P = p ^ 2)
include hP

theorem pp_zero : (p : ZMod P) * (p : ZMod P) = 0 := by
  have : (p : ZMod P) * (p : ZMod P) = ((P : ℕ) : ZMod P) := by rw [hP]; push_cast; ring
  rw [this]; exact ZMod.natCast_self P

theorem jp_mul_val (a b : ZMod p) :
    EulerP2K.jp P p (a * b) = (ZMod.cast a : ZMod P) * EulerP2K.jp P p b := by
  have h := EulerP2K.jp_mul_int P p hP ((a.val : ℕ) : ℤ) b
  push_cast at h
  rw [ZMod.natCast_zmod_val] at h
  rw [← h]
  simp [ZMod.natCast_val]

/-- integer-lift of a matrix mod p to a matrix mod P -/
def gl (A : Matrix (Fin 2) (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod P) :=
  A.map (fun a => (ZMod.cast a : ZMod P))

/-- the adjugate-transpose companion -/
def hl (A : Matrix (Fin 2) (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod P) :=
  !![gl P p A 1 1, - gl P p A 1 0; - gl P p A 0 1, gl P p A 0 0]

theorem iota_mul (A M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    EulerP2K.iota P p (A * M) =
      ((gl P p A).mulVec (EulerP2K.iota P p M).1, (hl P p A).mulVec (EulerP2K.iota P p M).2) := by
  simp only [EulerP2K.iota, Prod.mk.injEq]
  constructor <;> ext i <;> fin_cases i <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, EulerP2K.jp_add P p hP, jp_mul_val P p hP, gl, hl,
      Matrix.mulVec, dotProduct, Matrix.vecHead, Matrix.vecTail] <;> ring

theorem exists_mul_of_cast_zero (z : ZMod P) (hz : ZMod.castHom (by rw [hP]; exact dvd_pow_self p two_ne_zero) (ZMod p) z = 0) :
    ∃ t : ZMod P, z = (p : ZMod P) * t := by
  have h1 : (z.val : ZMod p) = 0 := by
    have := hz
    rw [← ZMod.natCast_zmod_val z] at this
    simpa using this
  obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h1
  refine ⟨(m : ZMod P), ?_⟩
  rw [← ZMod.natCast_zmod_val z, hm]; push_cast; ring

theorem det_gl (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (hA : A.det = 1) :
    ∃ t : ZMod P, (gl P p A).det = 1 + (p : ZMod P) * t := by
  have hcast : ZMod.castHom (by rw [hP]; exact dvd_pow_self p two_ne_zero) (ZMod p) ((gl P p A).det - 1) = 0 := by
    rw [map_sub, map_one]
    have : ZMod.castHom (by rw [hP]; exact dvd_pow_self p two_ne_zero) (ZMod p) (gl P p A).det = A.det := by
      rw [Matrix.det_fin_two, Matrix.det_fin_two]
      have hc : ∀ a : ZMod p, ZMod.castHom (by rw [hP]; exact dvd_pow_self p two_ne_zero) (ZMod p)
          (ZMod.cast a : ZMod P) = a := fun a => by
        have h1 : (ZMod.cast a : ZMod P) = ((a.val : ℕ) : ZMod P) := (ZMod.natCast_val a).symm
        rw [h1, map_natCast, ZMod.natCast_zmod_val]
      simp only [gl, Matrix.map_apply, map_sub, map_mul, hc]
    rw [this, hA, sub_self]
  obtain ⟨t, ht⟩ := exists_mul_of_cast_zero P p hP _ hcast
  exact ⟨t, by linear_combination ht⟩

theorem isUnit_det_gl (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (hA : A.det = 1) :
    IsUnit (gl P p A).det := by
  obtain ⟨t, ht⟩ := det_gl P p hP A hA
  rw [ht]
  refine IsUnit.of_mul_eq_one (1 - (p : ZMod P) * t) ?_
  have := pp_zero P p hP
  linear_combination (-(t * t)) * this

theorem hgh_gl (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (hA : A.det = 1) (y : EulerP2G.A P) :
    (p : ZMod P) • ((gl P p A)ᵀ.mulVec ((hl P p A).mulVec y)) = (p : ZMod P) • y := by
  obtain ⟨t, ht⟩ := det_gl P p hP A hA
  have hdet : (gl P p A)ᵀ.mulVec ((hl P p A).mulVec y) = (gl P p A).det • y := by
    ext i; fin_cases i <;>
      simp [hl, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
  rw [hdet, ht, smul_smul]
  have := pp_zero P p hP
  ext i
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination (t * y i) * this

end lift
end L7
end
