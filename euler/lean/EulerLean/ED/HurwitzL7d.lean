import Mathlib
import EulerP2K
import HurwitzL7c
open Section71d SectionA4o SectionA4e SectionA4l SectionA4m2 EDd8 Complex Real Matrix

noncomputable section

namespace L7
open EulerP2G

section d
open Classical
variable (P : ℕ) [NeZero P] (p : ℕ) [Fact p.Prime] (hP : P = p ^ 2)
  (h2p : (2 : ZMod p) ≠ 0) (xsp ysp : ZMod p) (hxyp : xsp ^ 2 + ysp ^ 2 = -1)

/-- first coordinate of `ρ_tot(γ) (e₀ ⊗ δ₀)` -/
theorem rhoTot_F0_zero (γ : SL2Z) :
    (rhoTot P γ (F0 P)) 0 = (rho2 (red2 γ) 0 0) • rhoP P γ.1 (delta0 P) := by
  simp only [rhoTot, tens, mact, pw, F0, rhoPL_apply, map_smul]
  rw [Finset.sum_eq_single (0 : D2)]
  · simp [e0]
  · intro d _ hd; simp [e0, hd]
  · simp

include hP in
/-- left-multiplication invariance of the coefficient function `M ↦ (ρ(γ)δ₀)(ι M)` under `det = 1` -/
theorem Phi_left_inv (γ : Matrix (Fin 2) (Fin 2) ℤ) (A M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hA : A.det = 1) :
    rhoP P γ (delta0 P) (EulerP2K.iota P p (A * M)) = rhoP P γ (delta0 P) (EulerP2K.iota P p M) := by
  obtain ⟨x0, y0, hxy⟩ := EulerP2K.iota_pmult P p M
  rw [iota_mul P p hP]
  rw [hxy]
  exact rhoP_delta0_inv P γ p _ _ (isUnit_det_gl P p hP A hA) (hgh_gl P p hP A hA) _ _

include hP in
/-- **L7c (finite cusp cancellation)**: for `f ⟂ oneY, chiE`, `λ_{f,h}(ρ_tot(γ)(e₀⊗δ₀)) = 0`
for every `γ ∈ SL₂(ℤ)` (no cusp classification; via left-`SL₂(F_p)` invariance + EDd9). -/
theorem lam_rhoTot_F0 (f : EY p h2p xsp ysp hxyp) (h : SectionA2.PGL2 p)
    (h1 : inner ℂ (oneY p h2p xsp ysp hxyp) f = 0)
    (h2 : inner ℂ (chiE p h2p xsp ysp hxyp) f = 0) (γ : SL2Z) :
    EulerP2K.lam P p h2p xsp ysp hxyp f.ofLp h (rhoTot P γ (F0 P)) = 0 := by
  unfold EulerP2K.lam
  simp only [rhoTot_F0_zero, Pi.smul_apply, smul_eq_mul]
  rw [show (∑ M : Matrix (Fin 2) (Fin 2) (ZMod p),
      EDd8.Wt p h2p xsp ysp hxyp f.ofLp h M * (rho2 (red2 γ) 0 0 * rhoP P γ.1 (delta0 P) (EulerP2K.iota P p M))) =
      rho2 (red2 γ) 0 0 * ∑ M : Matrix (Fin 2) (Fin 2) (ZMod p),
      EDd8.Wt p h2p xsp ysp hxyp f.ofLp h M * rhoP P γ.1 (delta0 P) (EulerP2K.iota P p M) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun M _ => by ring)]
  suffices hs : ∑ M : Matrix (Fin 2) (Fin 2) (ZMod p),
      EDd8.Wt p h2p xsp ysp hxyp f.ofLp h M * rhoP P γ.1 (delta0 P) (EulerP2K.iota P p M) = 0 by
    rw [hs, mul_zero]
  set Phi' : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ :=
    fun M => rhoP P γ.1 (delta0 P) (EulerP2K.iota P p M) with hPhi'
  let ψ : ZMod p → ℂ := fun d => Phi' !![1, 0; 0, d]
  have key : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod p),
      EDd8.Wt p h2p xsp ysp hxyp f.ofLp h M * Phi' M =
        EDd8.Wt p h2p xsp ysp hxyp f.ofLp h M * ψ M.det := by
    intro M
    by_cases hM : IsUnit M
    · congr 1
      have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hM
      have hd0 : M.det ≠ 0 := hdet.ne_zero
      have hD : (!![1, 0; 0, M.det] : Matrix (Fin 2) (Fin 2) (ZMod p)).det = M.det := by
        simp [Matrix.det_fin_two_of]
      have hU0 : IsUnit (!![1, 0; 0, M.det] : Matrix (Fin 2) (Fin 2) (ZMod p)) :=
        (Matrix.isUnit_iff_isUnit_det _).2 (by rw [hD]; exact hdet)
      obtain ⟨A, hA1, hA2⟩ := EDd9.det_fibre_transitive p hU0.unit hM.unit (by
        simp only [IsUnit.unit_spec]; rw [hD])
      have hAM : (A : Matrix (Fin 2) (Fin 2) (ZMod p)) * !![1, 0; 0, M.det] = M := by
        have := congrArg (fun u : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ => (u : Matrix (Fin 2) (Fin 2) (ZMod p))) hA2
        simpa using this
      have := Phi_left_inv P p hP γ.1 (A : Matrix (Fin 2) (Fin 2) (ZMod p)) !![1, 0; 0, M.det] hA1
      rw [hAM] at this
      exact this
    · have : EDd8.Wt p h2p xsp ysp hxyp f.ofLp h M = 0 := by unfold EDd8.Wt; rw [dif_neg hM]
      rw [this, zero_mul, zero_mul]
  simp only [← hPhi']
  rw [Finset.sum_congr rfl (fun M _ => key M)]
  exact EDd9.cancellation p h2p xsp ysp hxyp f h h1 h2 ψ

end d
end L7
end
