import Mathlib
import HurwitzVecS2
import HurwitzT
open Complex Real EulerTheta

noncomputable section

/-- **Vector T-law**: `Θ_d(τ+1) = e(q(d)) Θ_d(τ)`, with `q(m) = |m|²/(4p²)` on the representative. -/
theorem vecT {p : ℕ} (hp : p ≠ 0) (τ : ℂ) (d : Qd p) :
    Thv p (τ + 1) d = cexp (2 * π * I * ((qm p (secq p d).1 : ℚ) : ℂ)) * Thv p τ d := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have hc : (fun i => (((secq p d).1 i : ℤ) : ℝ) / (2 * (p : ℝ))) ∈ dualB (Lset (p : ℝ)) := by
    rw [dual_Lset hp']
    exact ⟨(secq p d).1, (secq p d).2, fun i => rfl⟩
  unfold Thv thetaR
  rw [thetaL_T p hp' τ _ hc]
  congr 2
  unfold qm
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  push_cast
  simp only [Finset.sum_div, div_pow]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

#print axioms vecT
