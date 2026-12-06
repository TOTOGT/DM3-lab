import Mathlib
import HurwitzSplit
import HurwitzTheta
open Complex Real EulerTheta

noncomputable section

/-- Theta of the scaled lattice `L = p·O`, shifted by `c`: ∑_{x ∈ O} e(τ |p x + c|²). -/
def thetaL (p : ℝ) (τ : ℂ) (c : Fin 4 → ℝ) : ℂ :=
  ∑' x : hurSet, cexp (2 * π * I * τ * ∑ i, (((p * x.1 i + c i : ℝ)) : ℂ) ^ 2)

lemma thetaL_eq_thetaO {p : ℝ} (hp : p ≠ 0) (τ : ℂ) (c : Fin 4 → ℝ) :
    thetaL p τ c = thetaO ((p : ℂ) ^ 2 * τ) (fun i => c i / p) := by
  unfold thetaL thetaO
  refine tsum_congr fun x => ?_
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  have hs : ∑ i, (((p * x.1 i + c i : ℝ)) : ℂ) ^ 2 =
      (p : ℂ) ^ 2 * ∑ i, (((x.1 i : ℝ) : ℂ) + ((c i / p : ℝ) : ℂ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    field_simp
  rw [hs]
  congr 1
  ring

/-- **Scaled-lattice S-law**: for `p > 0`, `Im τ > 0`,
`Θ_{pO,c}(-1/τ) = -(τ²/(2p⁴)) ∑_{m ∈ ℤ⁴, ∑mᵢ even} e(τ|m|²/(4p²) + (m·c)/p)`. -/
theorem thetaL_S {p : ℝ} (hp : 0 < p) {τ : ℂ} (hτ : 0 < τ.im) (c : Fin 4 → ℝ) :
    thetaL p (-1 / τ) c = -(τ ^ 2 / (2 * (p : ℂ) ^ 4)) *
      ∑' m : Fin 4 → ℤ, if Even (∑ i, m i) then
        cexp (2 * π * I * (τ * (∑ i, ((m i : ℤ) : ℂ) ^ 2) / (4 * (p : ℂ) ^ 2) +
          (∑ i, ((m i : ℤ) : ℂ) * (c i : ℂ)) / (p : ℂ)))
      else 0 := by
  have hp0 : p ≠ 0 := hp.ne'
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  have hτ1 : 0 < (τ / (p : ℂ) ^ 2).im := by
    have : (τ / (p : ℂ) ^ 2).im = τ.im / p ^ 2 := by
      rw [show ((p : ℂ) ^ 2) = ((p ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_im]
    rw [this]; positivity
  rw [thetaL_eq_thetaO hp0]
  have h1 : (p : ℂ) ^ 2 * (-1 / τ) = -1 / (τ / (p : ℂ) ^ 2) := by field_simp
  rw [h1, thetaO_S hτ1]
  have h2 : -((τ / (p : ℂ) ^ 2) ^ 2 / 2) = -(τ ^ 2 / (2 * (p : ℂ) ^ 4)) := by field_simp
  rw [h2]
  congr 1
  refine tsum_congr fun m => ?_
  split_ifs with h
  · congr 2
    push_cast
    simp only [← mul_div_assoc, ← Finset.sum_div]
    field_simp
  · rfl
#print axioms thetaL_eq_thetaO
#print axioms thetaL_S
