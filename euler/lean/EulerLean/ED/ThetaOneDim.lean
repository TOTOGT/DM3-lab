import Mathlib
/-!
# ThetaOneDim.lean — Worker A, lemmas 1,3,5 in one variable.   STATUS: UNCOMPILED CANDIDATE.
Mathlib API (checked in source at the DM3-lab pin, Mathlib/NumberTheory/ModularForms/JacobiTheta/TwoVariable.lean):
  def jacobiTheta₂_term (n : ℤ) (z τ : ℂ) : ℂ := cexp (2 * π * I * n * z + π * I * n ^ 2 * τ)        (l.45)
  jacobiTheta₂ z τ := ∑' n : ℤ, jacobiTheta₂_term n z τ                                               (def, unfolded below)
  lemma summable_jacobiTheta₂_term_iff (z τ : ℂ) : Summable (jacobiTheta₂_term · z τ) ↔ 0 < im τ      (l.123)
  theorem jacobiTheta₂_functional_equation (z τ : ℂ) : jacobiTheta₂ z τ =
      1 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (-π * I * z ^ 2 / τ) * jacobiTheta₂ (z / τ) (-1 / τ)         (l.469)
Expected axioms: standard (propext, Classical.choice, Quot.sound) — not checked.
-/
open Complex Real

namespace EulerTheta

/-- shifted one-dimensional Gaussian sum  Σ_n e(τ (n+s)²). -/
noncomputable def g1 (τ : ℂ) (s : ℝ) : ℂ := ∑' n : ℤ, cexp (2 * π * I * τ * ((n : ℂ) + (s : ℂ)) ^ 2)

/-- Lemma A3: g1 is a jacobiTheta₂ value (pure exponent algebra). -/
lemma g1_eq_theta2 (τ : ℂ) (s : ℝ) :
    g1 τ s = cexp (2 * π * I * τ * (s : ℂ) ^ 2) * jacobiTheta₂ (2 * τ * s) (2 * τ) := by
  unfold g1 jacobiTheta₂
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

/-- Lemma A5 (one-dimensional Poisson / S-law with shift).  For Im τ > 0:
    Σ_n e(τ(n+s)²) = (1/(-I·2τ)^{1/2}) · Σ_m e(-m²/(4τ)) e(m s). -/
lemma g1_S (τ : ℂ) (hτ : 0 < τ.im) (s : ℝ) :
    g1 τ s = (1 / (-I * (2 * τ)) ^ (1 / 2 : ℂ)) *
      ∑' m : ℤ, cexp (-(2 * π * I) * (m : ℂ) ^ 2 / (4 * τ)) * cexp (2 * π * I * m * s) := by
  have hτ0 : τ ≠ 0 := by
    intro h; simp [h] at hτ
  rw [g1_eq_theta2, jacobiTheta₂_functional_equation]
  have h1 : cexp (2 * π * I * τ * (s : ℂ) ^ 2) * cexp (-π * I * (2 * τ * s) ^ 2 / (2 * τ)) = 1 := by
    rw [← Complex.exp_add]
    have : 2 * π * I * τ * (s : ℂ) ^ 2 + -π * I * (2 * τ * s) ^ 2 / (2 * τ) = 0 := by
      field_simp
      ring
    rw [this, Complex.exp_zero]
  have h2 : 2 * τ * (s : ℂ) / (2 * τ) = s := by field_simp
  have h3 : jacobiTheta₂ (s : ℂ) (-1 / (2 * τ)) =
      ∑' m : ℤ, cexp (-(2 * π * I) * (m : ℂ) ^ 2 / (4 * τ)) * cexp (2 * π * I * m * s) := by
    unfold jacobiTheta₂
    refine tsum_congr fun m => ?_
    rw [jacobiTheta₂_term, ← Complex.exp_add]
    congr 1
    field_simp
    ring
  rw [h2, h3]
  calc cexp (2 * π * I * τ * (s : ℂ) ^ 2) *
        (1 / (-I * (2 * τ)) ^ (1 / 2 : ℂ) * cexp (-π * I * (2 * τ * s) ^ 2 / (2 * τ)) *
          ∑' m : ℤ, cexp (-(2 * π * I) * (m : ℂ) ^ 2 / (4 * τ)) * cexp (2 * π * I * m * s))
      = (1 / (-I * (2 * τ)) ^ (1 / 2 : ℂ)) *
          (cexp (2 * π * I * τ * (s : ℂ) ^ 2) * cexp (-π * I * (2 * τ * s) ^ 2 / (2 * τ))) *
          ∑' m : ℤ, cexp (-(2 * π * I) * (m : ℂ) ^ 2 / (4 * τ)) * cexp (2 * π * I * m * s) := by ring
    _ = _ := by rw [h1, mul_one]

/- T-law note: g1 (τ+1) s depends on e(s²) only for half-integral s etc.; the general T-law is
   handled coset-wise in ThetaFour.lean (needs q(x) mod ℤ, not this lemma). -/

/-- Summability of the shifted Gaussian (Lemma A1) from Mathlib's theta summability. -/
lemma g1_summable (τ : ℂ) (hτ : 0 < τ.im) (s : ℝ) :
    Summable (fun n : ℤ => cexp (2 * π * I * τ * ((n : ℂ) + (s : ℂ)) ^ 2)) := by
  have h := (summable_jacobiTheta₂_term_iff (2 * τ * s) (2 * τ)).2 (by simpa using hτ)
  have h' := h.mul_left (cexp (2 * π * I * τ * (s : ℂ) ^ 2))
  refine h'.congr fun n => ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring
-- Uncertain: `simpa using hτ` for `0 < (2 * τ).im` (may need `Complex.mul_im`, `norm_num`);
-- `Summable.congr` argument order (h.congr : (∀ b, f b = g b) → Summable g) — check.

end EulerTheta
