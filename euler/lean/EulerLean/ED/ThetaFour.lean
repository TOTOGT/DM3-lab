import ThetaOneDim
/-!
# ThetaFour.lean — Worker A, lemmas 3–9 for the Hurwitz lattice.   STATUS: see ci receipts.
`sorry` below marks UNPROVED OBLIGATIONS (each listed in the report's dependency graph), not results.
Strategy fixed by the v3 derivation: no general multidimensional Poisson summation; use four copies of the
one-dimensional identity on ℤ⁴-cosets and the index-2 decomposition O = ℤ⁴ ∪ (ℤ⁴ + w).
-/
open Complex Real

namespace EulerTheta

/-- four-fold Gaussian sum over ℤ⁴ written as a nested product sum (avoids `Fin 4 → ℤ` tsum). -/
noncomputable def g4 (τ : ℂ) (s : Fin 4 → ℝ) : ℂ := g1 τ (s 0) * g1 τ (s 1) * g1 τ (s 2) * g1 τ (s 3)

/-- A3/A5 (four-fold): the S-identity. ((-2Iτ)^{-1/2})^4 = (-2Iτ)^{-2}.  PROVED from `g1_S` modulo the
    power identity below. -/
lemma g4_S (τ : ℂ) (hτ : 0 < τ.im) (s : Fin 4 → ℝ) :
    g4 τ s = ((-I * (2 * τ)) ^ 2)⁻¹ *
      ((∑' m : ℤ, cexp (-(2 * π * I) * (m : ℂ) ^ 2 / (4 * τ)) * cexp (2 * π * I * m * s 0)) *
       (∑' m : ℤ, cexp (-(2 * π * I) * (m : ℂ) ^ 2 / (4 * τ)) * cexp (2 * π * I * m * s 1)) *
       (∑' m : ℤ, cexp (-(2 * π * I) * (m : ℂ) ^ 2 / (4 * τ)) * cexp (2 * π * I * m * s 2)) *
       (∑' m : ℤ, cexp (-(2 * π * I) * (m : ℂ) ^ 2 / (4 * τ)) * cexp (2 * π * I * m * s 3))) := by
  unfold g4
  rw [g1_S τ hτ (s 0), g1_S τ hτ (s 1), g1_S τ hτ (s 2), g1_S τ hτ (s 3)]
  have hτ0 : τ ≠ 0 := by
    intro h; simp [h] at hτ
  have hx : (-I * (2 * τ)) ≠ 0 := by
    simp [hτ0]
  -- principal square root squares back: a * a = x (cpow_add needs x ≠ 0)
  have hsq : (-I * (2 * τ)) ^ (1 / 2 : ℂ) * (-I * (2 * τ)) ^ (1 / 2 : ℂ) = -I * (2 * τ) := by
    rw [← Complex.cpow_add _ _ hx]; norm_num
  have h4 : ((-I * (2 * τ)) ^ (1 / 2 : ℂ)) ^ 4 = (-I * (2 * τ)) ^ 2 := by
    calc ((-I * (2 * τ)) ^ (1 / 2 : ℂ)) ^ 4
        = ((-I * (2 * τ)) ^ (1 / 2 : ℂ) * (-I * (2 * τ)) ^ (1 / 2 : ℂ)) ^ 2 := by ring
      _ = (-I * (2 * τ)) ^ 2 := by rw [hsq]
  have hpow : ((1 : ℂ) / (-I * (2 * τ)) ^ (1 / 2 : ℂ)) ^ 4 = ((-I * (2 * τ)) ^ 2)⁻¹ := by
    rw [div_pow, one_pow, h4, one_div]
  rw [← hpow]; ring

/- A4: Hurwitz decomposition.  For a function F on ℝ⁴ the sum over O splits into two ℤ⁴-translates
    (coordinates in the basis 1,i,j,k: integer vectors, and integer vectors + (1/2,1/2,1/2,1/2)). -/
-- Statement requires the repo's Hurwitz predicate `Section73b.QH` (Quaternion ℚ) and an equivalence
-- {x : Quaternion ℚ // QH x} ≃ (Fin 4 → ℤ) ⊕ (Fin 4 → ℤ); not written here.

/- A6: exact S-transformation for the coset vector (phase −1, factor |D|^{-1/2}); see report §3(c).
    Needs: the labeling of L#/L by D₂ × A × A (F8.1 isometry), finite Fourier inversion on L#/L. -/
-- OBLIGATION (was a fake `: True` stub, removed): theta_S_law   -- OBLIGATION (statement to be written against rhoTot once the labeling exists)

/- A9: constant-term limit.  For c with 0 ∉ c + L the coset sum tends to 0 as Im τ → ∞; for 0 ∈ c + L it tends to 1. -/
-- OBLIGATION (was a fake `: True` stub, removed): theta_cusp_limit   -- OBLIGATION

end EulerTheta
