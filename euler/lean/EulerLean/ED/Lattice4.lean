import Mathlib
open Complex Real

noncomputable def g1 (s τ : ℂ) (n : ℤ) : ℂ := cexp (2 * π * I * τ * ((n : ℂ) + s) ^ 2)

lemma g1_eq (s τ : ℂ) (n : ℤ) :
    g1 s τ n = cexp (2 * π * I * τ * s ^ 2) * jacobiTheta₂_term n (2 * τ * s) (2 * τ) := by
  unfold g1 jacobiTheta₂_term
  rw [← Complex.exp_add]; congr 1; ring

lemma g1_summable_norm {τ : ℂ} (hτ : 0 < τ.im) (s : ℂ) : Summable (fun n => ‖g1 s τ n‖) := by
  have h : Summable (jacobiTheta₂_term · (2 * τ * s) (2 * τ)) := by
    rw [summable_jacobiTheta₂_term_iff]; simpa using hτ
  have h2 := (summable_norm_iff.mpr h)
  have : (fun n => ‖g1 s τ n‖) = fun n => ‖cexp (2 * π * I * τ * s ^ 2)‖ * ‖jacobiTheta₂_term n (2 * τ * s) (2 * τ)‖ := by
    funext n; rw [g1_eq, norm_mul]
  rw [this]; exact h2.mul_left _

/-- two-fold: the ℤ² lattice sum factorises -/
lemma tsum_two {τ : ℂ} (hτ : 0 < τ.im) (s t : ℂ) :
    ∑' x : ℤ × ℤ, g1 s τ x.1 * g1 t τ x.2 = (∑' n, g1 s τ n) * (∑' n, g1 t τ n) := by
  rw [tsum_mul_tsum_of_summable_norm (g1_summable_norm hτ s) (g1_summable_norm hτ t)]

/-- four-fold: ∑ over ℤ⁴ of the product equals the product of one-dimensional thetas (the quantity `T4`) -/
lemma tsum_four {τ : ℂ} (hτ : 0 < τ.im) (s : Fin 4 → ℂ) :
    ∑' x : (ℤ × ℤ) × (ℤ × ℤ), (g1 (s 0) τ x.1.1 * g1 (s 1) τ x.1.2) * (g1 (s 2) τ x.2.1 * g1 (s 3) τ x.2.2)
      = (∏ i, ∑' n, g1 (s i) τ n) := by
  have n2 : ∀ a b : ℂ, Summable (fun x : ℤ × ℤ => ‖g1 a τ x.1 * g1 b τ x.2‖) := by
    intro a b
    simp_rw [norm_mul]
    exact (g1_summable_norm hτ a).mul_norm (g1_summable_norm hτ b) |> fun h => by simpa using h
  have key := tsum_mul_tsum_of_summable_norm (f := fun x : ℤ × ℤ => g1 (s 0) τ x.1 * g1 (s 1) τ x.2)
      (g := fun x : ℤ × ℤ => g1 (s 2) τ x.1 * g1 (s 3) τ x.2) (n2 _ _) (n2 _ _)
  rw [← key, tsum_two hτ, tsum_two hτ]
  simp [Fin.prod_univ_succ]
  ring
#print axioms tsum_four
