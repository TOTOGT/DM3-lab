import Mathlib
open Complex Real

/-- shifted one-dimensional theta: ∑ₙ e(τ (n+s)²) -/
noncomputable def T1 (s τ : ℂ) : ℂ := ∑' n : ℤ, cexp (2 * π * I * τ * ((n : ℂ) + s) ^ 2)

lemma T1_eq (s τ : ℂ) : T1 s τ = cexp (2 * π * I * τ * s ^ 2) * jacobiTheta₂ (2 * τ * s) (2 * τ) := by
  unfold T1 jacobiTheta₂
  rw [← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  unfold jacobiTheta₂_term
  rw [← Complex.exp_add]
  congr 1
  ring

/-- S-law for the shifted one-dimensional theta. -/
theorem T1_S (s τ : ℂ) :
    T1 s τ = 1 / (-I * (2 * τ)) ^ (1 / 2 : ℂ) * jacobiTheta₂ s (-1 / (2 * τ)) := by
  rw [T1_eq, jacobiTheta₂_functional_equation (2 * τ * s) (2 * τ)]
  by_cases hτ : τ = 0
  · subst hτ; simp
  have h2 : (2 * τ * s) / (2 * τ) = s := by field_simp
  rw [h2]
  have : cexp (2 * π * I * τ * s ^ 2) * cexp (-π * I * (2 * τ * s) ^ 2 / (2 * τ)) = 1 := by
    rw [← Complex.exp_add]
    have : 2 * π * I * τ * s ^ 2 + -π * I * (2 * τ * s) ^ 2 / (2 * τ) = 0 := by
      field_simp; ring
    rw [this, Complex.exp_zero]
  calc _ = (cexp (2 * π * I * τ * s ^ 2) * cexp (-π * I * (2 * τ * s) ^ 2 / (2 * τ))) *
        (1 / (-I * (2 * τ)) ^ (1 / 2 : ℂ) * jacobiTheta₂ s (-1 / (2 * τ))) := by ring
    _ = _ := by rw [this, one_mul]

/-- T-law -/
lemma T1_T (s τ : ℂ) (hs : s = 0) : T1 s (τ + 1) = T1 s τ := by
  subst hs
  unfold T1
  refine tsum_congr (fun n => ?_)
  have : cexp (2 * π * I * (τ + 1) * ((n:ℂ) + 0) ^ 2) = cexp (2 * π * I * τ * ((n:ℂ) + 0) ^ 2) *
      cexp (2 * π * I * (n^2 : ℤ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h1 : cexp (2 * π * I * (n^2 : ℤ)) = 1 := by
    rw [mul_comm (2 * (π:ℂ) * I)]; exact Complex.exp_int_mul_two_pi_mul_I _
  rw [this, h1, mul_one]
#print axioms T1_S

/-- four-fold product theta (the ℤ⁴ lattice sum, as a product over coordinates) -/
noncomputable def T4 (s : Fin 4 → ℂ) (τ : ℂ) : ℂ := ∏ i, T1 (s i) τ

/-- dual four-fold product -/
noncomputable def D4 (s : Fin 4 → ℂ) (τ : ℂ) : ℂ := ∏ i, jacobiTheta₂ (s i) (-1 / (2 * τ))

/-- Weight-2 S-law: the square-root factors combine to (-2iτ)^(-2), no branch ambiguity. -/
theorem T4_S (s : Fin 4 → ℂ) (τ : ℂ) :
    T4 s τ = 1 / (-I * (2 * τ)) ^ (2 : ℕ) * D4 s τ := by
  unfold T4 D4
  simp_rw [T1_S _ τ]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [div_pow, one_pow]
  congr 1
  rw [← Complex.cpow_nat_mul]
  norm_num
#print axioms T4_S
