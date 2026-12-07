import Mathlib
import HurwitzSplit
import Theta1
import Lattice4
import HurwitzTheta
import HurwitzScale
open Complex Real EulerTheta

noncomputable section

/-- joint differentiability of `jacobiTheta₂ (2τs) (2τ)` in `τ`, for `Im τ > 0` -/
lemma jt_comp_diff {τ : ℂ} (hτ : 0 < τ.im) (s : ℂ) :
    DifferentiableAt ℂ (fun τ' : ℂ => jacobiTheta₂ (2 * τ' * s) (2 * τ')) τ := by
  have hτ2 : 0 < (2 * τ).im := by simpa using hτ
  have hF := (hasFDerivAt_jacobiTheta₂ (2 * τ * s) hτ2).differentiableAt
  have hg : DifferentiableAt ℂ (fun τ' : ℂ => ((2 * τ' * s, 2 * τ') : ℂ × ℂ)) τ := by
    refine DifferentiableAt.prodMk ?_ ?_ <;> fun_prop
  exact DifferentiableAt.comp (𝕜 := ℂ) τ (g := fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2) hF hg

/-- the one-dimensional shifted theta is holomorphic in `τ` on the upper half-plane -/
theorem T1_diff {τ : ℂ} (hτ : 0 < τ.im) (s : ℂ) : DifferentiableAt ℂ (fun τ' => T1 s τ') τ := by
  have : (fun τ' => T1 s τ') = fun τ' => cexp (2 * π * I * τ' * s ^ 2) *
      jacobiTheta₂ (2 * τ' * s) (2 * τ') := funext fun τ' => T1_eq s τ'
  rw [this]
  exact (by fun_prop : DifferentiableAt ℂ (fun τ' : ℂ => cexp (2 * π * I * τ' * s ^ 2)) τ).mul
    (jt_comp_diff hτ s)

lemma prod4_diff {f : Fin 4 → ℂ → ℂ} {τ : ℂ} (h : ∀ i, DifferentiableAt ℂ (f i) τ) :
    DifferentiableAt ℂ (fun τ' => ∏ i, f i τ') τ := by
  simp only [Fin.prod_univ_four]
  exact (((h 0).mul (h 1)).mul (h 2)).mul (h 3)

/-- **Holomorphicity of the Hurwitz theta in τ** (pointwise on `Im τ > 0`, hence `DifferentiableOn`
the open upper half-plane). -/
theorem thetaO_differentiableOn (c : Fin 4 → ℝ) :
    DifferentiableOn ℂ (fun τ => thetaO τ c) {τ : ℂ | 0 < τ.im} := by
  intro τ hτ
  have hτ' : 0 < τ.im := hτ
  have hopen : IsOpen {τ : ℂ | 0 < τ.im} := isOpen_lt continuous_const Complex.continuous_im
  have hev : (fun τ' => thetaO τ' c) =ᶠ[nhds τ]
      fun τ' => ∏ i, T1 (c i : ℂ) τ' + ∏ i, T1 ((c i : ℂ) + 1 / 2) τ' :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hτ') fun τ' h => thetaO_split h c
  have hd : DifferentiableAt ℂ (fun τ' => ∏ i, T1 (c i : ℂ) τ' + ∏ i, T1 ((c i : ℂ) + 1 / 2) τ') τ :=
    (prod4_diff fun i => T1_diff hτ' _).add (prod4_diff fun i => T1_diff hτ' _)
  exact ((hd.congr_of_eventuallyEq hev).differentiableWithinAt)

/-- holomorphicity of the scaled theta (p ≠ 0) -/
theorem thetaL_differentiableOn {p : ℝ} (hp : p ≠ 0) (c : Fin 4 → ℝ) :
    DifferentiableOn ℂ (fun τ => thetaL p τ c) {τ : ℂ | 0 < τ.im} := by
  have h1 : DifferentiableOn ℂ (fun τ => thetaO τ (fun i => c i / p)) {τ : ℂ | 0 < τ.im} :=
    thetaO_differentiableOn _
  have hmap : Set.MapsTo (fun τ : ℂ => (p : ℂ) ^ 2 * τ) {τ : ℂ | 0 < τ.im} {τ : ℂ | 0 < τ.im} := by
    intro τ hτ
    have hτ' : 0 < τ.im := hτ
    have : ((p : ℂ) ^ 2 * τ).im = p ^ 2 * τ.im := by
      simp [pow_two, Complex.mul_im]
    show 0 < ((p : ℂ) ^ 2 * τ).im
    rw [this]; positivity
  have h2 := h1.comp (by fun_prop : DifferentiableOn ℂ (fun τ : ℂ => (p : ℂ) ^ 2 * τ) _) hmap
  exact h2.congr fun τ _ => thetaL_eq_thetaO hp τ c
#print axioms thetaO_differentiableOn
#print axioms thetaL_differentiableOn
