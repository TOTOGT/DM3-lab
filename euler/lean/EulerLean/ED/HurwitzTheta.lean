import Mathlib
import HurwitzSplit
import Lattice4
import Theta1
open Complex Real EulerTheta

noncomputable section

def e4 : (Fin 4 → ℤ) ≃ (ℤ × ℤ) × (ℤ × ℤ) where
  toFun x := ((x 0, x 1), (x 2, x 3))
  invFun y := ![y.1.1, y.1.2, y.2.1, y.2.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv y := rfl

lemma mulS {ι ι' : Type*} (f : ι → ℂ) (g : ι' → ℂ) (hf : Summable fun n => ‖f n‖)
    (hg : Summable fun n => ‖g n‖) : Summable (fun x : ι × ι' => ‖f x.1 * g x.2‖) := by
  have := hf.mul_norm hg
  simpa [norm_mul] using this

lemma prod_e4 (f : Fin 4 → ℤ → ℂ) (y : (ℤ × ℤ) × (ℤ × ℤ)) :
    ∏ i, f i ((e4.symm y) i) = (f 0 y.1.1 * f 1 y.1.2) * (f 2 y.2.1 * f 3 y.2.2) := by
  rw [Fin.prod_univ_four]
  show f 0 y.1.1 * f 1 y.1.2 * f 2 y.2.1 * f 3 y.2.2 = _
  ring

theorem tsum_four_gen (f : Fin 4 → ℤ → ℂ) (hf : ∀ i, Summable fun n => ‖f i n‖) :
    ∑' x : Fin 4 → ℤ, ∏ i, f i (x i) = ∏ i, ∑' n, f i n := by
  have A := mulS (f 0) (f 1) (hf 0) (hf 1)
  have B := mulS (f 2) (f 3) (hf 2) (hf 3)
  have key := tsum_mul_tsum_of_summable_norm
      (f := fun x : ℤ × ℤ => f 0 x.1 * f 1 x.2) (g := fun x : ℤ × ℤ => f 2 x.1 * f 3 x.2) A B
  have t01 := tsum_mul_tsum_of_summable_norm (hf 0) (hf 1)
  have t23 := tsum_mul_tsum_of_summable_norm (hf 2) (hf 3)
  calc ∑' x : Fin 4 → ℤ, ∏ i, f i (x i)
      = ∑' y : (ℤ × ℤ) × (ℤ × ℤ), ∏ i, f i ((e4.symm y) i) := (e4.symm.tsum_eq _).symm
    _ = ∑' y : (ℤ × ℤ) × (ℤ × ℤ), (f 0 y.1.1 * f 1 y.1.2) * (f 2 y.2.1 * f 3 y.2.2) :=
        tsum_congr (prod_e4 f)
    _ = (∑' x : ℤ × ℤ, f 0 x.1 * f 1 x.2) * (∑' x : ℤ × ℤ, f 2 x.1 * f 3 x.2) := key.symm
    _ = _ := by rw [← t01, ← t23]; simp [Fin.prod_univ_four]; ring

theorem summable_four_gen (f : Fin 4 → ℤ → ℂ) (hf : ∀ i, Summable fun n => ‖f i n‖) :
    Summable fun x : Fin 4 → ℤ => ∏ i, f i (x i) := by
  have A := mulS (f 0) (f 1) (hf 0) (hf 1)
  have B := mulS (f 2) (f 3) (hf 2) (hf 3)
  have A' := summable_mul_of_summable_norm (f := f 0) (g := f 1) (hf 0) (hf 1)
  have B' := summable_mul_of_summable_norm (f := f 2) (g := f 3) (hf 2) (hf 3)
  have C := summable_mul_of_summable_norm
      (f := fun x : ℤ × ℤ => f 0 x.1 * f 1 x.2) (g := fun x : ℤ × ℤ => f 2 x.1 * f 3 x.2) A B
  rw [← e4.symm.summable_iff]
  exact (C.congr fun y => (prod_e4 f y).symm)

/-- the Hurwitz-lattice theta with real shift `c` -/
def thetaO (τ : ℂ) (c : Fin 4 → ℝ) : ℂ :=
  ∑' x : hurSet, cexp (2 * π * I * τ * ∑ i, (((x.1 i : ℝ) : ℂ) + (c i : ℂ)) ^ 2)

lemma g1_norm_summable' {τ : ℂ} (hτ : 0 < τ.im) (s : ℂ) : Summable fun n => ‖g1 s τ n‖ :=
  g1_summable_norm hτ s

lemma term_int (τ : ℂ) (c : Fin 4 → ℝ) (n : Fin 4 → ℤ) :
    cexp (2 * π * I * τ * ∑ i, ((((fun i => (n i : ℝ)) i : ℝ) : ℂ) + (c i : ℂ)) ^ 2)
      = ∏ i, g1 (c i : ℂ) τ (n i) := by
  unfold g1
  rw [← Complex.exp_sum, Finset.mul_sum]
  congr 1
  try (apply Finset.sum_congr rfl; intro i _; push_cast; try ring)

lemma term_half (τ : ℂ) (c : Fin 4 → ℝ) (n : Fin 4 → ℤ) :
    cexp (2 * π * I * τ * ∑ i, ((((fun i => (n i : ℝ) + 1 / 2) i : ℝ) : ℂ) + (c i : ℂ)) ^ 2)
      = ∏ i, g1 ((c i : ℂ) + 1 / 2) τ (n i) := by
  unfold g1
  rw [← Complex.exp_sum, Finset.mul_sum]
  congr 1
  try (apply Finset.sum_congr rfl; intro i _; push_cast; try ring)

/-- Two-translate split of the Hurwitz theta, in terms of the 1-D thetas `T1`. -/
theorem thetaO_split {τ : ℂ} (hτ : 0 < τ.im) (c : Fin 4 → ℝ) :
    thetaO τ c = ∏ i, T1 (c i : ℂ) τ + ∏ i, T1 ((c i : ℂ) + 1 / 2) τ := by
  set F : (Fin 4 → ℝ) → ℂ :=
    fun x => cexp (2 * π * I * τ * ∑ i, (((x i : ℝ) : ℂ) + (c i : ℂ)) ^ 2) with hF
  have s1 := summable_four_gen (fun i n => g1 (c i : ℂ) τ n) (fun i => g1_summable_norm hτ _)
  have s2 := summable_four_gen (fun i n => g1 ((c i : ℂ) + 1 / 2) τ n)
    (fun i => g1_summable_norm hτ _)
  have h1 : Summable fun n : Fin 4 → ℤ => F (fun i => (n i : ℝ)) :=
    s1.congr fun n => (term_int τ c n).symm
  have h2 : Summable fun n : Fin 4 → ℤ => F (fun i => (n i : ℝ) + 1 / 2) :=
    s2.congr fun n => (term_half τ c n).symm
  have e1 : ∑' n : Fin 4 → ℤ, F (fun i => (n i : ℝ)) = ∏ i, T1 (c i : ℂ) τ := by
    rw [tsum_congr (fun n => term_int τ c n),
      tsum_four_gen (fun i n => g1 (c i : ℂ) τ n) (fun i => g1_summable_norm hτ _)]
    rfl
  have e2 : ∑' n : Fin 4 → ℤ, F (fun i => (n i : ℝ) + 1 / 2) =
      ∏ i, T1 ((c i : ℂ) + 1 / 2) τ := by
    rw [tsum_congr (fun n => term_half τ c n),
      tsum_four_gen (fun i n => g1 ((c i : ℂ) + 1 / 2) τ n) (fun i => g1_summable_norm hτ _)]
    rfl
  show ∑' x : hurSet, F x.1 = _
  rw [tsum_hur F h1 h2, e1, e2]

lemma im_half {τ : ℂ} (hτ : 0 < τ.im) : 0 < (τ / 2).im := by
  simpa using hτ

lemma im_neg_inv {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
  exact div_pos hτ (Complex.normSq_pos.mpr (fun h => by simp [h] at hτ))

lemma jt_norm_summable {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun n : ℤ => ‖jacobiTheta₂_term n z τ‖ :=
  summable_norm_iff.mpr ((summable_jacobiTheta₂_term_iff z τ).mpr hτ)

lemma jt_half (n : ℤ) (z τ : ℂ) :
    jacobiTheta₂_term n (z + 1 / 2) τ = (-1 : ℂ) ^ n * jacobiTheta₂_term n z τ := by
  unfold jacobiTheta₂_term
  have : cexp (2 * π * I * n * (z + 1 / 2) + π * I * n ^ 2 * τ)
      = cexp (π * I * n) * cexp (2 * π * I * n * z + π * I * n ^ 2 * τ) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [this]
  congr 1
  rw [show (π : ℂ) * I * n = n * (π * I) by ring, Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- 4-fold dual product as a sum over ℤ⁴ -/
lemma D4_tsum {τ : ℂ} (hτ : 0 < τ.im) (s : Fin 4 → ℂ) :
    ∏ i, jacobiTheta₂ (s i) τ = ∑' m : Fin 4 → ℤ, ∏ i, jacobiTheta₂_term (m i) (s i) τ := by
  rw [tsum_four_gen (fun i n => jacobiTheta₂_term n (s i) τ) (fun i => jt_norm_summable hτ _)]
  rfl

lemma half_arg {τ : ℂ} (hτ0 : τ ≠ 0) : -1 / (2 * (-1 / τ)) = τ / 2 := by
  field_simp

/-- Combined character sum: the two translates give the factor `1 + (-1)^(∑ mᵢ)`. -/
theorem thetaO_dual {τ' : ℂ} (hτ' : 0 < τ'.im) (c : Fin 4 → ℝ) :
    thetaO τ' c = 1 / (-I * (2 * τ')) ^ (2 : ℕ) *
      ∑' m : Fin 4 → ℤ, (1 + (-1 : ℂ) ^ (∑ i, m i)) *
        ∏ i, jacobiTheta₂_term (m i) (c i : ℂ) (-1 / (2 * τ')) := by
  have hτ2 : 0 < (-1 / (2 * τ')).im := by
    have := im_neg_inv (τ := 2 * τ') (by simpa using hτ')
    exact this
  rw [thetaO_split hτ' c]
  have A := T4_S (fun i => (c i : ℂ)) τ'
  have B := T4_S (fun i => (c i : ℂ) + 1 / 2) τ'
  unfold T4 at A B
  unfold D4 at A B
  rw [A, B, ← mul_add]
  congr 1
  rw [D4_tsum hτ2, D4_tsum hτ2]
  have sA := summable_four_gen (fun i n => jacobiTheta₂_term n (c i : ℂ) (-1 / (2 * τ')))
    (fun i => jt_norm_summable hτ2 _)
  have hh : ∀ m : Fin 4 → ℤ, ∏ i, jacobiTheta₂_term (m i) ((c i : ℂ) + 1 / 2) (-1 / (2 * τ')) =
      (-1 : ℂ) ^ (∑ i, m i) * ∏ i, jacobiTheta₂_term (m i) (c i : ℂ) (-1 / (2 * τ')) := by
    intro m
    simp_rw [jt_half]
    rw [Finset.prod_mul_distrib]
    congr 1
    simp [Fin.sum_univ_four, Fin.prod_univ_four, zpow_add₀]
  have sB := (summable_four_gen
    (fun i n => jacobiTheta₂_term n ((c i : ℂ) + 1 / 2) (-1 / (2 * τ')))
    (fun i => jt_norm_summable hτ2 _))
  simp_rw [hh]
  have sB' : Summable fun m : Fin 4 → ℤ =>
      (-1 : ℂ) ^ (∑ i, m i) * ∏ i, jacobiTheta₂_term (m i) (c i : ℂ) (-1 / (2 * τ')) :=
    sB.congr hh
  rw [← Summable.tsum_add sA sB']
  exact tsum_congr fun m => by rw [add_mul, one_mul]

lemma factor_val {τ : ℂ} (hτ0 : τ ≠ 0) :
    1 / (-I * (2 * (-1 / τ))) ^ (2 : ℕ) = -(τ ^ 2 / 4) := by
  have hI : I ^ 2 = -1 := Complex.I_sq
  field_simp
  ring_nf
  rw [hI]
  ring

lemma char_factor (s : ℤ) (x : ℂ) :
    (1 + (-1 : ℂ) ^ s) * x = 2 * (if Even s then x else 0) := by
  by_cases h : Even s
  · rw [h.neg_one_zpow, if_pos h]; ring
  · have : Odd s := Int.not_even_iff_odd.mp h
    rw [this.neg_one_zpow]; simp [h]

lemma term_val (τ : ℂ) (c : Fin 4 → ℝ) (m : Fin 4 → ℤ) :
    ∏ i, jacobiTheta₂_term (m i) (c i : ℂ) (τ / 2) =
      cexp (2 * π * I * (τ * (∑ i, ((m i : ℤ) : ℂ) ^ 2) / 4 + ∑ i, ((m i : ℤ) : ℂ) * (c i : ℂ))) := by
  unfold jacobiTheta₂_term
  rw [← Complex.exp_sum]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Hurwitz theta S-law, Euclidean form.**  For `Im τ > 0`:
`Θ_{O,c}(-1/τ) = -(τ²/2) ∑_{m ∈ ℤ⁴, ∑ mᵢ even} e(τ|m|²/4 + m·c)`. -/
theorem thetaO_S {τ : ℂ} (hτ : 0 < τ.im) (c : Fin 4 → ℝ) :
    thetaO (-1 / τ) c = -(τ ^ 2 / 2) *
      ∑' m : Fin 4 → ℤ, if Even (∑ i, m i) then
        cexp (2 * π * I * (τ * (∑ i, ((m i : ℤ) : ℂ) ^ 2) / 4 + ∑ i, ((m i : ℤ) : ℂ) * (c i : ℂ)))
      else 0 := by
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  rw [thetaO_dual (im_neg_inv hτ) c, factor_val hτ0, half_arg hτ0]
  simp_rw [char_factor, term_val]
  rw [tsum_mul_left]
  ring
#print axioms thetaO_S
