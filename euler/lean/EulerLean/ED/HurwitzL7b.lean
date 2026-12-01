import Mathlib
import HurwitzVecS2
open Complex Real EulerTheta

noncomputable section

namespace L7b

/-- real Gaussian decay rate -/
def cc (p : ℕ) : ℝ := 2 * π / (4 * (p : ℝ) ^ 2)

def Nr (p : ℕ) (r : Fin 4 → ℤ) (k : Lam p) : ℝ := ∑ i, (((k.1 i + r i : ℤ)) : ℝ) ^ 2

/-- summand of `thetaR_eq_lam` -/
def tt (p : ℕ) (τ : ℂ) (r : Fin 4 → ℤ) (k : Lam p) : ℂ :=
  cexp (2 * π * I * (τ * (∑ i, (((k.1 i + r i : ℤ)) : ℂ) ^ 2) / (4 * (p : ℂ) ^ 2)))

theorem norm_tt (p : ℕ) (τ : ℂ) (r : Fin 4 → ℤ) (k : Lam p) :
    ‖tt p τ r k‖ = Real.exp (-(cc p) * τ.im * Nr p r k) := by
  unfold tt
  rw [Complex.norm_exp]
  congr 1
  have hN : (∑ i, (((k.1 i + r i : ℤ)) : ℂ) ^ 2) = ((Nr p r k : ℝ) : ℂ) := by
    simp [Nr]
  have hz : (2 * π * I * (τ * (∑ i, (((k.1 i + r i : ℤ)) : ℂ) ^ 2) / (4 * (p : ℂ) ^ 2))) =
      ((cc p * Nr p r k : ℝ) : ℂ) * (I * τ) := by
    rw [hN]; unfold cc; push_cast; ring
  rw [hz, Complex.re_ofReal_mul]
  simp; ring

theorem Nr_nonneg (p : ℕ) (r : Fin 4 → ℤ) (k : Lam p) : 0 ≤ Nr p r k :=
  Finset.sum_nonneg (fun i _ => sq_nonneg _)

theorem Nr_ge_one (p : ℕ) (r : Fin 4 → ℤ) (k : Lam p) (hk : ¬ ∀ i, k.1 i + r i = 0) :
    1 ≤ Nr p r k := by
  push_neg at hk
  obtain ⟨i, hi⟩ := hk
  have h1 : (1 : ℝ) ≤ (((k.1 i + r i : ℤ)) : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ (k.1 i + r i) ^ 2 := by
      have := Int.one_le_abs hi
      nlinarith [sq_abs (k.1 i + r i)]
    exact_mod_cast this
  exact h1.trans (Finset.single_le_sum (f := fun i => (((k.1 i + r i : ℤ)) : ℝ) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem cc_pos {p : ℕ} (hp : p ≠ 0) : 0 < cc p := by
  unfold cc
  have : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  positivity

/-- the Gaussian majorant -/
def G (p : ℕ) (r : Fin 4 → ℤ) (k : Lam p) : ℝ := Real.exp (-(cc p) * Nr p r k)

theorem norm_Fm_I {p : ℕ} (hp : p ≠ 0) (r m : Fin 4 → ℤ) :
    ‖Fm p I r m‖ = Real.exp (-(cc p) * ∑ i, ((m i : ℤ) : ℝ) ^ 2) := by
  unfold Fm
  rw [Complex.norm_exp]
  congr 1
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  set S : ℝ := ∑ i, ((m i : ℤ) : ℝ) ^ 2 with hS
  set R : ℝ := ∑ i, ((m i : ℤ) : ℝ) * ((r i : ℝ) / (2 * (p : ℝ))) with hR
  have h1 : (∑ i, ((m i : ℤ) : ℂ) ^ 2) = (S : ℂ) := by simp [hS]
  have h2 : (∑ i, ((m i : ℤ) : ℂ) * ((((r i : ℝ) / (2 * (p : ℝ)) : ℝ)) : ℂ)) = (R : ℂ) := by
    simp [hR]
  rw [h1, h2]
  have hz : (2 * π * I * (I * (S : ℂ) / (4 * (((p : ℝ)) : ℂ) ^ 2) + (R : ℂ) / (((p : ℝ)) : ℂ))) =
      ((-(cc p * S)  : ℝ) : ℂ) + ((2 * π * R / p : ℝ) : ℂ) * I := by
    unfold cc
    have hpc : ((p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp'
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [hz]
  simp

theorem G_summable {p : ℕ} (hp : p ≠ 0) (r : Fin 4 → ℤ) : Summable (G p r) := by
  have h0 := (Fm_summable hp (τ := I) (by simp) r).norm
  have h1 : Summable (fun m : Fin 4 → ℤ => Real.exp (-(cc p) * ∑ i, ((m i : ℤ) : ℝ) ^ 2)) := by
    refine h0.congr (fun m => norm_Fm_I hp r m)
  have hinj : Function.Injective (fun k : Lam p => k.1 + r) := by
    intro a b h
    apply Subtype.ext
    simpa using h
  refine (h1.comp_injective hinj).congr (fun k => ?_)
  simp [G, Nr]

open Classical in
theorem tt_norm_le_G {p : ℕ} (hp : p ≠ 0) (r : Fin 4 → ℤ) (τ : ℂ) (hτ : 1 ≤ τ.im) (k : Lam p) :
    ‖tt p τ r k‖ ≤ G p r k := by
  rw [norm_tt]
  unfold G
  apply Real.exp_le_exp.2
  have := cc_pos hp
  have hN := Nr_nonneg p r k
  nlinarith [mul_nonneg this.le hN]

open Classical in
theorem thetaR_sub_ind {p : ℕ} (hp : p ≠ 0) (r : Fin 4 → ℤ) (τ : ℂ) (hτ : 1 ≤ τ.im) :
    ‖thetaR p τ r - (if ∃ k : Lam p, ∀ i, k.1 i + r i = 0 then 1 else 0)‖ ≤
      Real.exp (-(cc p) * (τ.im - 1)) * ∑' k, G p r k := by
  have hc := cc_pos hp
  set u : Lam p → ℂ := fun k => if (∀ i, k.1 i + r i = 0) then 0 else tt p τ r k with hu
  set z : Lam p → ℂ := fun k => if (∀ i, k.1 i + r i = 0) then tt p τ r k else 0 with hz
  have hsum : ∀ f : Lam p → ℂ, (∀ k, ‖f k‖ ≤ ‖tt p τ r k‖) → Summable f := fun f hf =>
    Summable.of_norm_bounded (G_summable hp r) (fun k => (hf k).trans (tt_norm_le_G hp r τ hτ k))
  have hsu : Summable u := hsum u (fun k => by
    simp only [hu]; split_ifs <;> simp)
  have hsz : Summable z := hsum z (fun k => by
    simp only [hz]; split_ifs <;> simp)
  have htt : ∀ k, tt p τ r k = u k + z k := fun k => by
    simp only [hu, hz]; split_ifs <;> simp
  have hθ : thetaR p τ r = ∑' k, u k + ∑' k, z k := by
    rw [thetaR_eq_lam hp]
    show ∑' k, tt p τ r k = _
    rw [← hsu.tsum_add hsz]
    exact tsum_congr htt
  have hz1 : ∑' k, z k = if ∃ k : Lam p, ∀ i, k.1 i + r i = 0 then 1 else 0 := by
    split_ifs with hex
    · obtain ⟨k0, hk0⟩ := hex
      rw [tsum_eq_single k0]
      · simp only [hz, if_pos hk0, tt]
        have : (∑ i, (((k0.1 i + r i : ℤ)) : ℂ) ^ 2) = 0 := by
          refine Finset.sum_eq_zero (fun i _ => ?_)
          rw [hk0 i]; simp
        rw [this]; simp
      · intro k hk
        simp only [hz]
        rw [if_neg]
        intro hkk
        apply hk
        apply Subtype.ext
        funext i
        have h1 := hkk i
        have h2 := hk0 i
        omega
    · push_neg at hex
      have : z = fun _ => 0 := funext (fun k => by
        simp only [hz]
        rw [if_neg (by intro h; obtain ⟨i, hi⟩ := hex k; exact hi (h i))])
      rw [this]; simp
  have hbound : ∀ k, ‖u k‖ ≤ Real.exp (-(cc p) * (τ.im - 1)) * G p r k := by
    intro k
    by_cases hZ : ∀ i, k.1 i + r i = 0
    · simp only [hu, if_pos hZ, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    · simp only [hu, if_neg hZ]
      rw [norm_tt]
      unfold G
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have hN := Nr_ge_one p r k hZ
      nlinarith [mul_nonneg hc.le (mul_nonneg (sub_nonneg.2 hτ) (sub_nonneg.2 hN))]
  have hnorm : ‖∑' k, u k‖ ≤ Real.exp (-(cc p) * (τ.im - 1)) * ∑' k, G p r k :=
    tsum_of_norm_bounded ((G_summable hp r).hasSum.mul_left _) hbound
  rw [hθ, hz1, add_sub_cancel_right]
  exact hnorm

end L7b
end
