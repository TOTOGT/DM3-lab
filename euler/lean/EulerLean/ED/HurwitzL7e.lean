import Mathlib
import HurwitzL7b
import HurwitzL6b
open Complex Real EulerTheta UpperHalfPlane Filter Topology

noncomputable section

namespace L7b

theorem tendsto_bound {p : ℕ} (hp : p ≠ 0) (C : ℝ) :
    Tendsto (fun τ : ℍ => Real.exp (-(cc p) * (τ.im - 1)) * C) atImInfty (𝓝 0) := by
  have hc := cc_pos hp
  have h1 : Tendsto (fun y : ℝ => Real.exp (-(cc p) * (y - 1)) * C) atTop (𝓝 0) := by
    have h2 : Tendsto (fun y : ℝ => cc p * (y - 1)) atTop atTop :=
      Tendsto.const_mul_atTop hc (tendsto_atTop_add_const_right _ (-1) tendsto_id)
    have h3 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h2
    have h4 := h3.mul_const C
    simpa [Function.comp, neg_mul] using h4
  exact h1.comp tendsto_comap

open Classical in
theorem tendsto_thetaR {p : ℕ} (hp : p ≠ 0) (r : Fin 4 → ℤ) :
    Tendsto (fun τ : ℍ => thetaR p (τ : ℂ) r) atImInfty
      (𝓝 (if ∃ k : Lam p, ∀ i, k.1 i + r i = 0 then 1 else 0)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    (tendsto_bound hp (∑' k, G p r k))
  have : ∀ᶠ τ : ℍ in atImInfty, 1 ≤ τ.im := by
    exact tendsto_comap.eventually (eventually_ge_atTop 1)
  filter_upwards [this] with τ hτ
  exact thetaR_sub_ind hp r (τ : ℂ) hτ

theorem secq_mem_iff {p : ℕ} (d : Qd p) : d = 0 ↔ ((secq p d).1 ∈ Lam p) := by
  conv_lhs => rw [← mk_secq (p := p) d]
  rw [QuotientAddGroup.eq_zero_iff]
  simp [AddSubgroup.mem_addSubgroupOf]

theorem exists_iff_zero {p : ℕ} (d : Qd p) :
    (∃ k : Lam p, ∀ i, k.1 i + (secq p d).1 i = 0) ↔ d = 0 := by
  rw [secq_mem_iff]
  constructor
  · rintro ⟨k, hk⟩
    have : (secq p d).1 = -k.1 := by funext i; have := hk i; simp only [Pi.neg_apply]; omega
    rw [this]; exact (Lam p).neg_mem k.2
  · intro h
    refine ⟨⟨-(secq p d).1, (Lam p).neg_mem h⟩, fun i => ?_⟩
    simp

open Classical in
theorem tendsto_Thv {p : ℕ} (hp : p ≠ 0) (d : Qd p) :
    Tendsto (fun τ : ℍ => Thv p (τ : ℂ) d) atImInfty (𝓝 (if d = 0 then 1 else 0)) := by
  have := tendsto_thetaR hp (secq p d).1
  simp only [exists_iff_zero] at this
  exact this

open Classical in
theorem tendsto_ThT (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2))
    (hxy : x' ^ 2 + y' ^ 2 = -1) (hodd : Odd p) :
    Tendsto (fun τ : ℍ => ThT p hp2 x' y' hxy hodd (τ : ℂ)) atImInfty
      (𝓝 (EulerP2G.F0 (p ^ 2))) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine tendsto_pi_nhds.2 (fun ε => tendsto_pi_nhds.2 (fun w => ?_))
  have h := tendsto_Thv hp ((Edisc p hp2 x' y' hxy hodd).symm (ε, w))
  have hval : (EulerP2G.F0 (p ^ 2)) ε w =
      (if (Edisc p hp2 x' y' hxy hodd).symm (ε, w) = 0 then 1 else 0) := by
    simp only [EulerP2G.F0, EulerP2G.e0, EulerP2G.delta0, Pi.smul_apply, smul_eq_mul]
    have : (Edisc p hp2 x' y' hxy hodd).symm (ε, w) = 0 ↔ (ε = 0 ∧ w = 0) := by
      rw [AddEquiv.symm_apply_eq]; simp [Prod.ext_iff]
    simp only [this]
    split_ifs <;> simp_all
  rw [hval]
  exact h

end L7b
end
