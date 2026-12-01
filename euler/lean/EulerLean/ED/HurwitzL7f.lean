import Mathlib
import HurwitzL7e
import HurwitzL7d
import HurwitzL5e
open Section71d SectionA4o SectionA4e SectionA4l SectionA4m2 EDd8 Complex Real Matrix
open UpperHalfPlane Filter Topology MatrixGroups ModularForm
open scoped Manifold

noncomputable section

namespace L7f
open Classical

section f
variable (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (xsp ysp : ZMod p) (hxyp : xsp ^ 2 + ysp ^ 2 = -1)

/-- the scalar theta combination as a function on `ℍ` -/
def FF (f : SectionA3b.Yp p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp → ℂ)
    (h : SectionA2.PGL2 p) : ℍ → ℂ := fun τ => L6.Fsc p hp2 xsp ysp hxyp f h (τ : ℂ)

/-- the ℂ-linear functional `λ_{f,h}` on the representation space -/
def lamLin (f : SectionA3b.Yp p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp → ℂ)
    (h : SectionA2.PGL2 p) : EulerP2G.WD (p ^ 2) →ₗ[ℂ] ℂ where
  toFun := EulerP2K.lam (p ^ 2) p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp f h
  map_add' := EulerP2K.lam_add _ p _ xsp ysp hxyp f h
  map_smul' c F := by
    simpa using EulerP2K.lam_smul _ p _ xsp ysp hxyp f h c F

include hp2 hxyp

theorem denom_eq (γ : SL(2, ℤ)) (τ : ℍ) :
    denom (Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) (τ : ℂ) =
      (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) := by
  simp [UpperHalfPlane.denom]

/-- **slash transform equals the functional applied to `ρ(γ)Θ`** (every `γ ∈ SL₂(ℤ)`). -/
theorem slash_eq (f : SectionA3b.Yp p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp → ℂ)
    (h : SectionA2.PGL2 p) (γ : SL(2, ℤ)) (τ : ℍ) :
    (FF p hp2 xsp ysp hxyp f h ∣[(2 : ℤ)] γ) τ =
      EulerP2K.lam (p ^ 2) p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp f h
        (EulerP2G.rhoTot (p ^ 2) γ (L6.ThA p hp2 xsp ysp hxyp (τ : ℂ))) := by
  rw [ModularForm.SL_slash_apply, denom_eq p hp2 xsp ysp hxyp]
  have hne : (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero
      (Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) τ
    rwa [denom_eq p hp2 xsp ysp hxyp] at this
  show L6.Fsc p hp2 xsp ysp hxyp f h ((γ • τ : ℍ) : ℂ) * _ = _
  unfold L6.Fsc
  rw [L6.ThA_law, EulerP2K.lam_smul]
  rw [show (-(2 : ℤ)) = -((2 : ℕ) : ℤ) by norm_num, _root_.zpow_neg, zpow_natCast]
  field_simp

/-- **L7b/L7c/L7d at one cusp representative**: `FF ∣[2] γ` tends to `0` at `i∞`, for every
`γ ∈ SL₂(ℤ)`, uniformly in `Re τ` (the filter is `atImInfty`). -/
theorem slash_zero_atImInfty (fe : EY p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp)
    (h : SectionA2.PGL2 p)
    (h1 : inner ℂ (oneY p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp) fe = 0)
    (h2 : inner ℂ (chiE p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp) fe = 0)
    (γ : SL(2, ℤ)) :
    IsZeroAtImInfty (FF p hp2 xsp ysp hxyp fe.ofLp h ∣[(2 : ℤ)] γ) := by
  let L : EulerP2G.WD (p ^ 2) →ₗ[ℂ] ℂ :=
    (lamLin p hp2 xsp ysp hxyp fe.ofLp h).comp (L5.rhoLin (p ^ 2) γ)
  have hfun : (FF p hp2 xsp ysp hxyp fe.ofLp h ∣[(2 : ℤ)] γ) =
      fun τ : ℍ => L (L6.ThA p hp2 xsp ysp hxyp (τ : ℂ)) := by
    funext τ
    rw [slash_eq p hp2 xsp ysp hxyp]
    rfl
  have hcont : Continuous L := LinearMap.continuous_of_finiteDimensional L
  have hT := L7b.tendsto_ThT p hp2 (L6.xl p hp2 xsp ysp hxyp) (L6.yl p hp2 xsp ysp hxyp)
    (L6.lift_sq p hp2 xsp ysp hxyp) (L6.p_odd' p hp2)
  have h0 : L (EulerP2G.F0 (p ^ 2)) = 0 := by
    show EulerP2K.lam (p ^ 2) p _ xsp ysp hxyp fe.ofLp h (EulerP2G.rhoTot (p ^ 2) γ (EulerP2G.F0 (p ^ 2))) = 0
    exact L7.lam_rhoTot_F0 (p ^ 2) p rfl _ xsp ysp hxyp fe h h1 h2 γ
  have := (hcont.tendsto _).comp hT
  rw [h0] at this
  show Tendsto _ _ _
  rw [hfun]
  exact this

/-- invariance under `Γ₀(2p²)` in slash form -/
theorem slash_Gamma0 (f : SectionA3b.Yp p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp → ℂ)
    (h : SectionA2.PGL2 p) (γ : CongruenceSubgroup.Gamma0 (2 * p ^ 2)) :
    (FF p hp2 xsp ysp hxyp f h ∣[(2 : ℤ)] (γ : SL(2, ℤ))) = FF p hp2 xsp ysp hxyp f h := by
  rw [ModularForm.SL_slash_def]
  funext τ
  have hne : (((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) * (τ : ℂ) + (((γ : SL(2, ℤ)) 1 1 : ℤ) : ℂ) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero
      (Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (γ : SL(2, ℤ)))) τ
    rwa [denom_eq p hp2 xsp ysp hxyp] at this
  rw [denom_eq p hp2 xsp ysp hxyp]
  show L6.Fsc p hp2 xsp ysp hxyp f h ((((γ : SL(2, ℤ))) • τ : ℍ) : ℂ) * _ = L6.Fsc p hp2 xsp ysp hxyp f h (τ : ℂ)
  rw [L6.Fsc_transform_Gamma0 p hp2 xsp ysp hxyp f h γ τ]
  rw [show (-(2 : ℤ)) = -((2 : ℕ) : ℤ) by norm_num, _root_.zpow_neg, zpow_natCast]
  field_simp

theorem FF_mdiff (f : SectionA3b.Yp p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp → ℂ)
    (h : SectionA2.PGL2 p) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (FF p hp2 xsp ysp hxyp f h) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine (L6.Fsc_differentiableOn p hp2 xsp ysp hxyp f h).congr (fun z hz => ?_)
  have hz' : 0 < z.im := hz
  simp [FF, Function.comp, UpperHalfPlane.ofComplex_apply_of_im_pos hz']

/-- **All-cusp vanishing**: for every cusp `c` of `Γ₀(2p²)` (as a subgroup of `GL₂(ℝ)`),
`FF` is zero at `c` in Mathlib's sense (`OnePoint.IsZeroAt`, all `g` with `g • ∞ = c`). -/
theorem zero_at_all_cusps (fe : EY p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp)
    (h : SectionA2.PGL2 p)
    (h1 : inner ℂ (oneY p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp) fe = 0)
    (h2 : inner ℂ (chiE p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp) fe = 0)
    {c : OnePoint ℝ}
    (hc : IsCusp c (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (CongruenceSubgroup.Gamma0 (2 * p ^ 2)))) :
    c.IsZeroAt (FF p hp2 xsp ysp hxyp fe.ofLp h) 2 := by
  have hc' : IsCusp c (Matrix.SpecialLinearGroup.mapGL ℝ).range :=
    IsCusp.mono (Subgroup.map_le_range _ _) hc
  obtain ⟨g, hg⟩ := isCusp_SL2Z_iff'.1 hc'
  rw [OnePoint.isZeroAt_iff_exists_SL2Z hc']
  exact ⟨g, hg.symm, slash_zero_atImInfty p hp2 xsp ysp hxyp fe h h1 h2 g⟩

/-- **L7e: the Mathlib object `CuspForm Γ₀(2p²) 2`.** -/
def cuspForm (fe : EY p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp)
    (h : SectionA2.PGL2 p)
    (h1 : inner ℂ (oneY p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp) fe = 0)
    (h2 : inner ℂ (chiE p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp) fe = 0) :
    CuspForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (CongruenceSubgroup.Gamma0 (2 * p ^ 2))) 2 where
  toFun := FF p hp2 xsp ysp hxyp fe.ofLp h
  slash_action_eq' := by
    intro γ hγ
    obtain ⟨γ0, hγ0, rfl⟩ := Subgroup.mem_map.1 hγ
    have := slash_Gamma0 p hp2 xsp ysp hxyp fe.ofLp h ⟨γ0, hγ0⟩
    rw [ModularForm.SL_slash] at this
    exact this
  holo' := FF_mdiff p hp2 xsp ysp hxyp fe.ofLp h
  zero_at_cusps' := fun {c} hc => zero_at_all_cusps p hp2 xsp ysp hxyp fe h h1 h2 hc

/-- coercion-to-function identity -/
theorem cuspForm_coe (fe : EY p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp)
    (h : SectionA2.PGL2 p) (h1 h2) (τ : ℍ) :
    cuspForm p hp2 xsp ysp hxyp fe h h1 h2 τ = L6.Fsc p hp2 xsp ysp hxyp fe.ofLp h (τ : ℂ) := rfl

end f
end L7f
end
