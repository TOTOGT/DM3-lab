import Mathlib
import HurwitzL6a
open Section71d EulerP2 Complex Real Matrix MatrixGroups UpperHalfPlane

noncomputable section

namespace L6

section c
variable (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (xsp ysp : ZMod p) (hxyp : xsp ^ 2 + ysp ^ 2 = -1)

include hp2 hxyp

/-- **L6c**: scalar theta combination `F_{f,h}(τ) = λ_{f,h}(Θ(τ))`, with `λ` the exact
`EulerP2K.lam` (complex-linear, support `iota`, weights `EDd8.Wt`). -/
def Fsc (f : SectionA3b.Yp p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp → ℂ)
    (h : SectionA2.PGL2 p) (τ : ℂ) : ℂ :=
  EulerP2K.lam (p ^ 2) p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp f h
    (ThA p hp2 xsp ysp hxyp τ)

/-- **L6d**: weight-two transformation on `Γ₀(2p²)` (divisibility form, trivial character). -/
theorem Fsc_transform (f : SectionA3b.Yp p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp → ℂ)
    (h : SectionA2.PGL2 p) (γ : SL(2, ℤ)) (hγ : ((2 * p ^ 2 : ℕ) : ℤ) ∣ γ 1 0) (τ : ℍ) :
    Fsc p hp2 xsp ysp hxyp f h ((γ • τ : ℍ) : ℂ) =
      ((((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ 2) * Fsc p hp2 xsp ysp hxyp f h (τ : ℂ) := by
  unfold Fsc
  rw [ThA_law, EulerP2K.lam_smul, EulerP2K.lam_rhoTot (p ^ 2) p _ xsp ysp hxyp rfl f h γ hγ]

/-- same, phrased with Mathlib's `Gamma0 (2p²)`. -/
theorem Fsc_transform_Gamma0 (f : SectionA3b.Yp p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp → ℂ)
    (h : SectionA2.PGL2 p) (γ : CongruenceSubgroup.Gamma0 (2 * p ^ 2)) (τ : ℍ) :
    Fsc p hp2 xsp ysp hxyp f h (((γ : SL(2, ℤ)) • τ : ℍ) : ℂ) =
      (((((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) * (τ : ℂ) + (((γ : SL(2, ℤ)) 1 1 : ℤ) : ℂ)) ^ 2) *
        Fsc p hp2 xsp ysp hxyp f h (τ : ℂ) := by
  refine Fsc_transform p hp2 xsp ysp hxyp f h γ ?_ τ
  have := (CongruenceSubgroup.Gamma0_mem).1 γ.2
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by exact_mod_cast this)

/-- **L6e**: holomorphicity of the scalar combination on the upper half-plane. -/
theorem Fsc_differentiableOn (f : SectionA3b.Yp p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp → ℂ)
    (h : SectionA2.PGL2 p) :
    DifferentiableOn ℂ (Fsc p hp2 xsp ysp hxyp f h) {τ : ℂ | 0 < τ.im} := by
  unfold Fsc EulerP2K.lam
  refine DifferentiableOn.fun_sum (fun M _ => ?_)
  refine DifferentiableOn.const_mul ?_ _
  unfold ThA
  exact ThT_differentiableOn p hp2 _ _ _ _ _ _

end c
end L6
end
