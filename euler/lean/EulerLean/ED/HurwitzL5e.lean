import Mathlib
import HurwitzL5d
import EulerP2J
import Cocycle
open Section71d EulerP2 Complex Real Matrix MatrixGroups UpperHalfPlane

noncomputable section

namespace L5

variable (P : ℕ) [NeZero P]

theorem rhoTot_add (γ : EulerP2G.SL2Z) (F G : EulerP2G.WD P) :
    EulerP2G.rhoTot P γ (F + G) = EulerP2G.rhoTot P γ F + EulerP2G.rhoTot P γ G := by
  unfold EulerP2G.rhoTot EulerP2G.tens EulerP2G.mact EulerP2G.pw
  funext d
  simp [map_add, smul_add, Finset.sum_add_distrib]

theorem rhoTot_smul (γ : EulerP2G.SL2Z) (c : ℂ) (F : EulerP2G.WD P) :
    EulerP2G.rhoTot P γ (c • F) = c • EulerP2G.rhoTot P γ F := by
  unfold EulerP2G.rhoTot EulerP2G.tens EulerP2G.mact EulerP2G.pw
  funext d
  simp [map_smul, Finset.smul_sum, smul_comm c]

/-- `rhoTot` as a linear endomorphism -/
def rhoLin (γ : EulerP2G.SL2Z) : Module.End ℂ (EulerP2G.WD P) where
  toFun := EulerP2G.rhoTot P γ
  map_add' := rhoTot_add P γ
  map_smul' := rhoTot_smul P γ

/-- `rhoTot` as a monoid homomorphism `SL(2,ℤ) →* End(ℂ[D])` -/
def rhoHom : SL(2, ℤ) →* Module.End ℂ (EulerP2G.WD P) where
  toFun := rhoLin P
  map_one' := by
    apply LinearMap.ext; intro F
    exact EulerP2G.rhoTot_one P F
  map_mul' := by
    intro γ δ
    apply LinearMap.ext; intro F
    exact EulerP2G.rhoTot_mul P γ δ F

end L5

/-- the weight-2 automorphy cocycle `j(g,τ) = (cτ + d)²` on `ℍ` -/
def jcoc : Cocycle SL(2, ℤ) ℍ where
  j g τ := (((g 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((g 1 1 : ℤ) : ℂ)) ^ 2
  mul g h τ := by
    have hne : ((h 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((h 1 1 : ℤ) : ℂ) ≠ 0 := by
      have := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ h) τ
      simpa [UpperHalfPlane.denom] using this
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      eq_intCast, algebraMap_int_eq, Int.coe_castRingHom]
    push_cast
    field_simp
    ring
  one τ := by simp

theorem jcoc_ne (g : SL(2, ℤ)) (τ : ℍ) : jcoc.j g τ ≠ 0 := by
  have := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ g) τ
  have h : ((g 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
    simpa [UpperHalfPlane.denom] using this
  exact pow_ne_zero 2 h

#print axioms L5.rhoHom
#print axioms jcoc
#print axioms jcoc_ne
