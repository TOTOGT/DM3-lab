import Mathlib
import HurwitzL5e
open Section71d EulerP2 Complex Real Matrix MatrixGroups UpperHalfPlane

noncomputable section

section
variable (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2))
  (hxy : x' ^ 2 + y' ^ 2 = -1) (hodd : Odd p)

/-- the transported theta vector as a function on `ℍ` -/
def ThTH (τ : ℍ) : EulerP2G.WD (p ^ 2) := ThT p hp2 x' y' hxy hodd (τ : ℂ)

theorem lawS : Law jcoc (L5.rhoHom (p ^ 2)) (ThTH p hp2 x' y' hxy hodd) ModularGroup.S := by
  intro τ
  have hc : (((ModularGroup.S • τ : ℍ)) : ℂ) = -1 / (τ : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]
    simp [neg_div]
  have hj : jcoc.j ModularGroup.S τ = (τ : ℂ) ^ 2 := by
    simp [jcoc, ModularGroup.S]
  have hS : (ModularGroup.S : EulerP2G.SL2Z) = EulerP2G.sl2S := Subtype.ext rfl
  show ThT p hp2 x' y' hxy hodd _ = _
  rw [hc, hj]
  show _ = (τ : ℂ) ^ 2 • EulerP2G.rhoTot (p ^ 2) ModularGroup.S (ThT p hp2 x' y' hxy hodd (τ : ℂ))
  rw [hS, EulerP2G.rhoTot_S]
  exact ThT_S p hp2 x' y' hxy hodd τ.im_pos

theorem lawT : Law jcoc (L5.rhoHom (p ^ 2)) (ThTH p hp2 x' y' hxy hodd) ModularGroup.T := by
  intro τ
  have hc : (((ModularGroup.T • τ : ℍ)) : ℂ) = (τ : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
    simp [add_comm]
  have hj : jcoc.j ModularGroup.T τ = 1 := by
    simp [jcoc, ModularGroup.T]
  have hT : (ModularGroup.T : EulerP2G.SL2Z) = EulerP2G.sl2T := Subtype.ext rfl
  show ThT p hp2 x' y' hxy hodd _ = _
  rw [hc, hj, one_smul]
  show _ = EulerP2G.rhoTot (p ^ 2) ModularGroup.T (ThT p hp2 x' y' hxy hodd (τ : ℂ))
  rw [hT, EulerP2G.rhoTot_T]
  exact ThT_T p hp2 x' y' hxy hodd _

/-- **Full modular transformation law for the transported arithmetic theta vector**:
for every `γ ∈ SL₂(ℤ)` and `τ ∈ ℍ`,
`Θ(γτ) = (c τ + d)² · ρ_tot(γ) Θ(τ)`. -/
theorem ThT_law (γ : SL(2, ℤ)) (τ : ℍ) :
    ThT p hp2 x' y' hxy hodd ((γ • τ : ℍ) : ℂ) =
      ((((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ 2) •
        EulerP2G.rhoTot (p ^ 2) γ (ThT p hp2 x' y' hxy hodd (τ : ℂ)) :=
  law_all_SL2Z jcoc (L5.rhoHom (p ^ 2)) (ThTH p hp2 x' y' hxy hodd) jcoc_ne
    (lawS p hp2 x' y' hxy hodd) (lawT p hp2 x' y' hxy hodd) γ τ

end

#print axioms ThT_S
#print axioms ThT_T
#print axioms eBn_transport
#print axioms eT_transport
#print axioms lawS
#print axioms lawT
#print axioms ThT_law
