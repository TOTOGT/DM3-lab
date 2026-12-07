import Mathlib
import HurwitzL8b
import HurwitzL7f
open Section71d EulerP2 Complex Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

noncomputable section

namespace L8d

theorem one_mem_strictPeriods_Gamma0 (N : ℕ) :
    (1 : ℝ) ∈ (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (Gamma0 N)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  rw [Subgroup.mem_map]
  refine ⟨ModularGroup.T, ?_, ?_⟩
  · rw [Gamma0_mem]; simp [ModularGroup.T]
  · refine Units.ext (Matrix.ext fun i j => ?_)
    have key : ((Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T :
          Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j
        = (((↑ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ℝ) := by
      first
        | rfl
        | (rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]; rfl)
        | simp only [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
            RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, algebraMap_int_eq]
        | simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe]
        | simp [Matrix.SpecialLinearGroup.mapGL]
    rw [key]
    fin_cases i <;> fin_cases j <;> first
      | simp [ModularGroup.coe_T]
      | norm_num [ModularGroup.coe_T]
      | simp [ModularGroup.T]


section coeff
variable (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (xsp ysp : ZMod p) (hxyp : xsp ^ 2 + ysp ^ 2 = -1)

/-- **L8d.** the actual Mathlib `qExpansion 1` coefficient of the constructed cusp form is `θ_{f,h}(n)` -/
theorem qExpansion_coeff_cuspForm
    (fe : SectionA4m2.EY p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp)
    (h : SectionA2.PGL2 p) (h1 h2) (n : ℕ) :
    (qExpansion 1 (L7f.cuspForm p hp2 xsp ysp hxyp fe h h1 h2)).coeff n =
      EDd8.theta p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp fe.ofLp h n := by
  symm
  refine ModularFormClass.qExpansion_coeff_unique (F := CuspForm _ 2)
    (f := L7f.cuspForm p hp2 xsp ysp hxyp fe h h1 h2) (c := fun m =>
      EDd8.theta p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp fe.ofLp h m)
    one_pos (one_mem_strictPeriods_Gamma0 (2 * p ^ 2)) ?_ n
  intro τ
  have hs := L8b.hasSum_Fsc p hp2 xsp ysp hxyp (τ := (τ : ℂ)) τ.im_pos fe.ofLp h
  rw [L7f.cuspForm_coe]
  convert hs using 2 with m
  rw [smul_eq_mul]
  congr 1
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

end coeff

end L8d
end

#print axioms L8d.one_mem_strictPeriods_Gamma0
#print axioms L8d.qExpansion_coeff_cuspForm
