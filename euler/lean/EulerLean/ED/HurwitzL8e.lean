import Mathlib
import HurwitzL8d
import EDd9
open Section71d EulerP2 Complex Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

noncomputable section

namespace L8e
open Classical

/-- the Axiom-shaped single-prime Hecke eigen-recurrence for a coefficient sequence (weight `k`) -/
def HeckeAt (a : ℕ → ℂ) (ℓ : ℕ) (k : ℤ) (c : ℂ) : Prop :=
  ∀ n : ℕ, a (ℓ * n) + (if ℓ ∣ n then (ℓ : ℂ) ^ (k - 1) * a (n / ℓ) else 0) = c * a n

section theta
variable (p : ℕ) [Fact p.Prime] (h2p : (2 : ZMod p) ≠ 0) (xsp ysp : ZMod p)
  (hxyp : xsp ^ 2 + ysp ^ 2 = -1)

theorem theta_smul (c : ℂ) (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p) (n : ℕ) :
    EDd8.theta p h2p xsp ysp hxyp (c • f) h n = c * EDd8.theta p h2p xsp ysp hxyp f h n := by
  unfold EDd8.theta
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold EDd8.wt EDd8.Wt
  split_ifs <;> simp

theorem theta_zero (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p) :
    EDd8.theta p h2p xsp ysp hxyp f h 0 = 0 := by
  unfold EDd8.theta
  refine Finset.sum_eq_zero fun x hx => ?_
  have hxH : x ∈ Section75a.Hn 0 := (Section77a.Hn_finite 0).mem_toFinset.1 hx
  have h0 : x = 0 := by
    have := hxH.2
    simpa using this
  rw [h0]
  exact EDd8.wt_zero p h2p xsp ysp hxyp f h

/-- **L8f (function level).** an eigenfunction of `T_ℓ` gives the single-prime coefficient recurrence
for `θ_{f,h}`, including `n = 0` and `ℓ ∣ n`. -/
theorem theta_heckeAt (l : ℕ) [Fact l.Prime] (h2l : (2 : ZMod l) ≠ 0) (xsl ysl : ZMod l)
    (hxyl : xsl ^ 2 + ysl ^ 2 = -1) (hpl : ¬ p ∣ l) (μ : ℂ)
    (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p)
    (hf : ∀ y, SectionA4g.Tn p h2p xsp ysp hxyp l hpl f y = μ * f y) :
    HeckeAt (fun n => EDd8.theta p h2p xsp ysp hxyp f h n) l 2 μ := by
  intro n
  have hTf : SectionA4g.Tn p h2p xsp ysp hxyp l hpl f = μ • f := funext fun y => hf y
  have := EDd9.theta_Tn_rel_all p h2p xsp ysp hxyp l h2l xsl ysl hxyl hpl n f h
  rw [hTf, theta_smul] at this
  rw [this]
  by_cases hd : l ∣ n
  · simp [hd]
  · simp [hd]

end theta


section normalized
variable (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (xsp ysp : ZMod p) (hxyp : xsp ^ 2 + ysp ^ 2 = -1)

/-- an eigenvector `≠ 0` is nonzero at some coset -/
theorem exists_h_ne_zero (fe : SectionA4m2.EY p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp)
    (hfe : fe ≠ 0) :
    ∃ h : SectionA2.PGL2 p, fe.ofLp ⟦h⟧ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hfe
  have : fe.ofLp = 0 := by
    funext y
    obtain ⟨h, rfl⟩ := Quotient.exists_rep y
    exact hcon h
  exact (WithLp.ofLp_injective 2) (by simpa using this)

/-- **L8e + L8f.** the normalized weight-two cusp form: `a₀ = 0`, `a₁ = 1`, single-prime Hecke
recurrence with the quaternionic eigenvalue `μ`, and `a_ℓ = μ`. -/
theorem normalized_eigenform
    (fe : SectionA4m2.EY p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp)
    (h1 : inner ℂ (SectionA4m2.oneY p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp) fe = 0)
    (h2 : inner ℂ (SectionA4m2.chiE p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp) fe = 0)
    (hfe : fe ≠ 0)
    (l : ℕ) [Fact l.Prime] (h2l : (2 : ZMod l) ≠ 0) (xsl ysl : ZMod l)
    (hxyl : xsl ^ 2 + ysl ^ 2 = -1) (hpl : ¬ p ∣ l) (μ : ℂ)
    (hf : ∀ y, SectionA4g.Tn p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp l hpl fe.ofLp y =
      μ * fe.ofLp y) :
    ∃ G : CuspForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (Gamma0 (2 * p ^ 2))) 2,
      (qExpansion 1 G).coeff 0 = 0 ∧ (qExpansion 1 G).coeff 1 = 1 ∧
      HeckeAt (fun n => (qExpansion 1 G).coeff n) l 2 μ ∧ (qExpansion 1 G).coeff l = μ := by
  have h2p := EulerP2.two_ne_zero_of_ne p hp2
  obtain ⟨h, hh⟩ := exists_h_ne_zero p hp2 xsp ysp hxyp fe hfe
  set F := L7f.cuspForm p hp2 xsp ysp hxyp fe h h1 h2 with hF
  have hA1 : EDd8.theta p h2p xsp ysp hxyp fe.ofLp h 1 ≠ 0 := by
    rw [EDd8.theta_one]
    exact mul_ne_zero (by norm_num) hh
  set A := EDd8.theta p h2p xsp ysp hxyp fe.ofLp h 1 with hA
  have hc : ∀ n, (qExpansion 1 (⇑(A⁻¹ • F))).coeff n =
      A⁻¹ * EDd8.theta p h2p xsp ysp hxyp fe.ofLp h n := by
    intro n
    have e1 : qExpansion 1 (⇑(A⁻¹ • F)) = A⁻¹ • qExpansion 1 ⇑F :=
      ModularForm.qExpansion_smul one_pos (L8d.one_mem_strictPeriods_Gamma0 (2 * p ^ 2)) A⁻¹ F
    rw [e1, PowerSeries.coeff_smul, L8d.qExpansion_coeff_cuspForm p hp2 xsp ysp hxyp fe h h1 h2 n]
    rfl
  refine ⟨A⁻¹ • F, ?_, ?_, ?_, ?_⟩
  · rw [hc, theta_zero]; simp
  · rw [hc, ← hA]; exact inv_mul_cancel₀ hA1
  · intro n
    simp only [hc]
    have hr := theta_heckeAt p h2p xsp ysp hxyp l h2l xsl ysl hxyl hpl μ fe.ofLp h hf n
    simp only at hr
    have hl1 : (l : ℂ) ^ ((2 : ℤ) - 1) = (l : ℂ) := by norm_num
    by_cases hd : l ∣ n
    · simp only [hd, if_true, hl1] at hr ⊢
      linear_combination A⁻¹ * hr
    · simp only [hd, if_false] at hr ⊢
      linear_combination A⁻¹ * hr
  · rw [hc]
    have hr := theta_heckeAt p h2p xsp ysp hxyp l h2l xsl ysl hxyl hpl μ fe.ofLp h hf 1
    have hnd : ¬ l ∣ 1 := fun hd => (Fact.out : l.Prime).one_lt.ne' (Nat.dvd_one.1 hd)
    simp only [hnd, if_false, mul_one, add_zero] at hr
    rw [hr, ← hA]
    field_simp

end normalized

end L8e
end

#print axioms L8e.theta_smul
#print axioms L8e.theta_zero
#print axioms L8e.theta_heckeAt
#print axioms L8e.exists_h_ne_zero
#print axioms L8e.normalized_eigenform
