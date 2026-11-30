import Mathlib

/-!
# LCE_Coeff.lean : LC7 (finite algebraic part only), scratch, UNREVIEWED, cloud-compiled only.

The two purely algebraic coefficient identities behind the paper's §2 and §1:
  (a) binomial resummation:  Σ_j C(m,j) d^j/(j+1)! · (-1)^{j+1}(j+1)!/u^{j+2} = -(1-d/u)^m / u²
      (this turns  g^{(j+1)}(A) = (-1)^{j+1}(j+1)! Σ_ρ m_ρ/(A-ρ)^{j+2}  into  -d² Σ_ρ m_ρ w_ρ^{n-1}/(A-ρ)²),
  (b) Laguerre normalisation:  (1/(m+1)) L^{(1)}_m(x) = Σ_j C(m,j)(-x)^j/(j+1)!.
NOT proved here: the Hadamard factorisation, the expression of g^{(k)}(A) through zeros, any convergence statement,
or the automorphic input.  Those are LC7-analytic / LC8 and remain open.
-/

namespace LCE

theorem binom_resum (m : ℕ) (d u : ℂ) (hu : u ≠ 0) :
    ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℂ) * d ^ j / ((j + 1).factorial : ℂ)) *
        ((-1) ^ (j + 1) * ((j + 1).factorial : ℂ) / u ^ (j + 2)) = -(1 - d / u) ^ m / u ^ 2 := by
  have h : ∀ j ∈ Finset.range (m + 1), ((m.choose j : ℂ) * d ^ j / ((j + 1).factorial : ℂ)) *
        ((-1) ^ (j + 1) * ((j + 1).factorial : ℂ) / u ^ (j + 2)) =
      -(1 / u ^ 2) * ((-d / u) ^ j * 1 ^ (m - j) * (m.choose j : ℂ)) := by
    intro j _
    have hf : ((j + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    rw [div_pow, neg_pow d j, one_pow]
    field_simp
    ring
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, ← add_pow]
  have : (-d / u + 1) = (1 - d / u) := by ring
  rw [this]
  field_simp

/-- generalised Laguerre polynomial `L^{(1)}_m(x) = Σ_{j=0}^m C(m+1, j+1) (-x)^j / j!` -/
noncomputable def laguerre1 (m : ℕ) (x : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (m + 1), ((m + 1).choose (j + 1) : ℂ) * (-x) ^ j / (j.factorial : ℂ)

theorem laguerre1_div (m : ℕ) (x : ℂ) :
    laguerre1 m x / ((m : ℂ) + 1) =
      ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℂ) * (-x) ^ j / ((j + 1).factorial : ℂ)) := by
  unfold laguerre1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have h := Nat.add_one_mul_choose_eq m j
  have h' : ((m : ℂ) + 1) * (m.choose j : ℂ) = ((m + 1).choose (j + 1) : ℂ) * ((j : ℂ) + 1) := by
    exact_mod_cast h
  have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hj : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have hf : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  linear_combination (-(-x) ^ j) * h'

end LCE

#print axioms LCE.binom_resum
#print axioms LCE.laguerre1_div
