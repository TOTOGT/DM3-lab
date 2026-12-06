import Mathlib
import HurwitzL8e
open Section71d EulerP2 Complex Real UpperHalfPlane CongruenceSubgroup SectionA4l SectionA4m2
open scoped MatrixGroups

noncomputable section

namespace L8g
open Classical

/-- **The explicit external hypothesis (single-prime Ramanujan–Petersson, weight 2, level `Γ₀(N)`).**
For a weight-2 cusp form `G` on `Γ₀(N)` normalized by `a₁ = 1` that satisfies the `T_ℓ` eigen-recurrence
at one prime `ℓ ∤ N` with eigenvalue `c`, the coefficient bound `‖a_ℓ‖ ≤ 2√ℓ` holds.
Stated for Mathlib's `qExpansion 1`; no Axiom import. -/
def SinglePrimeRP : Prop :=
  ∀ (N : ℕ) (G : CuspForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (Gamma0 N)) 2)
    (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ N → (qExpansion 1 G).coeff 1 = 1 →
    ∀ c : ℂ, L8e.HeckeAt (fun n => (qExpansion 1 G).coeff n) ℓ 2 c →
      ‖(qExpansion 1 G).coeff ℓ‖ ≤ 2 * Real.sqrt ℓ

/-- **L8g.** The internal reduction: single-prime RP ⇒ the quaternionic eigenvalue bound, with the exact
binder structure and conclusion of `EDd6.RPEigenAll` (kept here as a closed statement so that it can be
used without importing the downstream chain). -/
theorem rpEigenAll_of_singlePrime (hRP : SinglePrimeRP) :
    ∀ (p : ℕ) [Fact p.Prime] (_hp3 : p % 4 = 3) (_hp4 : 3 < p) (h2 : (2 : ZMod p) ≠ 0)
      (xs ys : ZMod p) (hxy : xs ^ 2 + ys ^ 2 = -1) (l : ℕ), l.Prime → Adm p l →
      ∀ (μ : ℝ) (f : EY p h2 xs ys hxy), f ≠ 0 →
        inner ℂ (oneY p h2 xs ys hxy) f = 0 → inner ℂ (chiE p h2 xs ys hxy) f = 0 →
        Tl p h2 xs ys hxy l f = (μ : ℂ) • f → |μ| ≤ 2 * Real.sqrt l := by
  intro p _ _hp3 hp4 h2 xs ys hxy l hl hAdm μ f hf0 h1 h2' hT
  have hp2 : p ≠ 2 := by omega
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨hodd, hpl⟩ := hAdm
  have h2l : (2 : ZMod l) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod l) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 this
    subst this
    exact absurd hodd (by decide)
  obtain ⟨xsl, ysl, hxyl⟩ := ZMod.sq_add_sq l (-1)
  have hfn : ∀ y, SectionA4g.Tn p h2 xs ys hxy l hpl f.ofLp y = μ * f.ofLp y := by
    intro y
    have := congrArg (fun g : EY p h2 xs ys hxy => g.ofLp y) hT
    simp only [Tl_apply p h2 xs ys hxy l ⟨hodd, hpl⟩ f y] at this
    simpa using this
  have h2p' := EulerP2.two_ne_zero_of_ne p hp2
  have hirrel : h2p' = h2 := rfl
  obtain ⟨G, hG0, hG1, hGH, hGl⟩ := L8e.normalized_eigenform p hp2 xs ys hxy f h1 h2' hf0 l h2l xsl ysl
    hxyl hpl (μ : ℂ) hfn
  have hnd : ¬ l ∣ 2 * p ^ 2 := by
    intro hd
    rcases (Nat.Prime.dvd_mul hl).1 hd with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 h
      subst this
      exact absurd hodd (by decide)
    · have := (Nat.prime_dvd_prime_iff_eq hl (Fact.out : p.Prime)).1 (hl.dvd_of_dvd_pow h)
      exact hpl (this ▸ dvd_refl _)
  have := hRP (2 * p ^ 2) G l hl hnd hG1 (μ : ℂ) hGH
  rw [hGl] at this
  simpa using this

end L8g
end

#print axioms L8g.rpEigenAll_of_singlePrime
