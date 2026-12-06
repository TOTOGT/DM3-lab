import Mathlib
import RamanujanPetersson.Gamma0.Assembly.Main

/-!
# L9b: single-prime Ramanujan–Petersson for weight 2, built on Axiom's library theorem

Imports Axiom's `RamanujanPetersson` at commit dd91d581966c5c49e9b1221afe2530e326718dba
(Lean 4.35.0, Mathlib 56a00585).  No axioms, no `sorry`.  Level raising uses the library's own
`exists_restrict` (coefficients preserved).  Only ONE Hecke prime `ℓ` is assumed an eigen-prime.
-/

namespace RPCert

open CongruenceSubgroup RamanujanPeterssonGeneral UpperHalfPlane

/-- The all-level single-prime bound (the body of `norm_coeff_le`, with the all-primes eigen
hypothesis replaced by eigen-behaviour at the one prime `p` only). -/
theorem norm_coeff_le_single (N : ℕ) [NeZero N] (k : ℤ) (hk : 2 ≤ k)
    (f : CuspForm (Gamma0 N) k) (h₁ : coeff f 1 = 1)
    (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N) (c : ℂ) (hc : IsHeckeEigenformAt f p c) :
    ‖coeff f p‖ ≤ 2 * (p : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hf0 : f ≠ 0 := ne_zero_of_coeff_one f h₁
  have hke : Even k := even_of_ne_zero f hf0
  obtain ⟨ℓ, hℓ5, hℓp, hℓprime, hℓ57⟩ : ∃ ℓ : ℕ, 5 ≤ ℓ ∧ ℓ ≠ p ∧ ℓ.Prime ∧ (ℓ = 5 ∨ ℓ = 7) := by
    by_cases h5 : p = 5
    · exact ⟨7, by norm_num, by omega, by decide, Or.inr rfl⟩
    · exact ⟨5, le_rfl, fun h => h5 h.symm, Nat.prime_five, Or.inl rfl⟩
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  haveI : NeZero (N * ℓ) := ⟨by have := hℓprime.pos; positivity⟩
  obtain ⟨g, hg⟩ := exists_restrict (M := N * ℓ) (Dvd.intro _ rfl) f
  have hpℓ : ¬ p ∣ ℓ := fun h =>
    hℓp ((Nat.prime_dvd_prime_iff_eq hp hℓprime).mp h).symm
  have hpN' : ¬ p ∣ N * ℓ := fun h => by
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact hpN h
    · exact hpℓ h
  have h5 : 5 ≤ N * ℓ := by nlinarith
  have hg1 : coeff g 1 = 1 := by rw [hg]; exact h₁
  have hgc : IsHeckeEigenformAt g p c := by
    intro n
    simp only [hg]
    exact hc n
  have := norm_coeff_le_of_five_le (N * ℓ) h5
    (by rcases hℓ57 with rfl | rfl <;> simp) k hk hke p hpN' g hg1 c hgc
  rw [hg] at this
  exact this

/-- weight 2: the radius is exactly `√ℓ`, and the eigen hypothesis is stated at one prime `ℓ ∤ N`. -/
theorem singlePrimeRP_weight2 (N : ℕ) (G : CuspForm (Gamma0 N) 2) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓN : ¬ ℓ ∣ N) (h₁ : coeff G 1 = 1) (c : ℂ)
    (hc : ∀ n : ℕ, coeff G (ℓ * n) + (if ℓ ∣ n then (ℓ : ℂ) ^ ((2 : ℤ) - 1) * coeff G (n / ℓ) else 0)
      = c * coeff G n) :
    ‖coeff G ℓ‖ ≤ 2 * Real.sqrt ℓ := by
  have hN : N ≠ 0 := by
    rintro rfl
    exact hℓN (dvd_zero _)
  haveI : NeZero N := ⟨hN⟩
  have := norm_coeff_le_single N 2 le_rfl G h₁ ℓ hℓ hℓN c hc
  have e : (ℓ : ℝ) ^ ((((2 : ℤ) : ℝ) - 1) / 2) = Real.sqrt ℓ := by
    rw [Real.sqrt_eq_rpow]; norm_num
  rw [e] at this
  exact this

/-- The exact statement `L8g.SinglePrimeRP` (ported to the 4.35 names): `Γ₀(N)` is the image of
`Gamma0 N` in `GL₂(ℝ)` under `mapGL`, coefficients are Mathlib's `qExpansion 1`. -/
def SinglePrimeRP : Prop :=
  ∀ (N : ℕ) (G : CuspForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (Gamma0 N)) 2)
    (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ N → (qExpansion 1 G).coeff 1 = 1 →
    ∀ c : ℂ, (∀ n : ℕ, (qExpansion 1 G).coeff (ℓ * n) +
        (if ℓ ∣ n then (ℓ : ℂ) ^ ((2 : ℤ) - 1) * (qExpansion 1 G).coeff (n / ℓ) else 0)
        = c * (qExpansion 1 G).coeff n) →
      ‖(qExpansion 1 G).coeff ℓ‖ ≤ 2 * Real.sqrt ℓ

theorem singlePrimeRP_certified : SinglePrimeRP :=
  fun N G ℓ hℓ hℓN h₁ c hc => singlePrimeRP_weight2 N G ℓ hℓ hℓN h₁ c hc

end RPCert
