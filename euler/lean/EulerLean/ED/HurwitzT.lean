import Mathlib
import HurwitzSplit
import HurwitzTheta
import HurwitzScale
import HurwitzDual
open Complex Real EulerTheta

noncomputable section

/-- every element of the Hurwitz lattice has integral squared norm -/
theorem hur_normsq_int (y : Fin 4 → ℝ) (hy : y ∈ hurSet) : ∃ k : ℤ, ∑ i, y i ^ 2 = k := by
  rcases hy with h | h
  · choose n hn using h
    exact ⟨∑ i, n i ^ 2, by push_cast; exact Finset.sum_congr rfl fun i _ => by rw [hn i]⟩
  · choose n hn using h
    refine ⟨∑ i, (n i ^ 2 + n i) + 1, ?_⟩
    have : ∑ i : Fin 4, ((n i : ℝ) + 1 / 2) ^ 2 = ∑ i : Fin 4, ((n i : ℝ) ^ 2 + n i) + 1 := by
      simp only [Fin.sum_univ_four]; ring
    push_cast
    calc ∑ i, y i ^ 2 = ∑ i : Fin 4, ((n i : ℝ) + 1 / 2) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [hn i]
      _ = _ := by rw [this]

/-- For `x = p·y + c` with `y ∈ O`, `p ∈ ℕ`, `c ∈ L#`: `|x|² ≡ |c|² (mod ℤ)`. -/
theorem normsq_mod (p : ℕ) (hp : (p : ℝ) ≠ 0) (c : Fin 4 → ℝ) (hc : c ∈ dualB (Lset (p : ℝ)))
    (y : Fin 4 → ℝ) (hy : y ∈ hurSet) :
    ∃ k : ℤ, ∑ i, ((p : ℝ) * y i + c i) ^ 2 = ∑ i, c i ^ 2 + k := by
  obtain ⟨k1, hk1⟩ := hur_normsq_int y hy
  obtain ⟨k2, hk2⟩ := hc (fun i => (p : ℝ) * y i) ⟨y, hy, fun i => rfl⟩
  refine ⟨(p : ℤ) ^ 2 * k1 + k2, ?_⟩
  have e1 : ∑ i, ((p : ℝ) * y i + c i) ^ 2 =
      (p : ℝ) ^ 2 * ∑ i, y i ^ 2 + 2 * ∑ i, ((p : ℝ) * y i) * c i + ∑ i, c i ^ 2 := by
    simp only [Fin.sum_univ_four]; ring
  rw [e1, hk1, hk2]; push_cast; ring

/-- **T-law** for the shifted scaled theta: `Θ_{pO,c}(τ+1) = e(|c|²) Θ_{pO,c}(τ)` for `c ∈ L#`. -/
theorem thetaL_T (p : ℕ) (hp : (p : ℝ) ≠ 0) (τ : ℂ) (c : Fin 4 → ℝ)
    (hc : c ∈ dualB (Lset (p : ℝ))) :
    thetaL (p : ℝ) (τ + 1) c = cexp (2 * π * I * ∑ i, ((c i : ℝ) : ℂ) ^ 2) * thetaL (p : ℝ) τ c := by
  unfold thetaL
  rw [← tsum_mul_left]
  refine tsum_congr fun x => ?_
  obtain ⟨k, hk⟩ := normsq_mod p hp c hc x.1 x.2
  have hk' : ∑ i, (((p : ℝ) * x.1 i + c i : ℝ) : ℂ) ^ 2 = ∑ i, ((c i : ℝ) : ℂ) ^ 2 + (k : ℂ) := by
    have := congrArg (fun r : ℝ => (r : ℂ)) hk
    simpa using this
  have hI : cexp (2 * π * I * (k : ℂ)) = 1 := by
    rw [mul_comm (2 * (π : ℂ) * I)]; exact Complex.exp_int_mul_two_pi_mul_I k
  have hexp : cexp (2 * π * I * ∑ i, (((p : ℝ) * x.1 i + c i : ℝ) : ℂ) ^ 2) =
      cexp (2 * π * I * ∑ i, ((c i : ℝ) : ℂ) ^ 2) := by
    rw [hk', mul_add, Complex.exp_add, hI, mul_one]
  rw [show 2 * (π : ℂ) * I * (τ + 1) * ∑ i, (((p : ℝ) * x.1 i + c i : ℝ) : ℂ) ^ 2 =
      2 * π * I * τ * ∑ i, (((p : ℝ) * x.1 i + c i : ℝ) : ℂ) ^ 2 +
      2 * π * I * ∑ i, (((p : ℝ) * x.1 i + c i : ℝ) : ℂ) ^ 2 by ring,
    Complex.exp_add, hexp, mul_comm]
#print axioms thetaL_T
#print axioms hur_normsq_int
#print axioms normsq_mod
