import Mathlib
import HurwitzScale
import HurwitzShift
import HurwitzDisc
open Complex Real EulerTheta

noncomputable section

/-- **theta_neg**: `Θ_{-c} = Θ_c` (negation is a bijection of `O` preserving the norm). -/
theorem thetaL_neg (p : ℝ) (τ : ℂ) (c : Fin 4 → ℝ) :
    thetaL p τ (fun i => -c i) = thetaL p τ c := by
  let e : hurSet ≃ hurSet :=
    { toFun := fun x => ⟨-x.1, hurSet_neg x.2⟩
      invFun := fun x => ⟨-x.1, hurSet_neg x.2⟩
      left_inv := fun x => by apply Subtype.ext; simp
      right_inv := fun x => by apply Subtype.ext; simp }
  unfold thetaL
  rw [← e.tsum_eq]
  refine tsum_congr fun x => ?_
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [e, Equiv.coe_fn_mk, Pi.neg_apply]
  push_cast; ring

section
variable {p : ℕ}

lemma lam_coord_mem (hp : p ≠ 0) {k : Fin 4 → ℤ} (hk : k ∈ Lam p) :
    (fun i => (k i : ℝ) / (2 * (p : ℝ) ^ 2)) ∈ hurSet := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  obtain ⟨n, e, h⟩ := hk
  rcases Int.even_or_odd' e with ⟨j, rfl | rfl⟩
  · left
    intro i
    refine ⟨n i + j, ?_⟩
    show ((k i : ℤ) : ℝ) / (2 * (p : ℝ) ^ 2) = _
    rw [h i]; push_cast; field_simp
  · right
    intro i
    refine ⟨n i + j, ?_⟩
    show ((k i : ℤ) : ℝ) / (2 * (p : ℝ) ^ 2) = _
    rw [h i]; push_cast; field_simp; ring

lemma lam_coord_surj (hp : p ≠ 0) {x : Fin 4 → ℝ} (hx : x ∈ hurSet) :
    ∃ k ∈ Lam p, x = fun i => (k i : ℝ) / (2 * (p : ℝ) ^ 2) := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  rcases hx with h | h
  · choose a ha using h
    refine ⟨fun i => (p : ℤ) ^ 2 * (2 * a i), ⟨a, 0, fun i => by simp⟩, ?_⟩
    funext i; rw [ha i]; push_cast; field_simp
  · choose a ha using h
    refine ⟨fun i => (p : ℤ) ^ 2 * (2 * a i + 1), ⟨a, 1, fun i => rfl⟩, ?_⟩
    funext i; rw [ha i]; push_cast; field_simp

/-- `Lam p ≃ O` (k ↦ k/(2p²)) -/
def lamEquiv (hp : p ≠ 0) : Lam p ≃ hurSet :=
  Equiv.ofBijective
    (fun k => ⟨fun i => ((k.1 i : ℤ) : ℝ) / (2 * (p : ℝ) ^ 2), lam_coord_mem hp k.2⟩)
    ⟨by
      intro a b h
      have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
      apply Subtype.ext; funext i
      have := congrFun (congrArg Subtype.val h) i
      simp only at this
      have h2 : (a.1 i : ℝ) = b.1 i := by
        field_simp at this; exact this
      exact_mod_cast h2,
     by
      rintro ⟨x, hx⟩
      obtain ⟨k, hk, rfl⟩ := lam_coord_surj hp hx
      exact ⟨⟨k, hk⟩, rfl⟩⟩

/-- the class theta with integer representative `r` (doubled coordinates, physical `c = r/(2p)`) -/
def thetaR (p : ℕ) (τ : ℂ) (r : Fin 4 → ℤ) : ℂ :=
  thetaL (p : ℝ) τ (fun i => (r i : ℝ) / (2 * (p : ℝ)))

/-- **Coset theta as a sum over `Lam p`**: `Θ_r(τ) = ∑_{k ∈ Lam p} e(τ|k+r|²/(4p²))`. -/
theorem thetaR_eq_lam (hp : p ≠ 0) (τ : ℂ) (r : Fin 4 → ℤ) :
    thetaR p τ r = ∑' k : Lam p, cexp (2 * π * I * (τ * (∑ i, (((k.1 i + r i : ℤ)) : ℂ) ^ 2) /
      (4 * (p : ℂ) ^ 2))) := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  have key : ∀ (P a b : ℂ), P ≠ 0 →
      (P * (a / (2 * P ^ 2)) + b / (2 * P)) ^ 2 = (a + b) ^ 2 / (4 * P ^ 2) := by
    intro P a b hP
    have h : P * P⁻¹ = 1 := mul_inv_cancel₀ hP
    linear_combination (a * P⁻¹ / 2 * ((P * (a / (2 * P ^ 2)) + b / (2 * P)) + (a + b) / (2 * P))) * h
  unfold thetaR thetaL
  rw [← (lamEquiv hp).tsum_eq]
  refine tsum_congr fun k => ?_
  congr 1
  have : ∑ i, ((((p : ℝ) * ((lamEquiv hp k).1 i) + (r i : ℝ) / (2 * (p : ℝ)) : ℝ)) : ℂ) ^ 2 =
      (∑ i, (((k.1 i + r i : ℤ)) : ℂ) ^ 2) / (4 * (p : ℂ) ^ 2) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e2 : (lamEquiv hp k).1 i = ((k.1 i : ℤ) : ℝ) / (2 * (p : ℝ) ^ 2) := by
      first
        | rfl
        | simp only [lamEquiv, Equiv.ofBijective_apply]
    rw [e2]
    have hk := key (p : ℂ) ((k.1 i : ℤ) : ℂ) ((r i : ℤ) : ℂ) hpc
    push_cast
    first
      | linear_combination hk
      | (field_simp; ring; done)
  rw [this]; ring

lemma phase_int {k r : Fin 4 → ℤ} (hk : k ∈ Lam p) (hr : r ∈ Sh) :
    ∃ z : ℤ, ∑ i, k i * r i = 2 * (p : ℤ) ^ 2 * z := by
  obtain ⟨n, e, h⟩ := hk
  obtain ⟨t, ht⟩ := (show Even (∑ i, r i) from hr)
  refine ⟨∑ i, n i * r i + e * t, ?_⟩
  have : ∑ i, k i * r i = (p : ℤ) ^ 2 * (2 * ∑ i, n i * r i + e * ∑ i, r i) := by
    simp only [Fin.sum_univ_four, h]; ring
  rw [this, ht]; ring

/-- shifting the integer representative by `Lam p` leaves `Θ` unchanged -/
theorem thetaR_shift (hp : p ≠ 0) (τ : ℂ) (r : Fin 4 → ℤ) {k : Fin 4 → ℤ} (hk : k ∈ Lam p) :
    thetaR p τ (r + k) = thetaR p τ r := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have := thetaL_shift (p : ℝ) τ (fun i => (r i : ℝ) / (2 * (p : ℝ)))
    (fun i => (k i : ℝ) / (2 * (p : ℝ) ^ 2)) (lam_coord_mem hp hk)
  unfold thetaR
  rw [← this]
  congr 1
  funext i
  simp only [Pi.add_apply]
  push_cast
  field_simp

/-- `Θ_{-r} = Θ_r` at the level of integer representatives -/
theorem thetaR_neg (τ : ℂ) (r : Fin 4 → ℤ) : thetaR p τ (-r) = thetaR p τ r := by
  unfold thetaR
  rw [← thetaL_neg]
  congr 1
  funext i
  simp [neg_div]

end

#print axioms thetaL_neg
#print axioms lamEquiv
#print axioms thetaR_eq_lam
#print axioms phase_int
#print axioms thetaR_shift
#print axioms thetaR_neg
