import Mathlib
import HurwitzSplit
import HurwitzScale
open Complex Real EulerTheta

noncomputable section

theorem hurSet_add {x y : Fin 4 → ℝ} (hx : x ∈ hurSet) (hy : y ∈ hurSet) : x + y ∈ hurSet := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · left; intro i; obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i
    exact ⟨a + b, by simp [ha, hb]⟩
  · right; intro i; obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i
    exact ⟨a + b, by simp [ha, hb]; ring⟩
  · right; intro i; obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i
    exact ⟨a + b, by simp [ha, hb]; ring⟩
  · left; intro i; obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i
    exact ⟨a + b + 1, by simp [ha, hb]; ring⟩

theorem hurSet_neg {x : Fin 4 → ℝ} (hx : x ∈ hurSet) : -x ∈ hurSet := by
  rcases hx with hx | hx
  · left; intro i; obtain ⟨a, ha⟩ := hx i; exact ⟨-a, by simp [ha]⟩
  · right; intro i; obtain ⟨a, ha⟩ := hx i; exact ⟨-a - 1, by simp [ha]; ring⟩

/-- translation by an element of `O` is a bijection of `O` -/
def hurShift (y₀ : Fin 4 → ℝ) (h : y₀ ∈ hurSet) : hurSet ≃ hurSet where
  toFun x := ⟨x.1 + y₀, hurSet_add x.2 h⟩
  invFun x := ⟨x.1 - y₀, by rw [sub_eq_add_neg]; exact hurSet_add x.2 (hurSet_neg h)⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp

/-- **Shifting the coset representative by an element of `L = pO` does not change `Θ_c`.** -/
theorem thetaL_shift (p : ℝ) (τ : ℂ) (c : Fin 4 → ℝ) (y₀ : Fin 4 → ℝ) (h : y₀ ∈ hurSet) :
    thetaL p τ (fun i => c i + p * y₀ i) = thetaL p τ c := by
  have := (hurShift y₀ h).tsum_eq
    (fun x : hurSet => cexp (2 * π * I * τ * ∑ i, (((p * x.1 i + c i : ℝ)) : ℂ) ^ 2))
  unfold thetaL
  rw [← this]
  refine tsum_congr fun x => ?_
  have e : ∀ i, p * x.1 i + (c i + p * y₀ i) = p * (hurShift y₀ h x).1 i + c i := by
    intro i; simp [hurShift]; ring
  simp_rw [e]
#print axioms hurSet_add
#print axioms thetaL_shift
