import Mathlib
/-!
# HurwitzSplit.lean — Worker A, lemma 4 (index-two lattice decomposition), coordinate model.
The Hurwitz order in the basis (1,i,j,k) is {x ∈ ℝ⁴ : all coordinates in ℤ, or all in ℤ + 1/2}.
This file proves the split of a sum over that set into two ℤ⁴-translates.  It is a statement about the
coordinate model only; the identification with the repo's `Section73b.QH` (Quaternion ℚ predicate) is a separate obligation.
-/
namespace EulerTheta

/-- Hurwitz lattice in coordinates. -/
def hurSet : Set (Fin 4 → ℝ) :=
  {x | (∀ i, ∃ n : ℤ, x i = n) ∨ (∀ i, ∃ n : ℤ, x i = n + 1 / 2)}

lemma int_ne_half (n m : ℤ) : (n : ℝ) ≠ m + 1 / 2 := by
  intro h
  have h2 : (2 * n : ℝ) = 2 * m + 1 := by linarith
  have h3 : (2 * n : ℤ) = 2 * m + 1 := by exact_mod_cast h2
  omega

lemma mem_int (n : Fin 4 → ℤ) : (fun i => (n i : ℝ)) ∈ hurSet := Or.inl fun i => ⟨n i, rfl⟩

lemma mem_half (n : Fin 4 → ℤ) : (fun i => (n i : ℝ) + 1 / 2) ∈ hurSet := Or.inr fun i => ⟨n i, rfl⟩

/-- Coordinates of the Hurwitz lattice: integer vectors ⊔ (integer vectors + (1/2,…,1/2)). -/
noncomputable def hurEquiv : ((Fin 4 → ℤ) ⊕ (Fin 4 → ℤ)) ≃ hurSet where
  toFun := fun s => Sum.elim (fun n => ⟨fun i => (n i : ℝ), mem_int n⟩) (fun n => ⟨fun i => (n i : ℝ) + 1 / 2, mem_half n⟩) s
  invFun := fun x => by
    classical
    exact if ∃ n : ℤ, x.1 0 = n then Sum.inl (fun i => ⌊x.1 i⌋) else Sum.inr (fun i => ⌊x.1 i⌋)
  left_inv := by
    intro s
    classical
    rcases s with n | n
    · simp only [Sum.elim_inl, Int.floor_intCast]
      rw [if_pos ⟨n 0, rfl⟩]
    · have hfl : ∀ i, ⌊(n i : ℝ) + 1 / 2⌋ = n i := by
        intro i
        rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr (by norm_num), add_zero]
      simp only [Sum.elim_inr, hfl]
      rw [if_neg]
      rintro ⟨m, hm⟩
      exact int_ne_half m (n 0) hm.symm
  right_inv := by
    intro x
    classical
    obtain ⟨x, hx⟩ := x
    rcases hx with h | h
    · have hfl : ∀ i, (⌊x i⌋ : ℝ) = x i := by
        intro i; obtain ⟨n, hn⟩ := h i; rw [hn, Int.floor_intCast]
      dsimp only
      rw [if_pos (h 0)]
      apply Subtype.ext; funext i; exact hfl i
    · have hfl : ∀ i, (⌊x i⌋ : ℝ) + 1 / 2 = x i := by
        intro i; obtain ⟨n, hn⟩ := h i
        rw [hn, Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr (by norm_num), add_zero]
      dsimp only
      rw [if_neg]
      · apply Subtype.ext; funext i; exact hfl i
      · rintro ⟨m, hm⟩
        obtain ⟨n, hn⟩ := h 0
        exact int_ne_half m n (hm.symm.trans hn)

/-- Two-translate decomposition of a sum over the Hurwitz lattice (summability on both translates assumed). -/
theorem tsum_hur (F : (Fin 4 → ℝ) → ℂ)
    (h1 : Summable fun n : Fin 4 → ℤ => F (fun i => (n i : ℝ)))
    (h2 : Summable fun n : Fin 4 → ℤ => F (fun i => (n i : ℝ) + 1 / 2)) :
    ∑' x : hurSet, F x = (∑' n : Fin 4 → ℤ, F (fun i => (n i : ℝ))) + ∑' n : Fin 4 → ℤ, F (fun i => (n i : ℝ) + 1 / 2) := by
  rw [← hurEquiv.tsum_eq, Summable.tsum_sum]
  · rfl
  · exact h1
  · exact h2

end EulerTheta
