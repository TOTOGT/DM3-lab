import Mathlib
open Finset

noncomputable section

/-- `Sh = 2·O#`: integer vectors of even coordinate sum, as an additive subgroup of ℤ⁴. -/
def Sh : AddSubgroup (Fin 4 → ℤ) where
  carrier := {m | Even (∑ i, m i)}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Pi.add_apply, Finset.sum_add_distrib] at *
    exact ha.add hb
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, Pi.neg_apply, Finset.sum_neg_distrib] at *
    exact ha.neg

/-- `Lam p = 2p²·O` in the coordinates `y = m/2`: `kᵢ = p²(2nᵢ + e)` for one integer `e`
(all `kᵢ ≡ 0` or all `kᵢ ≡ p² (mod 2p²)`). -/
def Lam (p : ℕ) : AddSubgroup (Fin 4 → ℤ) where
  carrier := {k | ∃ (n : Fin 4 → ℤ) (e : ℤ), ∀ i, k i = (p : ℤ) ^ 2 * (2 * n i + e)}
  zero_mem' := ⟨0, 0, fun i => by simp⟩
  add_mem' := by
    rintro a b ⟨n, e, h⟩ ⟨n', e', h'⟩
    exact ⟨n + n', e + e', fun i => by simp [h i, h' i]; ring⟩
  neg_mem' := by
    rintro a ⟨n, e, h⟩
    exact ⟨-n, -e, fun i => by simp [h i]; ring⟩

theorem Lam_le_Sh (p : ℕ) : Lam p ≤ Sh := by
  rintro k ⟨n, e, h⟩
  show Even (∑ i, k i)
  have : ∑ i, k i = (p : ℤ) ^ 2 * (2 * ∑ i, n i + 4 * e) := by
    simp only [h, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Finset.sum_const]
  rw [this]
  exact ⟨(p : ℤ) ^ 2 * (∑ i, n i + 2 * e), by ring⟩

/-- the quadratic form `q = nrd(y)/p²` for `y = m/2`:  `q(m) = |m|²/(4p²)` -/
def qm (p : ℕ) (m : Fin 4 → ℤ) : ℚ := ((∑ i, (m i) ^ 2 : ℤ) : ℚ) / (4 * (p : ℚ) ^ 2)

/-- **q is well defined mod ℤ on `Sh / Lam p`.** -/
theorem qm_inv {p : ℕ} (hp : p ≠ 0) {m k : Fin 4 → ℤ} (hm : m ∈ Sh) (hk : k ∈ Lam p) :
    ∃ z : ℤ, qm p (m + k) = qm p m + z := by
  obtain ⟨n, e, h⟩ := hk
  obtain ⟨s, hs⟩ : ∃ s : ℤ, ∑ i, m i = 2 * s := by
    obtain ⟨t, ht⟩ := hm; exact ⟨t, by simpa [two_mul] using ht⟩
  refine ⟨∑ i, m i * n i + s * e + (p : ℤ) ^ 2 * (∑ i, n i ^ 2 + e * ∑ i, n i + e ^ 2), ?_⟩
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have key : ∑ i, (m + k) i ^ 2 = ∑ i, m i ^ 2 + 4 * (p : ℤ) ^ 2 *
      (∑ i, m i * n i + s * e + (p : ℤ) ^ 2 * (∑ i, n i ^ 2 + e * ∑ i, n i + e ^ 2)) := by
    simp only [Pi.add_apply, h]
    simp only [Fin.sum_univ_four] at hs ⊢
    linear_combination (2 * (p : ℤ) ^ 2 * e) * hs
  unfold qm
  rw [key]
  push_cast
  field_simp

lemma sq_sum_even {m : Fin 4 → ℤ} (hm : m ∈ Sh) : ∃ t : ℤ, ∑ i, m i ^ 2 = 2 * t := by
  obtain ⟨s, hs⟩ : ∃ s : ℤ, ∑ i, m i = 2 * s := by
    obtain ⟨t, ht⟩ := hm; exact ⟨t, by simpa [two_mul] using ht⟩
  have : ∀ x : ℤ, ∃ y : ℤ, x ^ 2 = x + 2 * y := fun x => ⟨(x ^ 2 - x) / 2, by
    have : 2 ∣ x ^ 2 - x := by
      have := Int.even_mul_pred_self x
      exact (even_iff_two_dvd.mp (by simpa [sq, mul_sub] using this))
    omega⟩
  choose y hy using this
  refine ⟨s + ∑ i, y (m i), ?_⟩
  calc ∑ i, m i ^ 2 = ∑ i, (m i + 2 * y (m i)) := Finset.sum_congr rfl fun i _ => hy (m i)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs]; ring

/-- `2p² · q(m) ∈ ℤ`: the level divides `2p²`. -/
theorem level_dvd {p : ℕ} (hp : p ≠ 0) {m : Fin 4 → ℤ} (hm : m ∈ Sh) :
    ∃ z : ℤ, (2 * (p : ℚ) ^ 2) * qm p m = z := by
  obtain ⟨t, ht⟩ := sq_sum_even hm
  refine ⟨t, ?_⟩
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  unfold qm; rw [ht]; push_cast; field_simp; ring

/-- the level is exactly `2p²`: if `N·q ∈ ℤ` on all of `Sh`, then `2p² ∣ N`. -/
theorem level_min {p : ℕ} (hp : p ≠ 0) (N : ℤ)
    (h : ∀ m ∈ Sh, ∃ z : ℤ, (N : ℚ) * qm p m = z) : (2 * (p : ℤ) ^ 2) ∣ N := by
  have hm : (![1, 1, 0, 0] : Fin 4 → ℤ) ∈ Sh := ⟨1, by simp [Fin.sum_univ_four]⟩
  obtain ⟨z, hz⟩ := h _ hm
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  unfold qm at hz
  simp [Fin.sum_univ_four] at hz
  have : (N : ℚ) = (2 * (p : ℚ) ^ 2) * z := by field_simp at hz ⊢; linarith
  have : N = 2 * (p : ℤ) ^ 2 * z := by exact_mod_cast this
  exact ⟨z, this⟩
#print axioms qm_inv
#print axioms level_dvd
#print axioms level_min
