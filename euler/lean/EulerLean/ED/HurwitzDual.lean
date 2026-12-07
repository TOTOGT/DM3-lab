import Mathlib
import HurwitzSplit
open EulerTheta

noncomputable section

/-- dual of a subset of ℝ⁴ for the bilinear form `B(x,y) = 2 x·y` -/
def dualB (S : Set (Fin 4 → ℝ)) : Set (Fin 4 → ℝ) :=
  {y | ∀ x ∈ S, ∃ k : ℤ, 2 * ∑ i, x i * y i = k}

/-- **O# = {m/2 : m ∈ ℤ⁴, ∑ mᵢ even}** (both inclusions). -/
theorem dual_hurSet :
    dualB hurSet = {y | ∃ m : Fin 4 → ℤ, Even (∑ i, m i) ∧ ∀ i, y i = (m i : ℝ) / 2} := by
  ext y
  constructor
  · intro hy
    -- coordinates: test against basis vectors e_j ∈ O
    have hb : ∀ j : Fin 4, ∃ k : ℤ, 2 * y j = k := by
      intro j
      have hmem : (fun i : Fin 4 => if i = j then (1 : ℝ) else 0) ∈ hurSet := by
        left; intro i; by_cases h : i = j
        · exact ⟨1, by simp [h]⟩
        · exact ⟨0, by simp [h]⟩
      obtain ⟨k, hk⟩ := hy _ hmem
      exact ⟨k, by simpa using hk⟩
    choose m hm using hb
    have hyi : ∀ i, y i = (m i : ℝ) / 2 := fun i => by linarith [hm i]
    refine ⟨m, ?_, hyi⟩
    -- test against (1/2,1/2,1/2,1/2)
    have hmem : (fun _ : Fin 4 => (1 : ℝ) / 2) ∈ hurSet := by
      right; intro i; exact ⟨0, by simp⟩
    obtain ⟨k, hk⟩ := hy _ hmem
    have hs : ((∑ i, m i : ℤ) : ℝ) = 2 * k := by
      have : ∑ i, (1 / 2 : ℝ) * y i = ∑ i, (m i : ℝ) / 4 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hyi i]; ring
      rw [this] at hk
      push_cast
      rw [← Finset.sum_div] at hk
      linarith
    have : (∑ i, m i) = 2 * k := by exact_mod_cast hs
    exact ⟨k, by omega⟩
  · rintro ⟨m, ⟨s, hs⟩, hyi⟩ x hx
    rcases hx with h | h
    · choose n hn using h
      refine ⟨∑ i, n i * m i, ?_⟩
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hn i, hyi i]; ring
    · choose n hn using h
      refine ⟨∑ i, n i * m i + s, ?_⟩
      have hs' : ((∑ i, m i : ℤ) : ℝ) = (s + s : ℤ) := by rw [hs]
      push_cast at hs' ⊢
      have : 2 * ∑ i, x i * y i = ∑ i, (n i : ℝ) * m i + ∑ i, (m i : ℝ) / 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hn i, hyi i]; ring
      rw [this, ← Finset.sum_div, hs']; push_cast; ring

/-- the scaled lattice `L = p·O` -/
def Lset (p : ℝ) : Set (Fin 4 → ℝ) := {x | ∃ y ∈ hurSet, ∀ i, x i = p * y i}

/-- **L# = (1/p)·O# = {m/(2p) : m ∈ ℤ⁴, ∑ mᵢ even}**, for `p ≠ 0`, with `B(x,y) = 2x·y`. -/
theorem dual_Lset {p : ℝ} (hp : p ≠ 0) :
    dualB (Lset p) = {z | ∃ m : Fin 4 → ℤ, Even (∑ i, m i) ∧ ∀ i, z i = (m i : ℝ) / (2 * p)} := by
  ext z
  constructor
  · intro hz
    have : (fun i => p * z i) ∈ dualB hurSet := by
      intro x hx
      obtain ⟨k, hk⟩ := hz (fun i => p * x i) ⟨x, hx, fun i => rfl⟩
      refine ⟨k, ?_⟩
      rw [← hk]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [dual_hurSet] at this
    obtain ⟨m, hm, hmi⟩ := this
    refine ⟨m, hm, fun i => ?_⟩
    have := hmi i
    field_simp
    linarith
  · rintro ⟨m, hm, hzi⟩ x ⟨y, hy, hxy⟩
    have h2 : (fun i => (m i : ℝ) / 2) ∈ dualB hurSet := by
      rw [dual_hurSet]; exact ⟨m, hm, fun i => rfl⟩
    obtain ⟨k, hk⟩ := h2 y hy
    refine ⟨k, ?_⟩
    rw [← hk, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hxy i, hzi i]; field_simp
#print axioms dual_Lset
