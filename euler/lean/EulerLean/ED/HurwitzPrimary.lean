import Mathlib
import HurwitzDisc
open Finset

noncomputable section

lemma mem_Lam_iff {p : ℕ} {k : Fin 4 → ℤ} :
    k ∈ Lam p ↔ ∃ (n : Fin 4 → ℤ) (e : ℤ), ∀ i, k i = (p : ℤ) ^ 2 * (2 * n i + e) := Iff.rfl

/-- `Lam 1 = {k : all kᵢ ≡ k₀ (mod 2)}` (= 2·O+… i.e. O in the m-coordinates) -/
lemma mem_Lam1_iff {k : Fin 4 → ℤ} : k ∈ Lam 1 ↔ ∀ i, (2 : ℤ) ∣ k i - k 0 := by
  constructor
  · rintro ⟨n, e, h⟩ i
    simp only [h, Nat.cast_one, one_pow, one_mul]
    exact ⟨n i - n 0, by ring⟩
  · intro h
    choose t ht using h
    refine ⟨t, k 0, fun i => ?_⟩
    simp only [Nat.cast_one, one_pow, one_mul]
    have := ht i
    linarith

/-- `Lam p = p²·Lam 1` -/
lemma Lam_eq_smul {p : ℕ} {k : Fin 4 → ℤ} :
    k ∈ Lam p ↔ ∃ m ∈ Lam 1, k = (p : ℤ) ^ 2 • m := by
  constructor
  · rintro ⟨n, e, h⟩
    refine ⟨fun i => 2 * n i + e, ⟨n, e, fun i => by simp⟩, funext fun i => by simp [h i]⟩
  · rintro ⟨m, ⟨n, e, hm⟩, rfl⟩
    exact ⟨n, e, fun i => by simp [hm i]⟩

lemma Lam_le_Lam1 (p : ℕ) : Lam p ≤ Lam 1 := by
  rintro k ⟨n, e, h⟩
  rw [mem_Lam1_iff]
  intro i
  simp only [h]
  exact ⟨(p : ℤ) ^ 2 * (n i - n 0), by ring⟩

/-- **Injectivity on representatives (trivial intersection)**: for odd `p`, `z ∈ Lam 1` and
`p²m + z ∈ Lam p` force `m ∈ Lam 1` and `z ∈ Lam p`. -/
theorem primary_inj {p : ℕ} (hp : Odd p) {m z : Fin 4 → ℤ} (hz : z ∈ Lam 1)
    (h : (p : ℤ) ^ 2 • m + z ∈ Lam p) : m ∈ Lam 1 ∧ z ∈ Lam p := by
  have hp2 : Odd ((p : ℤ) ^ 2) := by
    have : Odd (p : ℤ) := by exact_mod_cast hp
    exact this.pow
  have h1 : (p : ℤ) ^ 2 • m ∈ Lam 1 := by
    have := (Lam 1).sub_mem (Lam_le_Lam1 p h) hz
    simpa using this
  have hm : m ∈ Lam 1 := by
    rw [mem_Lam1_iff] at h1 ⊢
    intro i
    have := h1 i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    have h2 : (2 : ℤ) ∣ (p : ℤ) ^ 2 * (m i - m 0) := by
      convert this using 1; ring
    obtain ⟨s, hs⟩ := hp2
    have hc : IsCoprime (2 : ℤ) ((p : ℤ) ^ 2) := by
      rw [hs]; exact ⟨-s, 1, by ring⟩
    exact hc.dvd_of_dvd_mul_left h2
  refine ⟨hm, ?_⟩
  have h3 : (p : ℤ) ^ 2 • m ∈ Lam p := Lam_eq_smul.mpr ⟨m, hm, rfl⟩
  have := (Lam p).sub_mem h h3
  simpa using this

/-- **Surjectivity (decomposition of every class)**: for odd `p`, `w = p²·w + (1−p²)·w` with
`(1−p²)w ∈ Lam 1`. -/
theorem primary_decomp {p : ℕ} (hp : Odd p) (w : Fin 4 → ℤ) :
    w = (p : ℤ) ^ 2 • w + (1 - (p : ℤ) ^ 2) • w ∧ (1 - (p : ℤ) ^ 2) • w ∈ Lam 1 := by
  refine ⟨by funext i; simp; ring, ?_⟩
  have hp' : Odd (p : ℤ) := by exact_mod_cast hp
  obtain ⟨s, hs⟩ := hp'
  rw [mem_Lam1_iff]
  intro i
  simp only [Pi.smul_apply, smul_eq_mul, hs]
  exact ⟨-(2 * s ^ 2 + 2 * s) * (w i - w 0), by ring⟩

/-- **Orthogonality of the two primary parts**: for `m ∈ Sh`, `z ∈ Lam 1`, `2 ∣ ∑ mᵢ zᵢ`
(equivalently `B(ι₂[y], [z]) = (m·z)/2 ∈ ℤ`). -/
theorem primary_orth {m z : Fin 4 → ℤ} (hm : m ∈ Sh) (hz : z ∈ Lam 1) :
    (2 : ℤ) ∣ ∑ i, m i * z i := by
  obtain ⟨n, e, h⟩ := hz
  obtain ⟨r, hr⟩ := (show Even (∑ i, m i) from hm)
  simp only [Nat.cast_one, one_pow, one_mul] at h
  have : ∑ i, m i * z i = 2 * ∑ i, m i * n i + e * ∑ i, m i := by
    simp only [h, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, hr]
  exact ⟨∑ i, m i * n i + e * r, by ring⟩
#print axioms primary_inj
#print axioms primary_decomp
#print axioms primary_orth
