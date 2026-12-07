import Mathlib
import HurwitzDisc
import HurwitzPrimary
open Finset

noncomputable section

/-- parity reduction `Sh → (ℤ/2)²`, `m ↦ (m₀+m₁, m₀+m₂)` -/
def phi2 : (Fin 4 → ℤ) →+ ZMod 2 × ZMod 2 where
  toFun m := (((m 0 + m 1 : ℤ)) , ((m 0 + m 2 : ℤ)))
  map_zero' := by simp
  map_add' a b := by
    ext <;> simp <;> ring

lemma sh_even {m : Fin 4 → ℤ} (hm : m ∈ Sh) : (2 : ℤ) ∣ m 0 + m 1 + m 2 + m 3 := by
  obtain ⟨r, hr⟩ := (show Even (∑ i, m i) from hm)
  simp only [Fin.sum_univ_four] at hr
  exact ⟨r, by linarith⟩

lemma phi2_eq_zero {m : Fin 4 → ℤ} : phi2 m = 0 ↔ (2 : ℤ) ∣ m 0 + m 1 ∧ (2 : ℤ) ∣ m 0 + m 2 := by
  simp only [phi2, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num

/-- **kernel of parity reduction on `Sh` is `Lam 1`** -/
theorem phi2_ker {m : Fin 4 → ℤ} (hm : m ∈ Sh) : phi2 m = 0 ↔ m ∈ Lam 1 := by
  have h4 := sh_even hm
  rw [phi2_eq_zero, mem_Lam1_iff]
  constructor
  · rintro ⟨a, b⟩ i
    fin_cases i <;> simp <;> omega
  · intro h
    have h1 := h 1; have h2 := h 2
    constructor <;> omega

theorem phi2_surj_Sh : ∀ y : ZMod 2 × ZMod 2, ∃ m ∈ Sh, phi2 m = y := by
  rintro ⟨a, b⟩
  have ha : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases ha a with rfl | rfl <;> rcases ha b with rfl | rfl
  · exact ⟨0, zero_mem _, by rw [map_zero]; rfl⟩
  · refine ⟨![1,1,0,0], ⟨1, by simp [Fin.sum_univ_four]⟩, ?_⟩
    simp [phi2]; try decide
  · refine ⟨![1,0,1,0], ⟨1, by simp [Fin.sum_univ_four]⟩, ?_⟩
    simp [phi2]; try decide
  · refine ⟨![1,0,0,1], ⟨1, by simp [Fin.sum_univ_four]⟩, ?_⟩
    simp [phi2]; try decide

/-- parity reduction restricted to `Sh` -/
def EulerLean.Hurwitz.phiSh : Sh →+ ZMod 2 × ZMod 2 := phi2.comp Sh.subtype

theorem EulerLean.Hurwitz.phiSh_ker : EulerLean.Hurwitz.phiSh.ker = (Lam 1).addSubgroupOf Sh := by
  ext ⟨m, hm⟩
  simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
  exact phi2_ker hm

theorem EulerLean.Hurwitz.phiSh_surj : Function.Surjective EulerLean.Hurwitz.phiSh := by
  intro y
  obtain ⟨m, hm, h⟩ := phi2_surj_Sh y
  exact ⟨⟨m, hm⟩, h⟩

/-- **Explicit additive equivalence** `Sh / Lam 1 ≃+ (ℤ/2)²`. -/
def D2equiv : (Sh ⧸ (Lam 1).addSubgroupOf Sh) ≃+ ZMod 2 × ZMod 2 :=
  (QuotientAddGroup.quotientAddEquivOfEq EulerLean.Hurwitz.phiSh_ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective EulerLean.Hurwitz.phiSh EulerLean.Hurwitz.phiSh_surj)

/-- **Quadratic values on the classes**: `q₁(m) ≡ 0` if `phi2 m = 0`, else `≡ 1/2` (mod ℤ). -/
theorem q1_values {m : Fin 4 → ℤ} (hm : m ∈ Sh) :
    ∃ k : ℤ, qm 1 m = (if phi2 m = 0 then 0 else 1/2) + k := by
  have h4 := sh_even hm
  have hsq : ∀ i, ∃ t : ℤ, m i ^ 2 = 4 * t + m i % 2 := by
    intro i
    obtain ⟨u, hu⟩ : ∃ u, m i = 2 * u ∨ m i = 2 * u + 1 :=
      ⟨m i / 2, by omega⟩
    rcases hu with h | h
    · exact ⟨u ^ 2, by rw [h]; ring_nf; omega⟩
    · exact ⟨u ^ 2 + u, by rw [h]; ring_nf; omega⟩
  obtain ⟨t0, h0⟩ := hsq 0; obtain ⟨t1, h1⟩ := hsq 1
  obtain ⟨t2, h2⟩ := hsq 2; obtain ⟨t3, h3⟩ := hsq 3
  have hs : (∑ i, m i ^ 2) = 4 * (t0 + t1 + t2 + t3) + (m 0 % 2 + m 1 % 2 + m 2 % 2 + m 3 % 2) := by
    simp only [Fin.sum_univ_four]; linarith
  set s := ∑ i, m i ^ 2 with hsdef
  have hcast : qm 1 m = (s : ℚ) / 4 := by simp [qm, hsdef]
  by_cases hz : phi2 m = 0
  · rw [phi2_eq_zero] at hz
    have : s % 4 = 0 := by omega
    refine ⟨s / 4, ?_⟩
    rw [hcast, if_pos (by rw [phi2_eq_zero]; exact hz)]
    have : s = 4 * (s / 4) := by omega
    have h' : (s : ℚ) = 4 * ((s / 4 : ℤ) : ℚ) := by exact_mod_cast this
    rw [h']; ring
  · have hz' := hz
    rw [phi2_eq_zero] at hz'
    have : s % 4 = 2 := by omega
    refine ⟨s / 4, ?_⟩
    rw [hcast, if_neg hz]
    have : s = 4 * (s / 4) + 2 := by omega
    have h' : (s : ℚ) = 4 * ((s / 4 : ℤ) : ℚ) + 2 := by exact_mod_cast this
    rw [h']; ring

/-- **Preservation under the primary embedding** `m ↦ p²m` (p odd). -/
theorem q_embed {p : ℕ} (hp : Odd p) (m : Fin 4 → ℤ) :
    ∃ k : ℤ, qm p ((p : ℤ) ^ 2 • m) = qm 1 m + k := by
  obtain ⟨u, hu⟩ : ∃ u : ℤ, (p : ℤ) ^ 2 - 1 = 8 * u := by
    obtain ⟨s, hs⟩ := hp
    obtain ⟨r, hr⟩ := Int.even_mul_succ_self (s : ℤ)
    refine ⟨r, ?_⟩
    have hp' : (p : ℤ) = 2 * s + 1 := by exact_mod_cast hs
    rw [hp']; nlinarith
  have hp0 : (p : ℚ) ≠ 0 := by
    have : (p : ℤ) ≠ 0 := by
      intro h; rw [h] at hu; omega
    exact_mod_cast this
  refine ⟨2 * u * ∑ i, m i ^ 2, ?_⟩
  have hu' : (p : ℚ) ^ 2 = 1 + 8 * u := by
    have : ((p : ℤ) : ℚ) ^ 2 = 1 + 8 * u := by exact_mod_cast (by linarith : (p : ℤ) ^ 2 = 1 + 8 * u)
    simpa using this
  simp only [qm, Pi.smul_apply, smul_eq_mul]
  push_cast
  have e : ∑ i, ((p : ℚ) ^ 2 * (m i : ℚ)) ^ 2 = (p : ℚ) ^ 4 * ∑ i, (m i : ℚ) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  field_simp
  rw [hu']
  ring

#print axioms phi2_ker
#print axioms phi2_surj_Sh
#print axioms EulerLean.Hurwitz.phiSh_ker
#print axioms D2equiv
#print axioms q1_values
#print axioms q_embed
