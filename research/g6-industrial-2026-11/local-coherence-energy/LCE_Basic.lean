import Mathlib

/-!
# LCE_Basic.lean : Local Coherence Energy, elementary layer LC1-LC3 (scratch, UNREVIEWED, cloud-compiled only)

Source of the construction: the supplied paper "The Local Coherence Energy of Automorphic L-Functions" (author not
identified on the supplied page image; attribution to be completed from the original).  This file proves ONLY
elementary algebra about the Moebius map  w_ρ(τ) = 1 - (2a-1)/(a + iτ - ρ):
  LC1  |w|² = 1 + (2a-1)(2β-1)/((a-β)²+(τ-γ)²)
  LC2  the three stability regimes (contraction / neutral / expansion) for a > 1/2
  LC3  reflection ρ ↦ 1 - conj ρ gives  w = 1 / conj(w)  and antisymmetric growth exponents κ = log|w|.
No L-function, no zeros, no Riemann hypothesis content.
-/

open Complex

namespace LCE

/-- the Möbius factor `w_ρ(τ) = 1 - (2a-1)/(a + iτ - ρ)` -/
noncomputable def wmap (a : ℝ) (ρ : ℂ) (τ : ℝ) : ℂ := 1 - (2 * a - 1) / ((a : ℂ) + τ * I - ρ)

/-- the stability exponent `κ_ρ(τ) = log |w_ρ(τ)|` -/
noncomputable def kappa (a : ℝ) (ρ : ℂ) (τ : ℝ) : ℝ := Real.log ‖wmap a ρ τ‖

theorem den_ne_zero (a : ℝ) (ρ : ℂ) (τ : ℝ) (hden : (a - ρ.re) ^ 2 + (τ - ρ.im) ^ 2 ≠ 0) :
    (a : ℂ) + τ * I - ρ ≠ 0 := by
  intro h
  apply hden
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  have e1 : a - ρ.re = 0 := h1
  have e2 : τ - ρ.im = 0 := h2
  rw [e1, e2]; norm_num

/-- LC1: the norm identity -/
theorem normSq_wmap (a : ℝ) (ρ : ℂ) (τ : ℝ) (hden : (a - ρ.re) ^ 2 + (τ - ρ.im) ^ 2 ≠ 0) :
    Complex.normSq (wmap a ρ τ) = 1 + (2 * a - 1) * (2 * ρ.re - 1) / ((a - ρ.re) ^ 2 + (τ - ρ.im) ^ 2) := by
  have hz := den_ne_zero a ρ τ hden
  have hw : wmap a ρ τ = ((a : ℂ) + τ * I - ρ - (2 * a - 1)) / ((a : ℂ) + τ * I - ρ) := by
    unfold wmap; field_simp
  rw [hw, map_div₀]
  have hn : Complex.normSq ((a : ℂ) + τ * I - ρ) = (a - ρ.re) ^ 2 + (τ - ρ.im) ^ 2 := by
    simp [Complex.normSq_apply]; ring
  rw [hn]
  have hm : Complex.normSq ((a : ℂ) + τ * I - ρ - (2 * a - 1)) = (a - ρ.re - (2 * a - 1)) ^ 2 + (τ - ρ.im) ^ 2 := by
    simp [Complex.normSq_apply]; ring
  rw [hm]
  field_simp
  ring

theorem norm_sq_wmap (a : ℝ) (ρ : ℂ) (τ : ℝ) (hden : (a - ρ.re) ^ 2 + (τ - ρ.im) ^ 2 ≠ 0) :
    ‖wmap a ρ τ‖ ^ 2 = 1 + (2 * a - 1) * (2 * ρ.re - 1) / ((a - ρ.re) ^ 2 + (τ - ρ.im) ^ 2) := by
  rw [Complex.sq_norm]; exact normSq_wmap a ρ τ hden

/-- the denominator is positive as soon as it is nonzero -/
theorem den_pos (a : ℝ) (ρ : ℂ) (τ : ℝ) (hden : (a - ρ.re) ^ 2 + (τ - ρ.im) ^ 2 ≠ 0) :
    0 < (a - ρ.re) ^ 2 + (τ - ρ.im) ^ 2 :=
  lt_of_le_of_ne (by positivity) (Ne.symm hden)

/-- LC2 (contraction): `β < 1/2 ⇔ |w| < 1` -/
theorem norm_lt_one_iff (a : ℝ) (ha : 1 / 2 < a) (ρ : ℂ) (τ : ℝ)
    (hden : (a - ρ.re) ^ 2 + (τ - ρ.im) ^ 2 ≠ 0) : ‖wmap a ρ τ‖ < 1 ↔ ρ.re < 1 / 2 := by
  have hD := den_pos a ρ τ hden
  have hK : 0 < 2 * a - 1 := by linarith
  have hq : 0 < (2 * a - 1) / ((a - ρ.re) ^ 2 + (τ - ρ.im) ^ 2) := div_pos hK hD
  have hid := norm_sq_wmap a ρ τ hden
  have hmul : (2 * a - 1) * (2 * ρ.re - 1) / ((a - ρ.re) ^ 2 + (τ - ρ.im) ^ 2) =
      (2 * ρ.re - 1) * ((2 * a - 1) / ((a - ρ.re) ^ 2 + (τ - ρ.im) ^ 2)) := by ring
  rw [hmul] at hid
  have h0 : 0 ≤ ‖wmap a ρ τ‖ := norm_nonneg _
  constructor
  · intro h
    by_contra h'
    replace h' := not_lt.1 h'
    have : 0 ≤ (2 * ρ.re - 1) * ((2 * a - 1) / ((a - ρ.re) ^ 2 + (τ - ρ.im) ^ 2)) :=
      mul_nonneg (by linarith) hq.le
    nlinarith
  · intro h
    have : (2 * ρ.re - 1) * ((2 * a - 1) / ((a - ρ.re) ^ 2 + (τ - ρ.im) ^ 2)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hq
    nlinarith

/-- LC2 (neutral): `β = 1/2 ⇔ |w| = 1` -/
theorem norm_eq_one_iff' (a : ℝ) (ha : 1 / 2 < a) (ρ : ℂ) (τ : ℝ)
    (hden : (a - ρ.re) ^ 2 + (τ - ρ.im) ^ 2 ≠ 0) : ‖wmap a ρ τ‖ = 1 ↔ ρ.re = 1 / 2 := by
  have hD := den_pos a ρ τ hden
  have hK : 0 < 2 * a - 1 := by linarith
  have hid := norm_sq_wmap a ρ τ hden
  have h0 : 0 ≤ ‖wmap a ρ τ‖ := norm_nonneg _
  constructor
  · intro h
    rw [h] at hid
    have : (2 * a - 1) * (2 * ρ.re - 1) / ((a - ρ.re) ^ 2 + (τ - ρ.im) ^ 2) = 0 := by linarith
    rw [div_eq_zero_iff] at this
    rcases this with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 hK.ne'
      · linarith
    · exact absurd h1 hden
  · intro h
    rw [h] at hid
    have : (2 * (1 / 2 : ℝ) - 1) = 0 := by norm_num
    rw [this] at hid
    simp at hid
    rcases hid with h | h
    · exact h
    · linarith

/-- LC2 (expansion): `β > 1/2 ⇔ |w| > 1` -/
theorem one_lt_norm_iff' (a : ℝ) (ha : 1 / 2 < a) (ρ : ℂ) (τ : ℝ)
    (hden : (a - ρ.re) ^ 2 + (τ - ρ.im) ^ 2 ≠ 0) : 1 < ‖wmap a ρ τ‖ ↔ 1 / 2 < ρ.re := by
  have hD := den_pos a ρ τ hden
  have hK : 0 < 2 * a - 1 := by linarith
  have hq : 0 < (2 * a - 1) / ((a - ρ.re) ^ 2 + (τ - ρ.im) ^ 2) := div_pos hK hD
  have hid := norm_sq_wmap a ρ τ hden
  have hmul : (2 * a - 1) * (2 * ρ.re - 1) / ((a - ρ.re) ^ 2 + (τ - ρ.im) ^ 2) =
      (2 * ρ.re - 1) * ((2 * a - 1) / ((a - ρ.re) ^ 2 + (τ - ρ.im) ^ 2)) := by ring
  rw [hmul] at hid
  have h0 : 0 ≤ ‖wmap a ρ τ‖ := norm_nonneg _
  constructor
  · intro h
    by_contra h'
    replace h' := not_lt.1 h'
    have : (2 * ρ.re - 1) * ((2 * a - 1) / ((a - ρ.re) ^ 2 + (τ - ρ.im) ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hq.le
    nlinarith
  · intro h
    have : 0 < (2 * ρ.re - 1) * ((2 * a - 1) / ((a - ρ.re) ^ 2 + (τ - ρ.im) ^ 2)) :=
      mul_pos (by linarith) hq
    nlinarith

/-- LC3: reciprocal identity for the reflection `ρ ↦ 1 - conj ρ`.
Hypotheses: `z = a + iτ - ρ ≠ 0` and `1 - a + iτ - ρ ≠ 0` (equivalently `w_ρ ≠ 0`). -/
theorem wmap_reflect (a : ℝ) (ρ : ℂ) (τ : ℝ) (h1 : (a : ℂ) + τ * I - ρ ≠ 0)
    (h2 : (1 : ℂ) - a + τ * I - ρ ≠ 0) :
    wmap a (1 - (starRingEnd ℂ) ρ) τ = ((starRingEnd ℂ) (wmap a ρ τ))⁻¹ := by
  have e1 : (a : ℂ) + τ * I - (1 - (starRingEnd ℂ) ρ) = -(starRingEnd ℂ) ((1 : ℂ) - a + τ * I - ρ) := by
    simp [map_sub, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have e3 : -(starRingEnd ℂ) ((1 : ℂ) - a + τ * I - ρ) - (2 * (a : ℂ) - 1) =
      -(starRingEnd ℂ) ((a : ℂ) + τ * I - ρ) := by
    simp [map_sub, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have c2 : (starRingEnd ℂ) ((1 : ℂ) - a + τ * I - ρ) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 h2
  have hw : ∀ (z : ℂ), z ≠ 0 → 1 - (2 * (a : ℂ) - 1) / z = (z - (2 * a - 1)) / z := by
    intro z hz; field_simp
  have c1' : -(starRingEnd ℂ) ((1 : ℂ) - a + τ * I - ρ) ≠ 0 := neg_ne_zero.2 c2
  have hw2 := hw _ c1'
  have hd : (a : ℂ) + τ * I - ρ - (2 * a - 1) = (1 : ℂ) - a + τ * I - ρ := by ring
  unfold wmap
  rw [hw _ h1, e1, hw2, e3, hd, map_div₀, inv_div, neg_div_neg_eq]

/-- reciprocal moduli -/
theorem norm_wmap_reflect (a : ℝ) (ρ : ℂ) (τ : ℝ) (h1 : (a : ℂ) + τ * I - ρ ≠ 0)
    (h2 : (1 : ℂ) - a + τ * I - ρ ≠ 0) :
    ‖wmap a (1 - (starRingEnd ℂ) ρ) τ‖ = ‖wmap a ρ τ‖⁻¹ := by
  rw [wmap_reflect a ρ τ h1 h2, norm_inv, RCLike.norm_conj]

/-- LC3: the stability exponents occur in opposite pairs -/
theorem kappa_reflect (a : ℝ) (ρ : ℂ) (τ : ℝ) (h1 : (a : ℂ) + τ * I - ρ ≠ 0)
    (h2 : (1 : ℂ) - a + τ * I - ρ ≠ 0) :
    kappa a (1 - (starRingEnd ℂ) ρ) τ = -kappa a ρ τ := by
  unfold kappa
  rw [norm_wmap_reflect a ρ τ h1 h2, Real.log_inv]

/-- the critical line is the fixed locus of the reflection -/
theorem reflect_eq_self_iff (ρ : ℂ) : 1 - (starRingEnd ℂ) ρ = ρ ↔ ρ.re = 1 / 2 := by
  constructor
  · intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  · intro h
    apply Complex.ext <;> simp [h]
    norm_num

theorem wmap_ne_zero (a : ℝ) (ρ : ℂ) (τ : ℝ) (hden : (a - ρ.re) ^ 2 + (τ - ρ.im) ^ 2 ≠ 0)
    (h2 : (1 : ℂ) - a + τ * I - ρ ≠ 0) : wmap a ρ τ ≠ 0 := by
  have hz := den_ne_zero a ρ τ hden
  have : wmap a ρ τ = ((a : ℂ) + τ * I - ρ - (2 * a - 1)) / ((a : ℂ) + τ * I - ρ) := by
    unfold wmap; field_simp
  rw [this]
  have hd : (a : ℂ) + τ * I - ρ - (2 * a - 1) = (1 : ℂ) - a + τ * I - ρ := by ring
  rw [hd]; exact div_ne_zero h2 hz

/-- the critical line is the zero locus of the stability exponent (for `w_ρ ≠ 0`) -/
theorem kappa_eq_zero_iff (a : ℝ) (ha : 1 / 2 < a) (ρ : ℂ) (τ : ℝ)
    (hden : (a - ρ.re) ^ 2 + (τ - ρ.im) ^ 2 ≠ 0) (h2 : (1 : ℂ) - a + τ * I - ρ ≠ 0) :
    kappa a ρ τ = 0 ↔ ρ.re = 1 / 2 := by
  have hn : 0 < ‖wmap a ρ τ‖ := norm_pos_iff.2 (wmap_ne_zero a ρ τ hden h2)
  rw [← norm_eq_one_iff' a ha ρ τ hden]
  unfold kappa
  constructor
  · intro h
    rcases Real.log_eq_zero.1 h with h | h | h
    · exact absurd h hn.ne'
    · exact h
    · linarith
  · intro h; rw [h]; simp

/-- sign of the stability exponent: `κ > 0 ⇔ β > 1/2` -/
theorem kappa_pos_iff (a : ℝ) (ha : 1 / 2 < a) (ρ : ℂ) (τ : ℝ)
    (hden : (a - ρ.re) ^ 2 + (τ - ρ.im) ^ 2 ≠ 0) (h2 : (1 : ℂ) - a + τ * I - ρ ≠ 0) :
    0 < kappa a ρ τ ↔ 1 / 2 < ρ.re := by
  have hn : 0 < ‖wmap a ρ τ‖ := norm_pos_iff.2 (wmap_ne_zero a ρ τ hden h2)
  rw [← one_lt_norm_iff' a ha ρ τ hden]
  unfold kappa
  exact Real.log_pos_iff hn.le

end LCE

#print axioms LCE.normSq_wmap
#print axioms LCE.norm_sq_wmap
#print axioms LCE.norm_lt_one_iff
#print axioms LCE.norm_eq_one_iff'
#print axioms LCE.one_lt_norm_iff'
#print axioms LCE.wmap_reflect
#print axioms LCE.norm_wmap_reflect
#print axioms LCE.kappa_reflect
#print axioms LCE.reflect_eq_self_iff
#print axioms LCE.wmap_ne_zero
#print axioms LCE.kappa_eq_zero_iff
#print axioms LCE.kappa_pos_iff
