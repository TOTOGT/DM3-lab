import Mathlib

/-!
# RPAlgebra.lean   (UNTESTED: not compiled anywhere; CI is the only compiler)

Pure algebra.  This file does NOT prove `RPEigen`, the Ramanujan–Petersson bound, or any
statement about the Hecke operator `Tl`.  It isolates the elementary arithmetic that a
Frobenius-eigenvalue statement would feed into.

## Hand derivation
(1) l > 0, μ real.  |μ| ≤ 2√l  ⟺  every z ∈ ℂ with z² − μz + l = 0 has ‖z‖ = √l.
  (⇒) Write z = a+bi.  Im: b(2a−μ)=0.  Re: a²−b²−μa+l=0.
      b ≠ 0: 2a=μ, so b² = l−a², hence a²+b² = l.
      b = 0: (a−μ/2)² = μ²/4 − l ≤ 0 (since μ² ≤ 4l), so a=μ/2 and μ²=4l, a²=μ²/4=l.
  (⇐) If μ² > 4l then r=(μ+s)/2, s²=μ²−4l, is a real root.  ‖r‖=√l gives r²=l, so μr=2l,
      so μ²l = (μr)² = 4l², i.e. μ²=4l, contradiction.
(2) Frobenius form: α∈ℂ, ‖α‖=√l, μ=α+l/α real ⇒ l/α = conj α (as α·conj α = ‖α‖² = l),
    so μ = 2·Re α and |μ| ≤ 2‖α‖ = 2√l.
(3) Trace: over ℂ, trace T = Σ roots of charpoly, card roots = n; ‖Σ‖ ≤ Σ‖·‖ = n√l.

## Mathlib names NOT checked (no toolchain)
Complex.sq_norm (‖z‖^2 = normSq z), Complex.normSq_apply, Complex.norm_real, Real.norm_eq_abs,
Complex.mul_conj, Complex.add_conj, Complex.abs_re_le_norm (maybe `Complex.abs_re_le_norm` /
`Complex.abs_re_le_abs`), Matrix.trace_eq_sum_roots_charpoly (needs IsAlgClosed),
Matrix.charpoly_natDegree_eq_dim, IsAlgClosed.card_roots_eq_natDegree,
Multiset.mem_cons_self, Multiset.mem_cons_of_mem, pow_eq_zero_iff.
Expect to repair against the compiler.
-/

namespace RPAlgebra

/-- forward direction of (1) -/
theorem rp_quadratic_roots_norm (l μ : ℝ) (hl : 0 < l) (hμ : |μ| ≤ 2 * Real.sqrt l)
    (z : ℂ) (hz : z ^ 2 - (μ : ℂ) * z + (l : ℂ) = 0) : ‖z‖ = Real.sqrt l := by
  have hs := Real.sq_sqrt hl.le
  have hs0 := Real.sqrt_nonneg l
  have hμ2 : μ ^ 2 ≤ 4 * l := by
    have h0 : 0 ≤ (2 * Real.sqrt l - |μ|) * (2 * Real.sqrt l + |μ|) :=
      mul_nonneg (sub_nonneg.2 hμ) (by have := abs_nonneg μ; linarith)
    nlinarith [sq_abs μ]
  have h1 := congrArg Complex.re hz
  have h2 := congrArg Complex.im hz
  simp [pow_two] at h1 h2
  have hn : ‖z‖ ^ 2 = l := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    by_cases hb : z.im = 0
    · have h1' : z.re * z.re - μ * z.re + l = 0 := by
        have := h1
        rw [hb] at this
        linarith
      have hsq : (z.re - μ / 2) ^ 2 = μ ^ 2 / 4 - l := by nlinarith [h1']
      have h0 : (z.re - μ / 2) ^ 2 = 0 :=
        le_antisymm (by linarith [hsq, hμ2]) (sq_nonneg _)
      have hre : z.re = μ / 2 := by
        have := (pow_eq_zero_iff (two_ne_zero)).1 h0
        linarith
      have hlm : μ ^ 2 / 4 - l = 0 := by rw [← hsq]; exact h0
      rw [hb, hre]
      nlinarith [hlm]
    · have h3 : z.im * (2 * z.re - μ) = 0 := by linarith [h2]
      have hre : 2 * z.re = μ := by
        rcases mul_eq_zero.1 h3 with h | h
        · exact absurd h hb
        · linarith
      have hmr : μ * z.re = 2 * z.re * z.re := by rw [← hre]; ring
      nlinarith [h1, hmr]
  rw [← hn, Real.sqrt_sq (norm_nonneg z)]

/-- backward direction of (1) -/
theorem rp_abs_le_of_roots (l μ : ℝ) (hl : 0 < l)
    (H : ∀ z : ℂ, z ^ 2 - (μ : ℂ) * z + (l : ℂ) = 0 → ‖z‖ = Real.sqrt l) :
    |μ| ≤ 2 * Real.sqrt l := by
  by_contra hlt
  push_neg at hlt
  have hs := Real.sq_sqrt hl.le
  have hs0 := Real.sqrt_pos.2 hl
  have hμ2 : 4 * l < μ ^ 2 := by
    have h0 : 0 < (|μ| - 2 * Real.sqrt l) * (|μ| + 2 * Real.sqrt l) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [sq_abs μ]
  obtain ⟨s, hs2⟩ : ∃ s : ℝ, s ^ 2 = μ ^ 2 - 4 * l :=
    ⟨Real.sqrt (μ ^ 2 - 4 * l), Real.sq_sqrt (by linarith)⟩
  have hr : ((μ + s) / 2) ^ 2 - μ * ((μ + s) / 2) + l = 0 := by nlinarith [hs2]
  have hz : (((μ + s) / 2 : ℝ) : ℂ) ^ 2 - (μ : ℂ) * (((μ + s) / 2 : ℝ) : ℂ) + (l : ℂ) = 0 := by
    exact_mod_cast hr
  have hn := H _ hz
  rw [Complex.norm_real, Real.norm_eq_abs] at hn
  have hr2 : ((μ + s) / 2) ^ 2 = l := by rw [← sq_abs, hn, hs]
  have hmr : μ * ((μ + s) / 2) = 2 * l := by linarith [hr, hr2]
  have key : μ ^ 2 * l = 4 * l ^ 2 := by
    calc μ ^ 2 * l = μ ^ 2 * ((μ + s) / 2) ^ 2 := by rw [hr2]
      _ = (μ * ((μ + s) / 2)) ^ 2 := by ring
      _ = (2 * l) ^ 2 := by rw [hmr]
      _ = 4 * l ^ 2 := by ring
  have := mul_lt_mul_of_pos_right hμ2 hl
  nlinarith [key, this]

/-- (1), as an equivalence. -/
theorem rp_iff (l μ : ℝ) (hl : 0 < l) :
    |μ| ≤ 2 * Real.sqrt l ↔
      ∀ z : ℂ, z ^ 2 - (μ : ℂ) * z + (l : ℂ) = 0 → ‖z‖ = Real.sqrt l :=
  ⟨fun h z hz => rp_quadratic_roots_norm l μ hl h z hz, rp_abs_le_of_roots l μ hl⟩

/-- (2) Frobenius form: μ = α + l/α with ‖α‖ = √l and μ real gives |μ| ≤ 2√l. -/
theorem abs_le_of_frobenius (l μ : ℝ) (hl : 0 < l) (α : ℂ) (hα : ‖α‖ = Real.sqrt l)
    (hμ : (μ : ℂ) = α + (l : ℂ) / α) : |μ| ≤ 2 * Real.sqrt l := by
  have hs0 := Real.sqrt_pos.2 hl
  have hα0 : α ≠ 0 := by
    intro h
    rw [h, norm_zero] at hα
    linarith
  have hn2 : ‖α‖ ^ 2 = l := by rw [hα]; exact Real.sq_sqrt hl.le
  have hcc : α * (starRingEnd ℂ) α = (l : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn2]
  have hdiv : (l : ℂ) / α = (starRingEnd ℂ) α := by
    rw [← hcc]; field_simp
  rw [hdiv, Complex.add_conj] at hμ
  have hμr : μ = 2 * α.re := by exact_mod_cast hμ
  rw [hμr, abs_mul, abs_two]
  have := Complex.abs_re_le_norm α
  rw [hα] at this
  linarith

/-- One root of norm √l suffices: if α² − μα + l = 0 and ‖α‖ = √l then |μ| ≤ 2√l.
This is the form an Eichler–Shimura + Weil argument would supply (one Frobenius eigenvalue α). -/
theorem abs_le_of_char_root (l μ : ℝ) (hl : 0 < l) (α : ℂ) (hα : ‖α‖ = Real.sqrt l)
    (hroot : α ^ 2 - (μ : ℂ) * α + (l : ℂ) = 0) : |μ| ≤ 2 * Real.sqrt l := by
  have hs0 := Real.sqrt_pos.2 hl
  have hα0 : α ≠ 0 := by
    intro h
    rw [h, norm_zero] at hα
    linarith
  refine abs_le_of_frobenius l μ hl α hα ?_
  field_simp
  linear_combination -hroot

/-- bound on a complex multiset sum by cardinality times a bound on each term -/
theorem norm_multiset_sum_le_card_mul (s : Multiset ℂ) (c : ℝ) (h : ∀ x ∈ s, ‖x‖ ≤ c) :
    ‖s.sum‖ ≤ (s.card : ℝ) * c := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self a s)
    have hs := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    rw [Multiset.sum_cons, Multiset.card_cons]
    calc ‖a + s.sum‖ ≤ ‖a‖ + ‖s.sum‖ := norm_add_le _ _
      _ ≤ c + (s.card : ℝ) * c := add_le_add ha hs
      _ = (((s.card + 1 : ℕ)) : ℝ) * c := by push_cast; ring

/-- (3) If every root of the characteristic polynomial has norm √l, then ‖trace T‖ ≤ n √l. -/
theorem trace_norm_le {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (l : ℝ)
    (h : ∀ z ∈ T.charpoly.roots, ‖z‖ = Real.sqrt l) :
    ‖T.trace‖ ≤ (n : ℝ) * Real.sqrt l := by
  have hcard : T.charpoly.roots.card = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]
    simp
  rw [Matrix.trace_eq_sum_roots_charpoly]
  have := norm_multiset_sum_le_card_mul T.charpoly.roots (Real.sqrt l) (fun x hx => (h x hx).le)
  rw [hcard] at this
  exact this

end RPAlgebra

#print axioms RPAlgebra.rp_quadratic_roots_norm
#print axioms RPAlgebra.rp_abs_le_of_roots
#print axioms RPAlgebra.rp_iff
#print axioms RPAlgebra.abs_le_of_frobenius
#print axioms RPAlgebra.abs_le_of_char_root
#print axioms RPAlgebra.norm_multiset_sum_le_card_mul
#print axioms RPAlgebra.trace_norm_le
