import EDd1

/-!
# EDd2.lean : the equality case of the trivial Hecke bound, on the actual quaternionic Hecke graph on `Y_p`

PROVED here (unconditional, from the committed corpus):
* `eq_case_aux` : a complex "variance" lemma.  If `v_i` have norm `<= M`, their sum is `N * a` and `‖a‖ = M`,
  then every `v_i = a`.
* `eq_case_local` : if `Tl n f = mu f`, `f != 0`, `‖mu‖ = sg n`, and `y0 = [g]` maximises `‖f‖` on `Y_p`, then for
  EVERY `x` in `Hn n`:  `f [rhoT x * g] = (mu / sg n) * f y0`.   (Equality in the triangle inequality of `EDd1.Tn_norm_le`
  forces all `24 * sg n` neighbours of a maximal vertex to carry the same value, `mu/sg n` times the value there.)
* `eq_case_neighbor_max` : in particular every neighbour of a maximal vertex is again a maximal vertex.

NOT proved here (see the commit message and the report): that this propagation reaches all of `Y_p` (equivalently that
`<Gam, rhoT (Hn n)>` contains `ker chi`).  Without it nothing here shows `|mu| < sg n` on the orthogonal complement of
`oneY` and `chiE`.  `RPEigenAt` remains OPEN.
-/

namespace EDd2
open SectionA4l SectionA4m SectionA4m2 SectionA4n SectionA4o

theorem eq_case_aux {ι : Type*} (s : Finset ι) (v : ι → ℂ) (M : ℝ) (a : ℂ)
    (hM : ∀ i ∈ s, ‖v i‖ ≤ M) (hsum : ∑ i ∈ s, v i = (s.card : ℂ) * a) (ha : ‖a‖ = M) :
    ∀ i ∈ s, v i = a := by
  have hterm : ∀ i ∈ s, Complex.normSq (v i - a)
      = ‖v i‖ ^ 2 + ‖a‖ ^ 2 - 2 * (v i * (starRingEnd ℂ) a).re := by
    intro i _
    rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have hR : ∑ i ∈ s, (v i * (starRingEnd ℂ) a).re = (s.card : ℝ) * ‖a‖ ^ 2 := by
    rw [← Complex.re_sum, ← Finset.sum_mul, hsum, mul_assoc, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hsq : ∑ i ∈ s, ‖v i‖ ^ 2 ≤ (s.card : ℝ) * M ^ 2 := by
    have : ∑ i ∈ s, ‖v i‖ ^ 2 ≤ s.card • (M ^ 2) :=
      Finset.sum_le_card_nsmul _ _ _ (fun i hi =>
        pow_le_pow_left₀ (norm_nonneg _) (hM i hi) 2)
    simpa [nsmul_eq_mul] using this
  have hsumzero : ∑ i ∈ s, Complex.normSq (v i - a) ≤ 0 := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hR]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [ha] at *
    nlinarith [hsq]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Complex.normSq_nonneg (v i - a))).1
    (le_antisymm hsumzero (Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)))
  intro i hi
  have := h0 i hi
  rw [Complex.normSq_eq_zero, sub_eq_zero] at this
  exact this

variable (p : ℕ) [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (xs ys : ZMod p) (hxy : xs ^ 2 + ys ^ 2 = -1)

open Classical in
theorem eq_case_local (n : ℕ) (hA : Adm p n) (μ : ℂ) (f : EY p h2 xs ys hxy)
    (hT : Tl p h2 xs ys hxy n f = μ • f) (hμ : ‖μ‖ = (Section79a.sg n : ℝ))
    (y0 : SectionA3b.Yp p h2 xs ys hxy) (hy0 : ∀ y, ‖f.ofLp y‖ ≤ ‖f.ofLp y0‖)
    (g : SectionA2.PGL2 p)
    (hg : Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2 xs ys hxy)) g = y0) :
    ∀ x ∈ Section75a.Hn n,
      f.ofLp (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2 xs ys hxy))
        (SectionA4e.rhoT p xs ys x * g)) = (μ / (Section79a.sg n : ℝ)) * f.ofLp y0 := by
  have hn1 : n % 2 = 1 := Nat.odd_iff.1 hA.1
  have hn0 : n ≠ 0 := by omega
  have hσ : 0 < Section79a.sg n := by
    unfold Section79a.sg
    rw [ArithmeticFunction.sigma_one_apply]
    exact Finset.sum_pos (fun d hd => Nat.pos_of_mem_divisors hd) ⟨n, Nat.mem_divisors_self n hn0⟩
  have hσR : (0 : ℝ) < Section79a.sg n := by exact_mod_cast hσ
  have hcard : (((Section77a.Hn_finite n).toFinset.card : ℕ) : ℂ) = 24 * (Section79a.sg n : ℂ) := by
    have h := Section79b.h_eq n hn1
    rw [Set.ncard_eq_toFinset_card _ (Section77a.Hn_finite n)] at h
    exact_mod_cast h
  have hsumU : ∑ x ∈ (Section77a.Hn_finite n).toFinset,
      f.ofLp (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2 xs ys hxy))
        (SectionA4e.rhoT p xs ys x * g)) = 24 * (μ * f.ofLp y0) := by
    have h1 : (Tl p h2 xs ys hxy n f).ofLp y0 = μ * f.ofLp y0 := by
      rw [hT]; simp
    rw [Tl_apply p h2 xs ys hxy n hA f y0, ← hg] at h1
    simp only [SectionA4g.Tn] at h1
    rw [SectionA4e.U_mk] at h1
    rw [← hg]
    field_simp at h1
    linear_combination h1
  have hM : ∀ x ∈ (Section77a.Hn_finite n).toFinset,
      ‖f.ofLp (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2 xs ys hxy))
        (SectionA4e.rhoT p xs ys x * g))‖ ≤ ‖f.ofLp y0‖ := fun x _ => hy0 _
  have ha : ‖(μ / (Section79a.sg n : ℝ)) * f.ofLp y0‖ = ‖f.ofLp y0‖ := by
    rw [norm_mul, norm_div, hμ]
    simp [hσR.ne']
  have hsum' : ∑ x ∈ (Section77a.Hn_finite n).toFinset,
      f.ofLp (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2 xs ys hxy))
        (SectionA4e.rhoT p xs ys x * g))
      = (((Section77a.Hn_finite n).toFinset.card : ℕ) : ℂ) * ((μ / (Section79a.sg n : ℝ)) * f.ofLp y0) := by
    rw [hsumU, hcard]
    have : (Section79a.sg n : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
    push_cast
    field_simp
  intro x hx
  exact eq_case_aux _ _ _ _ hM hsum' ha x ((Set.Finite.mem_toFinset _).2 hx)

open Classical in
theorem eq_case_neighbor_max (n : ℕ) (hA : Adm p n) (μ : ℂ) (f : EY p h2 xs ys hxy)
    (hT : Tl p h2 xs ys hxy n f = μ • f) (hμ : ‖μ‖ = (Section79a.sg n : ℝ))
    (y0 : SectionA3b.Yp p h2 xs ys hxy) (hy0 : ∀ y, ‖f.ofLp y‖ ≤ ‖f.ofLp y0‖)
    (g : SectionA2.PGL2 p)
    (hg : Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2 xs ys hxy)) g = y0) :
    ∀ x ∈ Section75a.Hn n,
      ‖f.ofLp (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2 xs ys hxy))
        (SectionA4e.rhoT p xs ys x * g))‖ = ‖f.ofLp y0‖ := by
  intro x hx
  have hn1 : n % 2 = 1 := Nat.odd_iff.1 hA.1
  have hn0 : n ≠ 0 := by omega
  have hσ : 0 < Section79a.sg n := by
    unfold Section79a.sg
    rw [ArithmeticFunction.sigma_one_apply]
    exact Finset.sum_pos (fun d hd => Nat.pos_of_mem_divisors hd) ⟨n, Nat.mem_divisors_self n hn0⟩
  have hσR : (0 : ℝ) < Section79a.sg n := by exact_mod_cast hσ
  rw [eq_case_local p h2 xs ys hxy n hA μ f hT hμ y0 hy0 g hg x hx, norm_mul, norm_div, hμ]
  simp [hσR.ne']

end EDd2

#print axioms EDd2.eq_case_aux
#print axioms EDd2.eq_case_local
#print axioms EDd2.eq_case_neighbor_max
