import StageA4o

/-!
# EDd1.lean : the trivial spectral bound on the actual `EY` and `Tl`

STATUS: new in branch `euler-spectral-proof`.  Compiled in the cloud container against the `StageA4o` olean before
being pushed (see the commit message / run log).  Every theorem below carries a `#print axioms`.

## What this file proves (all unconditional, from the committed corpus)
1. `hn_prime_card` : for an odd prime `l`, `(Section75a.Hn l).ncard = 24 * (l + 1)`.
   This is `Section79b.h_eq` (Jacobi/Hurwitz count, already in `StageA4o`) specialised to `sg l = sigma_1 l = l + 1`.
2. `Tn_norm_le` : the normalised Hecke operator `SectionA4g.Tn` (= `U / 24`) is a contraction up to the factor
   `sg n`: `|Tn f y| <= sg n * B` whenever `|f z| <= B` for all `z`.
3. `Tl_eig_norm_le` : on the actual `EY`, if `Tl l f = mu f`, `f != 0`, `l` admissible, then `|mu| <= sg l`.
4. `trivial_bound` : for `l` prime and admissible, real `mu`: `|mu| <= l + 1`.

## What this file does NOT prove
`RPEigenAt` asks for `|mu| <= 2 * sqrt l` for `f` orthogonal to `oneY` and `chiE`.  The bound here is `l + 1`, which is
strictly weaker for every `l >= 2`.  Nothing in this file uses or establishes the orthogonality hypotheses.  `RPEigenAt`
remains OPEN.
-/

namespace EDd1
open SectionA4l SectionA4m SectionA4m2 SectionA4n SectionA4o

theorem hn_prime_card (l : ℕ) (hl : l.Prime) (hodd : l % 2 = 1) :
    (Section75a.Hn l).ncard = 24 * (l + 1) := by
  rw [Section79b.h_eq l hodd]
  have h : Section79a.sg l = l + 1 := by
    simp [Section79a.sg, ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors hl]
  rw [h]

variable (p : ℕ) [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (xs ys : ZMod p) (hxy : xs ^ 2 + ys ^ 2 = -1)

theorem Tn_norm_le (n : ℕ) (hn : n % 2 = 1) (hpn : ¬ p ∣ n)
    (f : SectionA3b.Yp p h2 xs ys hxy → ℂ) (B : ℝ) (hB : ∀ z, ‖f z‖ ≤ B)
    (y : SectionA3b.Yp p h2 xs ys hxy) :
    ‖SectionA4g.Tn p h2 xs ys hxy n hpn f y‖ ≤ (Section79a.sg n : ℝ) * B := by
  classical
  refine Quotient.inductionOn y (fun g => ?_)
  simp only [SectionA4g.Tn]
  rw [SectionA4e.U_mk, norm_div]
  have hcard : (((Section77a.Hn_finite n).toFinset.card : ℕ) : ℝ) = 24 * (Section79a.sg n : ℝ) := by
    have h := Section79b.h_eq n hn
    rw [Set.ncard_eq_toFinset_card _ (Section77a.Hn_finite n)] at h
    exact_mod_cast h
  have h1 := norm_sum_le (Section77a.Hn_finite n).toFinset
    (fun x => f (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2 xs ys hxy))
      (SectionA4e.rhoT p xs ys x * g)))
  have h2' : ∑ x ∈ (Section77a.Hn_finite n).toFinset,
      ‖f (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2 xs ys hxy))
        (SectionA4e.rhoT p xs ys x * g))‖ ≤ (Section77a.Hn_finite n).toFinset.card • B :=
    Finset.sum_le_card_nsmul _ _ _ (fun x _ => hB _)
  rw [nsmul_eq_mul, hcard] at h2'
  have h24 : ‖(24 : ℂ)‖ = 24 := by simp
  rw [h24, div_le_iff₀ (by norm_num)]
  nlinarith [h1, h2']

open Classical in
theorem Tl_eig_norm_le (l : ℕ) (hl : Adm p l) (μ : ℂ) (f : EY p h2 xs ys hxy) (hf : f ≠ 0)
    (hT : Tl p h2 xs ys hxy l f = μ • f) : ‖μ‖ ≤ (Section79a.sg l : ℝ) := by
  have hex : ∃ y, f.ofLp y ≠ 0 := by
    by_contra hcon
    apply hf
    ext y
    by_contra hy
    exact hcon ⟨y, by simpa using hy⟩
  obtain ⟨y1, hy1⟩ := hex
  haveI : Nonempty (SectionA3b.Yp p h2 xs ys hxy) := ⟨y1⟩
  obtain ⟨y0, hy0⟩ := Finite.exists_max (fun y => ‖f.ofLp y‖)
  have hpos : 0 < ‖f.ofLp y0‖ := lt_of_lt_of_le (norm_pos_iff.2 hy1) (hy0 y1)
  have h1 : ‖(Tl p h2 xs ys hxy l f).ofLp y0‖ ≤ (Section79a.sg l : ℝ) * ‖f.ofLp y0‖ := by
    rw [Tl_apply p h2 xs ys hxy l hl f y0]
    exact Tn_norm_le p h2 xs ys hxy l (Nat.odd_iff.1 hl.1) hl.2 f.ofLp ‖f.ofLp y0‖ hy0 y0
  rw [hT] at h1
  simp only [PiLp.smul_apply, smul_eq_mul, norm_mul] at h1
  exact le_of_mul_le_mul_right h1 hpos

open Classical in
theorem trivial_bound (l : ℕ) (hl : l.Prime) (hA : Adm p l) (μ : ℝ) (f : EY p h2 xs ys hxy)
    (hf : f ≠ 0) (hT : Tl p h2 xs ys hxy l f = (μ : ℂ) • f) : |μ| ≤ (l : ℝ) + 1 := by
  have h := Tl_eig_norm_le p h2 xs ys hxy l hA (μ : ℂ) f hf hT
  have hsg : Section79a.sg l = l + 1 := by
    simp [Section79a.sg, ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors hl]
  rw [hsg] at h
  simpa using h

end EDd1

#print axioms EDd1.hn_prime_card
#print axioms EDd1.Tn_norm_le
#print axioms EDd1.Tl_eig_norm_le
#print axioms EDd1.trivial_bound
