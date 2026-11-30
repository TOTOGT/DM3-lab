import StageA4m
import Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open SectionA4l SectionA4m SectionA4m2

namespace SectionA4n

variable (p : ℕ) [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (xs ys : ZMod p) (hxy : xs ^ 2 + ys ^ 2 = -1)
variable [Fintype (SectionA2.PGL2 p)] [Fintype (SectionA2.PGL2 p ⧸ SectionA3b.Gam p h2 xs ys hxy)]
  [Fintype (SectionA3b.Gam p h2 xs ys hxy)]

theorem sg_pos (m : ℕ) (hm : m ≠ 0) : 0 < Section79a.sg m := by
  unfold Section79a.sg
  rw [ArithmeticFunction.sigma_one_apply]
  exact Finset.sum_pos (fun d hd => Nat.pos_of_mem_divisors hd) ⟨m, Nat.mem_divisors_self m hm⟩

/-- the normalised operator is self-adjoint for the counting inner product (function form) -/
theorem Tn_adj (n : ℕ) (hn : ¬ p ∣ n) (f g : SectionA3b.Yp p h2 xs ys hxy → ℂ) :
    ∑ y, SectionA4g.Tn p h2 xs ys hxy n hn f y * (starRingEnd ℂ) (g y)
      = ∑ y, f y * (starRingEnd ℂ) (SectionA4g.Tn p h2 xs ys hxy n hn g y) := by
  have e := SectionA4f.U_adj p h2 xs ys hxy n hn f g
  unfold SectionA4g.Tn
  have c24 : (starRingEnd ℂ) (24 : ℂ) = 24 := map_ofNat (starRingEnd ℂ) 24
  have cdiv : ∀ x : ℂ, (starRingEnd ℂ) (x / 24) = (starRingEnd ℂ) x / 24 := fun x => by rw [map_div₀, c24]
  simp only [cdiv]
  have l1 : ∑ x, SectionA4e.U p h2 xs ys hxy n hn f x / 24 * (starRingEnd ℂ) (g x)
      = (∑ x, SectionA4e.U p h2 xs ys hxy n hn f x * (starRingEnd ℂ) (g x)) / 24 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun x _ => by ring)
  have l2 : ∑ x, f x * ((starRingEnd ℂ) (SectionA4e.U p h2 xs ys hxy n hn g x) / 24)
      = (∑ x, f x * (starRingEnd ℂ) (SectionA4e.U p h2 xs ys hxy n hn g x)) / 24 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [l1, l2, e]

include h2 in
/-- there is an admissible index m with (m/p) = -1 -/
theorem exists_nonres : ∃ m : ℕ, Adm p m ∧ quadraticChar (ZMod p) (m : ZMod p) = -1 := by
  have hp2 : p ≠ 2 := by
    rintro rfl; exact h2 rfl
  have hrc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hrc
  have hpodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by simp⟩
  by_cases hr : Odd a.val
  · refine ⟨a.val, ⟨hr, ?_⟩, ?_⟩
    · intro hd
      apply ha0
      have := (ZMod.natCast_eq_zero_iff a.val p).2 hd
      simpa using this
    · rw [ZMod.natCast_zmod_val]; exact quadraticChar_neg_one_iff_not_isSquare.2 ha
  · have hre : Even a.val := Nat.not_odd_iff_even.1 hr
    refine ⟨a.val + p, ⟨hre.add_odd hpodd, ?_⟩, ?_⟩
    · intro hd
      apply ha0
      have := (ZMod.natCast_eq_zero_iff (a.val + p) p).2 hd
      simpa using this
    · have : ((a.val + p : ℕ) : ZMod p) = a := by simp
      rw [this]; exact quadraticChar_neg_one_iff_not_isSquare.2 ha

/-- the character chi has total sum zero on Y_p -/
theorem sum_chi : ∑ y, SectionA4k.chiY p h2 xs ys hxy y = 0 := by
  obtain ⟨m, hm, hq⟩ := exists_nonres p h2
  have hmo : m % 2 = 1 := Nat.odd_iff.1 hm.1
  have hreal : ∀ y, (starRingEnd ℂ) (SectionA4k.chiY p h2 xs ys hxy y) = SectionA4k.chiY p h2 xs ys hxy y := by
    intro y
    refine Quotient.inductionOn y (fun g => ?_)
    rw [SectionA4k.chiY_mk]; simp
  have e := Tn_adj p h2 xs ys hxy m hm.2 (fun _ => (1 : ℂ)) (SectionA4k.chiY p h2 xs ys hxy)
  simp only [SectionA4j.Tn_const p h2 xs ys hxy m hmo hm.2, SectionA4k.Tn_chi p h2 xs ys hxy m hmo hm.2,
    hq, hreal, map_mul, map_natCast] at e
  have hs : (Section79a.sg m : ℂ) ≠ 0 := by exact_mod_cast (sg_pos m (by rintro rfl; exact absurd hmo (by decide))).ne'
  push_cast at e
  simp only [map_neg, map_one, one_mul, ← Finset.mul_sum, mul_neg, mul_one] at e
  have h3 : (Section79a.sg m : ℂ) * ∑ y, SectionA4k.chiY p h2 xs ys hxy y = 0 := by linear_combination e / 2
  exact (mul_eq_zero.1 h3).resolve_left hs


/-- real-valued version of T_m, via the real part -/
noncomputable def TR (m : ℕ) (hm : ¬ p ∣ m) :
    (SectionA3b.Yp p h2 xs ys hxy → ℝ) →ₗ[ℝ] (SectionA3b.Yp p h2 xs ys hxy → ℝ) where
  toFun g := fun y => (SectionA4g.Tn p h2 xs ys hxy m hm (fun z => (g z : ℂ)) y).re
  map_add' g1 g2 := by
    funext y
    have := Tn_add' p h2 xs ys hxy m hm (fun z => (g1 z : ℂ)) (fun z => (g2 z : ℂ)) y
    simp only [Pi.add_apply]
    have e : (fun z => ((g1 z + g2 z : ℝ) : ℂ)) = fun z => (g1 z : ℂ) + (g2 z : ℂ) := by funext z; simp
    rw [e, this]; simp
  map_smul' c g := by
    funext y
    have := Tn_smul' p h2 xs ys hxy m hm (c : ℂ) (fun z => (g z : ℂ)) y
    have e : (fun z => ((c * g z : ℝ) : ℂ)) = fun z => (c : ℂ) * (g z : ℂ) := by funext z; simp
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [e, this, Complex.re_ofReal_mul]

theorem quad_bound
    (hprime : ∀ l : ℕ, l.Prime → Adm p l → ∀ f : EY p h2 xs ys hxy,
      inner ℂ (oneY p h2 xs ys hxy) f = 0 → inner ℂ (chiE p h2 xs ys hxy) f = 0 →
      ‖Tl p h2 xs ys hxy l f‖ ≤ 2 * Real.sqrt l * ‖f‖)
    (m : ℕ) (hm : Adm p m) (h : SectionA3b.Yp p h2 xs ys hxy → ℝ)
    (hsum : ∑ y, h y = 0) (hchi : ∑ y, SectionA4k.chiY p h2 xs ys hxy y * (h y : ℂ) = 0) :
    ∑ y, h y * TR p h2 xs ys hxy m hm.2 h y
      ≤ ((ArithmeticFunction.sigma 0 m : ℕ) : ℝ) * Real.sqrt m * ∑ y, h y ^ 2 := by
  set H : EY p h2 xs ys hxy := WithLp.toLp 2 (fun y => (h y : ℂ)) with hH
  have hreal : ∀ y, (starRingEnd ℂ) (SectionA4k.chiY p h2 xs ys hxy y) = SectionA4k.chiY p h2 xs ys hxy y := by
    intro y
    refine Quotient.inductionOn y (fun g => ?_)
    rw [SectionA4k.chiY_mk]; simp
  have h1 : inner ℂ (oneY p h2 xs ys hxy) H = 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, oneY, hH, map_one, mul_one]
    rw [← Complex.ofReal_sum, hsum, Complex.ofReal_zero]
  have h2' : inner ℂ (chiE p h2 xs ys hxy) H = 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, chiE, hH, hreal]
    rw [← hchi]; exact Finset.sum_congr rfl (fun y _ => by ring)
  have key := lemma32_of_prime_case_Yp p h2 xs ys hxy hprime m hm H h1 h2'
  have hnorm : ‖H‖ ^ 2 = ∑ y, h y ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp [hH, Complex.norm_real, sq_abs]
  have hre : ∑ y, h y * TR p h2 xs ys hxy m hm.2 h y = (inner ℂ H (Tl p h2 xs ys hxy m H)).re := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Tl_apply p h2 xs ys hxy m hm]
    simp [hH, TR, mul_comm]
  have hcs : (inner ℂ H (Tl p h2 xs ys hxy m H)).re ≤ ‖H‖ * ‖Tl p h2 xs ys hxy m H‖ :=
    le_trans (Complex.re_le_norm _) (norm_inner_le_norm _ _)
  rw [hre, ← hnorm]
  calc _ ≤ ‖H‖ * ‖Tl p h2 xs ys hxy m H‖ := hcs
    _ ≤ ‖H‖ * (((ArithmeticFunction.sigma 0 m : ℕ) : ℝ) * Real.sqrt m * ‖H‖) :=
        mul_le_mul_of_nonneg_left key (norm_nonneg _)
    _ = _ := by ring


open Classical in
/-- STAGE A4n.  The one-vector pointwise bound for T_m applied to the indicator of a subset O of Y_p, GIVEN the prime
case of Lemma 3.2 (`hprime`).  Hypotheses on O: T_m 1_O is constant on O (`hconst`) and the character sums to zero on O
(`hchiO`).  Conclusion: (T_m 1_O)(y0) <= sigma(m) mu + tau(m) sqrt(m) (1 - mu), mu = |O|/|Y_p|.
Neither `hconst` nor `hchiO` is proved for any concrete O_p here. -/
theorem pointwise_Yp
    (hprime : ∀ l : ℕ, l.Prime → Adm p l → ∀ f : EY p h2 xs ys hxy,
      inner ℂ (oneY p h2 xs ys hxy) f = 0 → inner ℂ (chiE p h2 xs ys hxy) f = 0 →
      ‖Tl p h2 xs ys hxy l f‖ ≤ 2 * Real.sqrt l * ‖f‖)
    (m : ℕ) (hm : Adm p m) (O : Finset (SectionA3b.Yp p h2 xs ys hxy)) (y₀ : SectionA3b.Yp p h2 xs ys hxy)
    (hy₀ : y₀ ∈ O)
    (hconst : ∀ y ∈ O, TR p h2 xs ys hxy m hm.2 (fun z => if z ∈ O then (1 : ℝ) else 0) y
        = TR p h2 xs ys hxy m hm.2 (fun z => if z ∈ O then (1 : ℝ) else 0) y₀)
    (hchiO : ∑ y ∈ O, SectionA4k.chiY p h2 xs ys hxy y = 0) :
    TR p h2 xs ys hxy m hm.2 (fun z => if z ∈ O then (1 : ℝ) else 0) y₀
      ≤ (Section79a.sg m : ℝ) * ((O.card : ℝ) / (Fintype.card (SectionA3b.Yp p h2 xs ys hxy) : ℝ))
        + ((ArithmeticFunction.sigma 0 m : ℕ) : ℝ) * Real.sqrt m
          * (1 - (O.card : ℝ) / (Fintype.card (SectionA3b.Yp p h2 xs ys hxy) : ℝ)) := by
  have hcard : (0 : ℝ) < (Fintype.card (SectionA3b.Yp p h2 xs ys hxy) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨y₀⟩
  set μ : ℝ := (O.card : ℝ) / (Fintype.card (SectionA3b.Yp p h2 xs ys hxy) : ℝ) with hμdef
  have hμ : μ * (Fintype.card (SectionA3b.Yp p h2 xs ys hxy) : ℝ) = (O.card : ℝ) := by
    rw [hμdef]; field_simp
  have hmo : m % 2 = 1 := Nat.odd_iff.1 hm.1
  refine EulerBridge.pointwise_of_quadform (TR p h2 xs ys hxy m hm.2) (Section79a.sg m : ℝ)
    (((ArithmeticFunction.sigma 0 m : ℕ) : ℝ) * Real.sqrt m) μ O y₀ hy₀ _ (fun _ => rfl) ?_ ?_ hconst hμ ?_
  · funext y
    simp only [TR, LinearMap.coe_mk, AddHom.coe_mk]
    have : (fun z : SectionA3b.Yp p h2 xs ys hxy => (((1 : ℝ)) : ℂ)) = fun _ => (1 : ℂ) := by funext z; simp
    rw [this, SectionA4j.Tn_const p h2 xs ys hxy m hmo hm.2 y]
    simp
  · intro u v
    have e := Tn_adj p h2 xs ys hxy m hm.2 (fun z => (u z : ℂ)) (fun z => (v z : ℂ))
    have e2 := congrArg Complex.re e
    have L : ∀ y, (SectionA4g.Tn p h2 xs ys hxy m hm.2 (fun z => (u z : ℂ)) y * (starRingEnd ℂ) (v y : ℂ)).re
        = (SectionA4g.Tn p h2 xs ys hxy m hm.2 (fun z => (u z : ℂ)) y).re * v y := by
      intro y; simp [Complex.conj_ofReal]
    have R : ∀ y, ((u y : ℂ) * (starRingEnd ℂ) (SectionA4g.Tn p h2 xs ys hxy m hm.2 (fun z => (v z : ℂ)) y)).re
        = u y * (SectionA4g.Tn p h2 xs ys hxy m hm.2 (fun z => (v z : ℂ)) y).re := by
      intro y; simp
    simp only [Complex.re_sum, L, R] at e2
    exact e2.symm
  · have hsumO : ∑ y, (if y ∈ O then (1 : ℝ) else 0) = (O.card : ℝ) := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]; simp
    have hchiA : ∑ y, SectionA4k.chiY p h2 xs ys hxy y * (((if y ∈ O then (1 : ℝ) else 0 : ℝ)) : ℂ)
        = ∑ y ∈ O, SectionA4k.chiY p h2 xs ys hxy y := by
      calc _ = ∑ y, if y ∈ O then SectionA4k.chiY p h2 xs ys hxy y else 0 :=
            Finset.sum_congr rfl (fun y _ => by split_ifs <;> simp)
        _ = _ := by rw [Finset.sum_ite_mem, Finset.univ_inter]
    apply quad_bound p h2 xs ys hxy hprime m hm
    · simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hsumO]; linarith [hμ]
    · have : ∀ y, SectionA4k.chiY p h2 xs ys hxy y * (((if y ∈ O then (1 : ℝ) else 0) - μ : ℝ) : ℂ)
          = SectionA4k.chiY p h2 xs ys hxy y * (((if y ∈ O then (1 : ℝ) else 0 : ℝ)) : ℂ)
            - (μ : ℂ) * SectionA4k.chiY p h2 xs ys hxy y := by
        intro y; push_cast; ring
      simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hchiA, hchiO, sum_chi p h2 xs ys hxy]
      simp

end SectionA4n

#print axioms SectionA4n.pointwise_Yp
