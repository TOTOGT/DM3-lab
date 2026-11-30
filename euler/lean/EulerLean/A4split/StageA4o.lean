import StageA4n

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open SectionA4l SectionA4m SectionA4m2 SectionA4n

namespace SectionA4o

variable (p : ℕ) [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (xs ys : ZMod p) (hxy : xs ^ 2 + ys ^ 2 = -1)
variable [Fintype (SectionA2.PGL2 p)] [Fintype (SectionA2.PGL2 p ⧸ SectionA3b.Gam p h2 xs ys hxy)]
  [Fintype (SectionA3b.Gam p h2 xs ys hxy)]

/-- the coset of g in Y_p -/
noncomputable abbrev mkY (g : SectionA2.PGL2 p) : SectionA3b.Yp p h2 xs ys hxy :=
  Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2 xs ys hxy)) g

theorem mkY_eq_iff (a b : SectionA2.PGL2 p) :
    mkY p h2 xs ys hxy a = mkY p h2 xs ys hxy b ↔ b * a⁻¹ ∈ SectionA3b.Gam p h2 xs ys hxy := by
  constructor
  · intro h; exact QuotientGroup.rightRel_apply.1 (Quotient.exact h)
  · intro h; exact Quotient.sound (QuotientGroup.rightRel_apply.2 h)

/-- right translation on Y_p = Gamma \ G -/
noncomputable def rt (k : SectionA2.PGL2 p) :
    SectionA3b.Yp p h2 xs ys hxy → SectionA3b.Yp p h2 xs ys hxy :=
  Quotient.lift (fun g => mkY p h2 xs ys hxy (g * k)) (by
    intro a b hab
    apply Quotient.sound
    have h := QuotientGroup.rightRel_apply.1 hab
    exact QuotientGroup.rightRel_apply.2 (by simpa [mul_inv_rev, mul_assoc] using h))

theorem rt_mk (k g : SectionA2.PGL2 p) :
    rt p h2 xs ys hxy k (mkY p h2 xs ys hxy g) = mkY p h2 xs ys hxy (g * k) := rfl

theorem rt_rt (k l : SectionA2.PGL2 p) (y : SectionA3b.Yp p h2 xs ys hxy) :
    rt p h2 xs ys hxy l (rt p h2 xs ys hxy k y) = rt p h2 xs ys hxy (k * l) y := by
  refine Quotient.inductionOn y (fun g => ?_)
  show mkY p h2 xs ys hxy (g * k * l) = mkY p h2 xs ys hxy (g * (k * l))
  rw [mul_assoc]

theorem rt_one (y : SectionA3b.Yp p h2 xs ys hxy) : rt p h2 xs ys hxy 1 y = y := by
  refine Quotient.inductionOn y (fun g => ?_)
  show mkY p h2 xs ys hxy (g * 1) = mkY p h2 xs ys hxy g
  rw [mul_one]

/-- right translation as a permutation -/
noncomputable def rtEquiv (k : SectionA2.PGL2 p) :
    SectionA3b.Yp p h2 xs ys hxy ≃ SectionA3b.Yp p h2 xs ys hxy where
  toFun := rt p h2 xs ys hxy k
  invFun := rt p h2 xs ys hxy k⁻¹
  left_inv y := by rw [rt_rt, mul_inv_cancel, rt_one]
  right_inv y := by rw [rt_rt, inv_mul_cancel, rt_one]

open Classical in
/-- the image of a subgroup K of PGL2(F_p) in Y_p -/
noncomputable def OK (K : Subgroup (SectionA2.PGL2 p)) : Finset (SectionA3b.Yp p h2 xs ys hxy) :=
  Finset.univ.filter (fun y => ∃ k ∈ K, mkY p h2 xs ys hxy k = y)

theorem mem_OK (K : Subgroup (SectionA2.PGL2 p)) (y : SectionA3b.Yp p h2 xs ys hxy) :
    y ∈ OK p h2 xs ys hxy K ↔ ∃ k ∈ K, mkY p h2 xs ys hxy k = y := by
  classical
  simp [OK]

/-- the image of K is invariant under right translation by K -/
theorem rt_mem_OK (K : Subgroup (SectionA2.PGL2 p)) (k : SectionA2.PGL2 p) (hk : k ∈ K)
    (y : SectionA3b.Yp p h2 xs ys hxy) :
    rt p h2 xs ys hxy k y ∈ OK p h2 xs ys hxy K ↔ y ∈ OK p h2 xs ys hxy K := by
  refine Quotient.inductionOn y (fun g => ?_)
  rw [mem_OK, mem_OK]
  constructor
  · rintro ⟨k', hk', e⟩
    refine ⟨k' * k⁻¹, K.mul_mem hk' (K.inv_mem hk), ?_⟩
    rw [rt_mk] at e
    rw [mkY_eq_iff] at e ⊢
    simpa [mul_inv_rev, mul_assoc] using e
  · rintro ⟨k', hk', e⟩
    refine ⟨k' * k, K.mul_mem hk' hk, ?_⟩
    rw [rt_mk, mkY_eq_iff]
    rw [mkY_eq_iff] at e
    simpa [mul_inv_rev, mul_assoc] using e


theorem chiY_rt (k : SectionA2.PGL2 p) (y : SectionA3b.Yp p h2 xs ys hxy) :
    SectionA4k.chiY p h2 xs ys hxy (rt p h2 xs ys hxy k y)
      = (((SectionA4k.chiP p k : ℤˣ) : ℤ) : ℂ) * SectionA4k.chiY p h2 xs ys hxy y := by
  refine Quotient.inductionOn y (fun g => ?_)
  show SectionA4k.chiY p h2 xs ys hxy (mkY p h2 xs ys hxy (g * k)) = _
  rw [SectionA4k.chiY_mk, SectionA4k.chiY_mk, map_mul]
  push_cast; ring

/-- PIECE 2 (hchiO): if K contains an element of non-square determinant (chi = -1), chi sums to zero on the image of K. -/
theorem sum_chi_OK (K : Subgroup (SectionA2.PGL2 p)) (k₀ : SectionA2.PGL2 p) (hk₀ : k₀ ∈ K)
    (hchi : ((SectionA4k.chiP p k₀ : ℤˣ) : ℤ) = -1) :
    ∑ y ∈ OK p h2 xs ys hxy K, SectionA4k.chiY p h2 xs ys hxy y = 0 := by
  have h1 : ∑ y ∈ OK p h2 xs ys hxy K, SectionA4k.chiY p h2 xs ys hxy (rt p h2 xs ys hxy k₀ y)
      = ∑ y ∈ OK p h2 xs ys hxy K, SectionA4k.chiY p h2 xs ys hxy y :=
    Finset.sum_equiv (rtEquiv p h2 xs ys hxy k₀)
      (fun y => by simp only [rtEquiv, Equiv.coe_fn_mk]; exact (rt_mem_OK p h2 xs ys hxy K k₀ hk₀ y).symm)
      (fun y _ => rfl)
  have h2' : ∑ y ∈ OK p h2 xs ys hxy K, SectionA4k.chiY p h2 xs ys hxy (rt p h2 xs ys hxy k₀ y)
      = - ∑ y ∈ OK p h2 xs ys hxy K, SectionA4k.chiY p h2 xs ys hxy y := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [chiY_rt, hchi]; push_cast; ring
  have : ∑ y ∈ OK p h2 xs ys hxy K, SectionA4k.chiY p h2 xs ys hxy y
      = - ∑ y ∈ OK p h2 xs ys hxy K, SectionA4k.chiY p h2 xs ys hxy y := h1.symm.trans h2'
  have h3 : (2 : ℂ) * ∑ y ∈ OK p h2 xs ys hxy K, SectionA4k.chiY p h2 xs ys hxy y = 0 := by
    linear_combination this
  exact (mul_eq_zero.1 h3).resolve_left two_ne_zero

/-- T_n commutes with right translation: it preserves right-k-invariance of the function it is applied to. -/
theorem Tn_rt (n : ℕ) (hn : ¬ p ∣ n) (k : SectionA2.PGL2 p)
    (f : SectionA3b.Yp p h2 xs ys hxy → ℂ) (hf : ∀ z, f (rt p h2 xs ys hxy k z) = f z)
    (y : SectionA3b.Yp p h2 xs ys hxy) :
    SectionA4g.Tn p h2 xs ys hxy n hn f (rt p h2 xs ys hxy k y) = SectionA4g.Tn p h2 xs ys hxy n hn f y := by
  refine Quotient.inductionOn y (fun g => ?_)
  rw [rt_mk]
  unfold SectionA4g.Tn
  rw [SectionA4e.U_mk, SectionA4e.U_mk]
  have : ∀ x ∈ (Section77a.Hn_finite n).toFinset,
      f (mkY p h2 xs ys hxy (SectionA4e.rhoT p xs ys x * (g * k)))
        = f (mkY p h2 xs ys hxy (SectionA4e.rhoT p xs ys x * g)) := by
    intro x _
    rw [← mul_assoc]
    exact hf (mkY p h2 xs ys hxy (SectionA4e.rhoT p xs ys x * g))
  rw [Finset.sum_congr rfl this]


open Classical in
/-- PIECE 1 (hconst): T_m 1_{O_K} is constant on O_K (it equals its value at the identity coset). -/
theorem const_OK (K : Subgroup (SectionA2.PGL2 p)) (m : ℕ) (hm : ¬ p ∣ m)
    (y : SectionA3b.Yp p h2 xs ys hxy) (hy : y ∈ OK p h2 xs ys hxy K) :
    TR p h2 xs ys hxy m hm (fun z => if z ∈ OK p h2 xs ys hxy K then (1 : ℝ) else 0) y
      = TR p h2 xs ys hxy m hm (fun z => if z ∈ OK p h2 xs ys hxy K then (1 : ℝ) else 0)
          (mkY p h2 xs ys hxy 1) := by
  obtain ⟨k, hk, rfl⟩ := (mem_OK p h2 xs ys hxy K y).1 hy
  have hrt : mkY p h2 xs ys hxy k = rt p h2 xs ys hxy k (mkY p h2 xs ys hxy 1) := by
    rw [rt_mk, one_mul]
  have hinv : ∀ z, (fun w => (((if w ∈ OK p h2 xs ys hxy K then (1 : ℝ) else 0 : ℝ)) : ℂ))
      (rt p h2 xs ys hxy k z) = (fun w => (((if w ∈ OK p h2 xs ys hxy K then (1 : ℝ) else 0 : ℝ)) : ℂ)) z := by
    intro z
    simp only [rt_mem_OK p h2 xs ys hxy K k hk z]
  simp only [TR, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hrt, Tn_rt p h2 xs ys hxy m hm k _ hinv]

open Classical in
/-- STAGE A4o.  For ANY subgroup K of PGL2(F_p) containing an element k0 of non-square determinant, the one-vector bound
(3.8) holds for the indicator of the image O_K of K in Y_p, with y0 the identity coset, GIVEN the prime case. -/
theorem pointwise_OK
    (hprime : ∀ l : ℕ, l.Prime → Adm p l → ∀ f : EY p h2 xs ys hxy,
      inner ℂ (oneY p h2 xs ys hxy) f = 0 → inner ℂ (chiE p h2 xs ys hxy) f = 0 →
      ‖Tl p h2 xs ys hxy l f‖ ≤ 2 * Real.sqrt l * ‖f‖)
    (m : ℕ) (hm : Adm p m) (K : Subgroup (SectionA2.PGL2 p)) (k₀ : SectionA2.PGL2 p) (hk₀ : k₀ ∈ K)
    (hchi : ((SectionA4k.chiP p k₀ : ℤˣ) : ℤ) = -1) :
    TR p h2 xs ys hxy m hm.2 (fun z => if z ∈ OK p h2 xs ys hxy K then (1 : ℝ) else 0) (mkY p h2 xs ys hxy 1)
      ≤ (Section79a.sg m : ℝ) * (((OK p h2 xs ys hxy K).card : ℝ) / (Fintype.card (SectionA3b.Yp p h2 xs ys hxy) : ℝ))
        + ((ArithmeticFunction.sigma 0 m : ℕ) : ℝ) * Real.sqrt m
          * (1 - ((OK p h2 xs ys hxy K).card : ℝ) / (Fintype.card (SectionA3b.Yp p h2 xs ys hxy) : ℝ)) :=
  pointwise_Yp p h2 xs ys hxy hprime m hm (OK p h2 xs ys hxy K) (mkY p h2 xs ys hxy 1)
    ((mem_OK p h2 xs ys hxy K _).2 ⟨1, K.one_mem, rfl⟩)
    (fun y hy => const_OK p h2 xs ys hxy K m hm.2 y hy)
    (sum_chi_OK p h2 xs ys hxy K k₀ hk₀ hchi)


/-- the Hurwitz quaternion c + d i -/
def qci (c d : ℕ) : Quaternion ℚ := ⟨(c : ℚ), (d : ℚ), 0, 0⟩
/-- the Hurwitz quaternion j -/
def qj : Quaternion ℚ := ⟨0, 0, 1, 0⟩

theorem qci_mem (c d : ℕ) : qci c d ∈ Section75a.Hn (c ^ 2 + d ^ 2) := by
  refine ⟨Or.inl ⟨c, d, 0, 0, by simp [qci], by simp [qci], by simp [qci], by simp [qci]⟩, ?_⟩
  simp [qci, Quaternion.normSq_def']

/-- The paper's group K_p = <C_p, rho_p(j)>, where C_p = {[c + d i]}.  (Defined as a subgroup closure; that this equals
C_p ∪ C_p rho_p(j), of order 2(p+1), is NOT proved here.) -/
noncomputable def Kp : Subgroup (SectionA2.PGL2 p) :=
  Subgroup.closure ({g | ∃ c d : ℕ, g = SectionA4e.rhoT p xs ys (qci c d)} ∪ {SectionA4e.rhoT p xs ys qj})

include h2 hxy in
/-- K_p contains an element of non-square determinant -/
theorem Kp_has_nonsquare :
    ∃ k₀ ∈ Kp p xs ys, ((SectionA4k.chiP p k₀ : ℤˣ) : ℤ) = -1 := by
  obtain ⟨m, hm, hq⟩ := exists_nonres p h2
  obtain ⟨x, y, hxy2⟩ := ZMod.sq_add_sq p (m : ZMod p)
  have hnum : ((x.val ^ 2 + y.val ^ 2 : ℕ) : ZMod p) = (m : ZMod p) := by
    push_cast; simp [ZMod.natCast_zmod_val, hxy2]
  have hpn : ¬ p ∣ x.val ^ 2 + y.val ^ 2 := by
    intro hd
    have := (ZMod.natCast_eq_zero_iff _ p).2 hd
    rw [hnum] at this
    exact hm.2 ((ZMod.natCast_eq_zero_iff m p).1 this)
  refine ⟨SectionA4e.rhoT p xs ys (qci x.val y.val), Subgroup.subset_closure (Or.inl ⟨_, _, rfl⟩), ?_⟩
  rw [SectionA4k.chiP_rhoT p h2 xs ys hxy (qci_mem x.val y.val) hpn, hnum, hq]

open Classical in
include h2 hxy in
/-- STAGE A4o, concrete: the one-vector bound (3.8) for the paper's O_p = image of K_p, given the prime case. -/
theorem pointwise_Kp
    (hprime : ∀ l : ℕ, l.Prime → Adm p l → ∀ f : EY p h2 xs ys hxy,
      inner ℂ (oneY p h2 xs ys hxy) f = 0 → inner ℂ (chiE p h2 xs ys hxy) f = 0 →
      ‖Tl p h2 xs ys hxy l f‖ ≤ 2 * Real.sqrt l * ‖f‖)
    (m : ℕ) (hm : Adm p m) :
    TR p h2 xs ys hxy m hm.2 (fun z => if z ∈ OK p h2 xs ys hxy (Kp p xs ys) then (1 : ℝ) else 0)
        (mkY p h2 xs ys hxy 1)
      ≤ (Section79a.sg m : ℝ) * (((OK p h2 xs ys hxy (Kp p xs ys)).card : ℝ)
            / (Fintype.card (SectionA3b.Yp p h2 xs ys hxy) : ℝ))
        + ((ArithmeticFunction.sigma 0 m : ℕ) : ℝ) * Real.sqrt m
          * (1 - ((OK p h2 xs ys hxy (Kp p xs ys)).card : ℝ)
            / (Fintype.card (SectionA3b.Yp p h2 xs ys hxy) : ℝ)) := by
  obtain ⟨k₀, hk₀, hchi⟩ := Kp_has_nonsquare p h2 xs ys hxy
  exact pointwise_OK p h2 xs ys hxy hprime m hm (Kp p xs ys) k₀ hk₀ hchi

end SectionA4o

#print axioms SectionA4o.pointwise_OK
#print axioms SectionA4o.Kp_has_nonsquare
#print axioms SectionA4o.pointwise_Kp
