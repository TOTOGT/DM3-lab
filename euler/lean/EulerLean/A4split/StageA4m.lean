import StageA4k
import StageA4m_generic

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open SectionA4l SectionA4m

namespace SectionA4m2

variable (p : ℕ) [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (xs ys : ZMod p) (hxy : xs ^ 2 + ys ^ 2 = -1)

/-- the function space on Y_p with the counting inner product -/
abbrev EY := EuclideanSpace ℂ (SectionA3b.Yp p h2 xs ys hxy)

theorem Tn_add' (n : ℕ) (hn : ¬ p ∣ n) (a b : SectionA3b.Yp p h2 xs ys hxy → ℂ)
    (y : SectionA3b.Yp p h2 xs ys hxy) :
    SectionA4g.Tn p h2 xs ys hxy n hn (fun z => a z + b z) y
      = SectionA4g.Tn p h2 xs ys hxy n hn a y + SectionA4g.Tn p h2 xs ys hxy n hn b y := by
  have e : (fun z => a z + b z) = fun z => a z - (-1) * b z := by funext z; ring
  rw [e, SectionA4h.Tn_sub]; ring

theorem Tn_smul' (n : ℕ) (hn : ¬ p ∣ n) (c : ℂ) (a : SectionA3b.Yp p h2 xs ys hxy → ℂ)
    (y : SectionA3b.Yp p h2 xs ys hxy) :
    SectionA4g.Tn p h2 xs ys hxy n hn (fun z => c * a z) y
      = c * SectionA4g.Tn p h2 xs ys hxy n hn a y := by
  have e : (fun z => c * a z) = fun z => (fun _ => (0:ℂ)) z - (-c) * a z := by funext z; ring
  rw [e, SectionA4h.Tn_sub, SectionA4h.Tn_zero]; ring

open Classical in
/-- the Hecke operator as a linear map on L^2(Y_p) (zero at inadmissible indices) -/
noncomputable def Tl (n : ℕ) : EY p h2 xs ys hxy →ₗ[ℂ] EY p h2 xs ys hxy :=
  if h : Adm p n then
    { toFun := fun f => WithLp.toLp 2 (fun y => SectionA4g.Tn p h2 xs ys hxy n h.2 f.ofLp y)
      map_add' := fun f g => by
        ext y
        simp only [PiLp.add_apply, WithLp.ofLp_add]
        exact Tn_add' p h2 xs ys hxy n h.2 f.ofLp g.ofLp y
      map_smul' := fun c f => by
        ext y
        simp only [PiLp.smul_apply, WithLp.ofLp_smul, RingHom.id_apply, smul_eq_mul]
        exact Tn_smul' p h2 xs ys hxy n h.2 c f.ofLp y }
  else 0

theorem Tl_apply (n : ℕ) (h : Adm p n) (f : EY p h2 xs ys hxy) (y : SectionA3b.Yp p h2 xs ys hxy) :
    (Tl p h2 xs ys hxy n f).ofLp y = SectionA4g.Tn p h2 xs ys hxy n h.2 f.ofLp y := by
  simp [Tl, dif_pos h]


variable [Fintype (SectionA2.PGL2 p)] [Fintype (SectionA2.PGL2 p ⧸ SectionA3b.Gam p h2 xs ys hxy)]
  [Fintype (SectionA3b.Gam p h2 xs ys hxy)]

/-- the vector 1 and the character chi, as elements of L^2(Y_p) -/
noncomputable def oneY : EY p h2 xs ys hxy := WithLp.toLp 2 (fun _ => (1 : ℂ))
noncomputable def chiE : EY p h2 xs ys hxy := WithLp.toLp 2 (SectionA4k.chiY p h2 xs ys hxy)

theorem Tl_one_eig (n : ℕ) (h : Adm p n) :
    ∃ a : ℝ, Tl p h2 xs ys hxy n (oneY p h2 xs ys hxy) = (a : ℂ) • oneY p h2 xs ys hxy := by
  refine ⟨(Section79a.sg n : ℝ), ?_⟩
  ext y
  rw [Tl_apply p h2 xs ys hxy n h]
  simp only [oneY, PiLp.smul_apply, smul_eq_mul, mul_one]
  rw [SectionA4j.Tn_const p h2 xs ys hxy n (Nat.odd_iff.1 h.1) h.2 y]
  push_cast; rfl

theorem Tl_chi_eig (n : ℕ) (h : Adm p n) :
    ∃ a : ℝ, Tl p h2 xs ys hxy n (chiE p h2 xs ys hxy) = (a : ℂ) • chiE p h2 xs ys hxy := by
  refine ⟨(Section79a.sg n : ℝ) * (quadraticChar (ZMod p) (n : ZMod p) : ℤ), ?_⟩
  ext y
  rw [Tl_apply p h2 xs ys hxy n h]
  simp only [chiE, PiLp.smul_apply, smul_eq_mul]
  rw [SectionA4k.Tn_chi p h2 xs ys hxy n (Nat.odd_iff.1 h.1) h.2 y]
  push_cast; rfl

theorem Tl_symm (n : ℕ) (h : Adm p n) : (Tl p h2 xs ys hxy n).IsSymmetric := by
  intro f g
  simp only [PiLp.inner_apply, RCLike.inner_apply, Tl_apply p h2 xs ys hxy n h]
  have e := SectionA4f.U_adj p h2 xs ys hxy n h.2 g.ofLp f.ofLp
  unfold SectionA4g.Tn
  have c24 : (starRingEnd ℂ) (24 : ℂ) = 24 := map_ofNat (starRingEnd ℂ) 24

  have cdiv : ∀ x : ℂ, (starRingEnd ℂ) (x / 24) = (starRingEnd ℂ) x / 24 := fun x => by rw [map_div₀, c24]
  simp only [cdiv]
  have l1 : ∑ x, g.ofLp x * ((starRingEnd ℂ) (SectionA4e.U p h2 xs ys hxy n h.2 f.ofLp x) / 24)
      = (∑ x, g.ofLp x * (starRingEnd ℂ) (SectionA4e.U p h2 xs ys hxy n h.2 f.ofLp x)) / 24 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun x _ => by ring)
  have l2 : ∑ x, SectionA4e.U p h2 xs ys hxy n h.2 g.ofLp x / 24 * (starRingEnd ℂ) (f.ofLp x)
      = (∑ x, SectionA4e.U p h2 xs ys hxy n h.2 g.ofLp x * (starRingEnd ℂ) (f.ofLp x)) / 24 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [l1, l2, e]


theorem Tl_fun (n : ℕ) (h : Adm p n) (f : EY p h2 xs ys hxy) :
    (Tl p h2 xs ys hxy n f).ofLp = SectionA4g.Tn p h2 xs ys hxy n h.2 f.ofLp :=
  funext (Tl_apply p h2 xs ys hxy n h f)

theorem Tl_one : Tl p h2 xs ys hxy 1 = LinearMap.id := by
  have h1 : Adm p 1 := ⟨odd_one, fun h => (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 h)⟩
  apply LinearMap.ext; intro f
  apply WithLp.ofLp_injective
  rw [Tl_fun p h2 xs ys hxy 1 h1 f, SectionA4h.Tn_one]; rfl

theorem Tl_mul (m n : ℕ) (hm : Adm p m) (hn : Adm p n) (hmn : Nat.Coprime m n) :
    Tl p h2 xs ys hxy (m * n) = Tl p h2 xs ys hxy m ∘ₗ Tl p h2 xs ys hxy n := by
  have hmn' : Adm p (m * n) := Adm_mul p (Fact.out) hm hn
  apply LinearMap.ext; intro f
  apply WithLp.ofLp_injective
  rw [Tl_fun p h2 xs ys hxy _ hmn' f, LinearMap.comp_apply, Tl_fun p h2 xs ys hxy m hm,
    Tl_fun p h2 xs ys hxy n hn f]
  exact SectionA4i.mult p h2 xs ys hxy n hn.1 m hmn hn.2 hm.2 hmn'.2 f.ofLp

theorem prime_data (l : ℕ) (hl : l.Prime) (hodd : Odd l) :
    ∃ (_ : Fact l.Prime) (h2l : (2 : ZMod l) ≠ 0) (xsl ysl : ZMod l), xsl ^ 2 + ysl ^ 2 = -1 := by
  haveI : Fact l.Prime := ⟨hl⟩
  have h2l : (2 : ZMod l) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod l) = 0 := by exact_mod_cast h
    have hd : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).1 h'
    have : l = 2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 hd
    rw [this] at hodd; exact absurd hodd (by decide)
  obtain ⟨xsl, ysl, hxyl⟩ := ZMod.sq_add_sq l (-1)
  exact ⟨‹_›, h2l, xsl, ysl, hxyl⟩

theorem Tl_rec (l : ℕ) (hl : l.Prime) (hAl : Adm p l) (k : ℕ) :
    Tl p h2 xs ys hxy (l ^ (k + 2))
      = Tl p h2 xs ys hxy l ∘ₗ Tl p h2 xs ys hxy (l ^ (k + 1)) - (l : ℂ) • Tl p h2 xs ys hxy (l ^ k) := by
  obtain ⟨hF, h2l, xsl, ysl, hxyl⟩ := prime_data l hl hAl.1
  have A2 := Adm_pow p (Fact.out) hAl (k + 2)
  have A1 := Adm_pow p (Fact.out) hAl (k + 1)
  have A0 := Adm_pow p (Fact.out) hAl k
  apply LinearMap.ext; intro f
  apply WithLp.ofLp_injective
  funext y
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, WithLp.ofLp_sub,
    WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Tl_fun p h2 xs ys hxy _ A2 f, Tl_fun p h2 xs ys hxy l hAl, Tl_fun p h2 xs ys hxy _ A1 f,
    Tl_fun p h2 xs ys hxy _ A0 f]
  have comm := congrFun (SectionA4g.Tn_comm p h2 xs ys hxy l h2l xsl ysl hxyl hAl.2 (l ^ (k + 1)) A1.2 f.ofLp) y
  have rel := SectionA4g.Tn_rel p h2 xs ys hxy l h2l xsl ysl hxyl hAl.2 (l ^ (k + 1)) A1.2 f.ofLp y
  rw [← comm, rel]
  have hd : l ∣ l ^ (k + 1) := dvd_pow_self l (Nat.succ_ne_zero k)
  have hdiv : l ^ (k + 1) / l = l ^ k := by
    rw [pow_succ, Nat.mul_div_cancel _ hl.pos]
  have e1 : SectionA4g.Tn p h2 xs ys hxy (l * l ^ (k + 1)) (fun h => (Nat.Prime.dvd_mul (Fact.out : p.Prime)).1 h |>.elim hAl.2 A1.2) f.ofLp
      = SectionA4g.Tn p h2 xs ys hxy (l ^ (k + 2)) A2.2 f.ofLp :=
    SectionA4i.Tn_congr p h2 xs ys hxy _ A2.2 (by ring) f.ofLp
  rw [dif_pos hd]
  have e2 : SectionA4g.Tn p h2 xs ys hxy (l ^ (k + 1) / l) (fun h => A1.2 (dvd_trans h (Nat.div_dvd_of_dvd hd))) f.ofLp
      = SectionA4g.Tn p h2 xs ys hxy (l ^ k) A0.2 f.ofLp :=
    SectionA4i.Tn_congr p h2 xs ys hxy _ A0.2 hdiv f.ofLp
  rw [congrFun e1 y, congrFun e2 y]
  push_cast; ring


/-- STAGE A4m.  Lemma 3.2 on L^2(Y_p), GIVEN its prime case.  For every admissible n (odd, p not dividing n) and every
f orthogonal to 1 and chi:  ||T_n f|| <= tau(n) sqrt(n) ||f||, provided that for every admissible prime l the same
f satisfy ||T_l f|| <= 2 sqrt(l) ||f|| (the Ramanujan-graph bound for the norm-l Hurwitz graph).  The prime case is the
hypothesis `hprime`; it is NOT proved here. -/
theorem lemma32_of_prime_case_Yp
    (hprime : ∀ l : ℕ, l.Prime → Adm p l → ∀ f : EY p h2 xs ys hxy,
      inner ℂ (oneY p h2 xs ys hxy) f = 0 → inner ℂ (chiE p h2 xs ys hxy) f = 0 →
      ‖Tl p h2 xs ys hxy l f‖ ≤ 2 * Real.sqrt l * ‖f‖) :
    ∀ n : ℕ, Adm p n → ∀ f : EY p h2 xs ys hxy,
      inner ℂ (oneY p h2 xs ys hxy) f = 0 → inner ℂ (chiE p h2 xs ys hxy) f = 0 →
      ‖Tl p h2 xs ys hxy n f‖ ≤ ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) * Real.sqrt n * ‖f‖ :=
  lemma32_of_prime_case p (Fact.out) (oneY p h2 xs ys hxy) (chiE p h2 xs ys hxy) (Tl p h2 xs ys hxy)
    (Tl_one p h2 xs ys hxy)
    (fun m n hm hn hmn => Tl_mul p h2 xs ys hxy m n hm hn hmn)
    (fun l hl hA k => Tl_rec p h2 xs ys hxy l hl hA k)
    (fun n h => Tl_symm p h2 xs ys hxy n h)
    (fun n h => Tl_one_eig p h2 xs ys hxy n h)
    (fun n h => Tl_chi_eig p h2 xs ys hxy n h)
    hprime

end SectionA4m2

#print axioms SectionA4m2.lemma32_of_prime_case_Yp
