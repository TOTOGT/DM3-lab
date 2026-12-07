import EulerP2J
import EDd9

/-!
# EulerP2K.lean : weighted scalarisation (scratch, UNREVIEWED, cloud-compiled only; imports EulerP2J and EDd9)

Defines the additive embedding j_p : ZMod p → ZMod (p^2), a ↦ p * (representative), the embedding
ι_p of M₂(F_p) into pairs of vectors, and the coefficient functional
  λ_{f,h}(F) = Σ_M EDd8.Wt f h M * F 0 (ι_p M)
and proves λ_{f,h}(ρ(γ) F) = λ_{f,h}(F) for every F and every γ ∈ SL₂(ℤ) with 2p² ∣ c,
using rhoP_upper, phase_trivial, the mod-2 upper-triangular action, and EDd9.Wt_smul.
No eigenfunction or orthogonality hypothesis, no unitarity.  Lattice identification, analytic theta
transformation and external phase verification are NOT addressed (OPEN).  j_p is additive, NOT a ring map.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace EulerP2K
open EulerP2G
open scoped BigOperators

section embed
variable (P : ℕ) [NeZero P] (p : ℕ) [Fact p.Prime]

/-- j_p(a) = p * (natural representative of a), in ZMod P -/
noncomputable def jp (a : ZMod p) : ZMod P := (p : ZMod P) * ((a.val : ℕ) : ZMod P)

theorem jp_cast (hP : P = p ^ 2) (n : ℤ) : jp P p (n : ZMod p) = (p : ZMod P) * (n : ZMod P) := by
  have hv : ((((n : ZMod p).val : ℕ) : ℤ) : ZMod p) = (n : ZMod p) := by
    simp [ZMod.natCast_zmod_val]
  have hd : (p : ℤ) ∣ n - (((n : ZMod p).val : ℕ) : ℤ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).1 hv
  obtain ⟨k, hk⟩ := hd
  have hn : n = (((n : ZMod p).val : ℕ) : ℤ) + p * k := by linarith
  have hpp : (p : ZMod P) * (p : ZMod P) = 0 := by
    have : (p : ZMod P) * (p : ZMod P) = ((P : ℕ) : ZMod P) := by rw [hP]; push_cast; ring
    rw [this]; exact ZMod.natCast_self P
  unfold jp
  generalize ((n : ZMod p).val : ℕ) = v at hn ⊢
  rw [hn]
  push_cast
  linear_combination (-(k : ZMod P)) * hpp

theorem jp_mul_int (hP : P = p ^ 2) (c : ℤ) (a : ZMod p) :
    (c : ZMod P) * jp P p a = jp P p ((c : ZMod p) * a) := by
  have h := jp_cast P p hP (c * ((a.val : ℕ) : ℤ))
  push_cast at h
  rw [ZMod.natCast_zmod_val] at h
  rw [h]; unfold jp; ring

theorem jp_inj (hP : P = p ^ 2) : Function.Injective (jp P p) := by
  intro a b h
  unfold jp at h
  have h1 : ((p * a.val : ℕ) : ZMod P) = ((p * b.val : ℕ) : ZMod P) := by push_cast; exact h
  rw [ZMod.natCast_eq_natCast_iff] at h1
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [hP, pow_two] at h1
  have h2 := Nat.ModEq.mul_left_cancel' hp0 h1
  have h3 : ((a.val : ℕ) : ZMod p) = ((b.val : ℕ) : ZMod p) := (ZMod.natCast_eq_natCast_iff _ _ _).2 h2
  simpa [ZMod.natCast_zmod_val] using h3

/-- additivity (so that j_p is an additive embedding; it is not a ring homomorphism) -/
theorem jp_add (hP : P = p ^ 2) (a b : ZMod p) : jp P p (a + b) = jp P p a + jp P p b := by
  have h := jp_cast P p hP ((a.val : ℤ) + (b.val : ℤ))
  push_cast at h
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
  rw [h]; unfold jp; ring

/-- ι_p [[a,b],[c,d]] = ((j a, j c), (j d, -j b)) -/
noncomputable def iota (M : Matrix (Fin 2) (Fin 2) (ZMod p)) : A P × A P :=
  (![jp P p (M 0 0), jp P p (M 1 0)], ![jp P p (M 1 1), - jp P p (M 0 1)])

theorem iota_inj (hP : P = p ^ 2) : Function.Injective (iota P p) := by
  intro M N h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have e00 := congrFun h1 0
  have e10 := congrFun h1 1
  have e11 := congrFun h2 0
  have e01 := congrFun h2 1
  simp only [iota, Matrix.cons_val_zero, Matrix.cons_val_one, neg_inj] at e00 e10 e11 e01
  ext i j
  fin_cases i <;> fin_cases j
  · exact jp_inj P p hP e00
  · exact jp_inj P p hP e01
  · exact jp_inj P p hP e10
  · exact jp_inj P p hP e11

/-- scaling by an integer c modulo p² corresponds to scaling by c modulo p -/
theorem iota_smul (hP : P = p ^ 2) (c : ℤ) (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    (c : ZMod P) • iota P p M = iota P p ((c : ZMod p) • M) := by
  simp only [iota, Prod.smul_mk, Prod.mk.injEq]
  constructor <;> ext i <;> fin_cases i <;>
    simp [Matrix.smul_apply, jp_mul_int P p hP, mul_neg]

/-- the image of ι_p consists of pairs of p-multiples -/
theorem iota_pmult (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∃ x0 y0 : A P, iota P p M = ((p : ZMod P) • x0, (p : ZMod P) • y0) := by
  refine ⟨![((M 0 0).val : ZMod P), ((M 1 0).val : ZMod P)],
    ![((M 1 1).val : ZMod P), - ((M 0 1).val : ZMod P)], ?_⟩
  simp only [iota, Prod.mk.injEq]
  constructor <;> ext i <;> fin_cases i <;> simp [jp]

end embed

section pointwise
variable (P : ℕ) [NeZero P]

/-- on the p-multiple support, ρ_p(γ) for upper-triangular γ is the pullback by a = γ₀₀ (phase trivial) -/
theorem rhoP_at_pmult (p : ℕ) (hP : P = p ^ 2) (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = 1)
    (hc : ((γ 1 0 : ℤ) : ZMod P) = 0) (f : W P) (x0 y0 : A P) :
    rhoP P γ f ((p : ZMod P) • x0, (p : ZMod P) • y0) =
      f (((γ 0 0 : ℤ) : ZMod P) • ((p : ZMod P) • x0), ((γ 0 0 : ℤ) : ZMod P) • ((p : ZMod P) • y0)) := by
  set a : ZMod P := ((γ 0 0 : ℤ) : ZMod P) with ha
  set b : ZMod P := ((γ 0 1 : ℤ) : ZMod P) with hb
  set d : ZMod P := ((γ 1 1 : ℤ) : ZMod P) with hd
  have had : a * d = 1 := by
    have h := congrArg (Int.cast : ℤ → ZMod P) hdet
    rw [Matrix.det_fin_two] at h
    push_cast at h
    rw [hc] at h
    simpa using h
  have hda : d * a = 1 := by rw [mul_comm]; exact had
  have hf : f = ∑ w0 : A P × A P, f w0 • deltaAt P w0 := by
    funext w
    simp [deltaAt, Finset.sum_apply]
  have hlin : rhoP P γ f = ∑ w0 : A P × A P, f w0 • rhoP P γ (deltaAt P w0) := by
    have h1 : rhoPL P γ f = ∑ w0 : A P × A P, f w0 • rhoPL P γ (deltaAt P w0) := by
      conv_lhs => rw [hf]
      rw [map_sum]; simp only [map_smul]
    simpa [rhoPL_apply] using h1
  have hup : ∀ w0 : A P × A P, rhoP P γ (deltaAt P w0) =
      e P (b * d * (w0.1 ⬝ᵥ w0.2)) • deltaAt P (d • w0.1, d • w0.2) :=
    fun w0 => rhoP_upper P γ hdet hc w0.1 w0.2
  rw [hlin]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hup]
  rw [Finset.sum_eq_single (a • ((p : ZMod P) • x0), a • ((p : ZMod P) • y0))]
  · have h1 : d • (a • ((p : ZMod P) • x0)) = (p : ZMod P) • x0 := by rw [smul_smul, hda, one_smul]
    have h2 : d • (a • ((p : ZMod P) • y0)) = (p : ZMod P) • y0 := by rw [smul_smul, hda, one_smul]
    have hph : e P (b * d * ((a • ((p : ZMod P) • x0)) ⬝ᵥ (a • ((p : ZMod P) • y0)))) = 1 := by
      have e1 : a • ((p : ZMod P) • x0) = (p : ZMod P) • (a • x0) := smul_comm _ _ _
      have e2 : a • ((p : ZMod P) • y0) = (p : ZMod P) • (a • y0) := smul_comm _ _ _
      rw [e1, e2]
      exact phase_trivial P p hP (a • x0) (a • y0) (b * d)
    simp only [Pi.smul_apply, smul_eq_mul, deltaAt, h1, h2, hph, if_true, one_mul, mul_one]
  · intro w0 _ hne
    have : deltaAt P (d • w0.1, d • w0.2) ((p : ZMod P) • x0, (p : ZMod P) • y0) = 0 := by
      unfold deltaAt
      rw [if_neg]
      intro hw
      apply hne
      have hx : (p : ZMod P) • x0 = d • w0.1 := congrArg Prod.fst hw
      have hy : (p : ZMod P) • y0 = d • w0.2 := congrArg Prod.snd hw
      refine Prod.ext ?_ ?_
      · show w0.1 = a • ((p : ZMod P) • x0)
        rw [hx, smul_smul, had, one_smul]
      · show w0.2 = a • ((p : ZMod P) • y0)
        rw [hy, smul_smul, had, one_smul]
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

end pointwise

section weighted
variable (P : ℕ) [NeZero P] (p : ℕ) [Fact p.Prime] (h2p : (2 : ZMod p) ≠ 0) (xsp ysp : ZMod p)
  (hxyp : xsp ^ 2 + ysp ^ 2 = -1)

/-- the coefficient functional  λ_{f,h}(F) = Σ_M Wt f h M * F 0 (ι_p M)  (uses the existing `EDd8.Wt`) -/
noncomputable def lam (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p) (F : WD P) : ℂ :=
  ∑ M : Matrix (Fin 2) (Fin 2) (ZMod p), EDd8.Wt p h2p xsp ysp hxyp f h M * F 0 (iota P p M)

theorem lam_add (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p) (F G : WD P) :
    lam P p h2p xsp ysp hxyp f h (F + G) = lam P p h2p xsp ysp hxyp f h F + lam P p h2p xsp ysp hxyp f h G := by
  simp only [lam, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem lam_smul (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p) (c : ℂ) (F : WD P) :
    lam P p h2p xsp ysp hxyp f h (c • F) = c * lam P p h2p xsp ysp hxyp f h F := by
  simp only [lam, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun M _ => by ring)

/-- row 0 of ρ₂(g) is the first basis row when g is upper triangular mod 2 -/
theorem rho2_row0 (g : SLF2) (hg : (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = 0) (d' : D2) :
    rho2 g 0 d' = if d' = 0 then 1 else 0 := by
  unfold rho2
  rcases upper_cases g hg with h | h <;> rw [h]
  · simp [tbl, Matrix.one_apply, eq_comm]
  · by_cases hd : d' = 0
    · subst hd; simp [tbl, T2]
    · simp [tbl, T2, Matrix.diagonal_apply, hd, Ne.symm hd]

/-- the zero component of ρ(γ)F is ρ_p(γ)(F 0), for γ upper triangular mod 2 -/
theorem rhoTot_zero (γ : SL2Z) (h2 : ((γ.1 1 0 : ℤ) : ZMod 2) = 0) (F : WD P) :
    rhoTot P γ F 0 = rhoPL P γ.1 (F 0) := by
  have hg : ((red2 γ : SLF2) : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = 0 := by
    simpa [red2] using h2
  simp only [rhoTot, tens, mact, pw]
  rw [Finset.sum_eq_single (0 : D2)]
  · rw [rho2_row0 _ hg]; simp
  · intro d' _ hd'
    rw [rho2_row0 _ hg, if_neg hd']; simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- MAIN: λ_{f,h}(ρ(γ)F) = λ_{f,h}(F) for every F and every γ ∈ SL₂(ℤ) with 2P ∣ c (P = p²). -/
theorem lam_rhoTot (hP : P = p ^ 2) (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p)
    (γ : SL2Z) (hγ : ((2 * P : ℕ) : ℤ) ∣ γ.1 1 0) (F : WD P) :
    lam P p h2p xsp ysp hxyp f h (rhoTot P γ F) = lam P p h2p xsp ysp hxyp f h F := by
  have hdet : γ.1.det = 1 := γ.2
  have hγ' : (2 : ℤ) * (P : ℤ) ∣ γ.1 1 0 := by exact_mod_cast hγ
  have h2d : (2 : ℤ) ∣ γ.1 1 0 := (dvd_mul_right 2 (P : ℤ)).trans hγ'
  have hPd : (P : ℤ) ∣ γ.1 1 0 := (dvd_mul_left (P : ℤ) 2).trans hγ'
  have h2 : ((γ.1 1 0 : ℤ) : ZMod 2) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ.1 1 0) 2).2 (by exact_mod_cast h2d)
    exact this
  have hc : ((γ.1 1 0 : ℤ) : ZMod P) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).2 hPd
  have hpd : (p : ℤ) ∣ γ.1 1 0 := by
    have : (p : ℤ) ∣ (P : ℤ) := by rw [hP]; push_cast; exact dvd_pow_self _ two_ne_zero
    exact this.trans hPd
  have hcp : ((γ.1 1 0 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hpd
  have hā : ((γ.1 0 0 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have h1 := congrArg (Int.cast : ℤ → ZMod p) hdet
    rw [Matrix.det_fin_two] at h1
    push_cast at h1
    rw [h0, hcp] at h1
    simp at h1
  unfold lam
  simp only [rhoTot_zero P γ h2]
  have step : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod p),
      rhoPL P γ.1 (F 0) (iota P p M) = F 0 (iota P p (((γ.1 0 0 : ℤ) : ZMod p) • M)) := by
    intro M
    obtain ⟨x0, y0, hxy⟩ := iota_pmult P p M
    rw [rhoPL_apply, hxy, rhoP_at_pmult P p hP γ.1 hdet hc (F 0) x0 y0, ← iota_smul P p hP, hxy]
    rfl
  simp only [step]
  let e : Matrix (Fin 2) (Fin 2) (ZMod p) ≃ Matrix (Fin 2) (Fin 2) (ZMod p) :=
    { toFun := fun M => ((γ.1 0 0 : ℤ) : ZMod p) • M
      invFun := fun M => ((γ.1 0 0 : ℤ) : ZMod p)⁻¹ • M
      left_inv := fun M => by simp [smul_smul, inv_mul_cancel₀ hā]
      right_inv := fun M => by simp [smul_smul, mul_inv_cancel₀ hā] }
  have hrw : (∑ M : Matrix (Fin 2) (Fin 2) (ZMod p),
        EDd8.Wt p h2p xsp ysp hxyp f h M * F 0 (iota P p (((γ.1 0 0 : ℤ) : ZMod p) • M))) =
      ∑ M : Matrix (Fin 2) (Fin 2) (ZMod p),
        EDd8.Wt p h2p xsp ysp hxyp f h (((γ.1 0 0 : ℤ) : ZMod p) • M) *
          F 0 (iota P p (((γ.1 0 0 : ℤ) : ZMod p) • M)) :=
    Finset.sum_congr rfl (fun M _ => by rw [EDd9.Wt_smul p h2p xsp ysp hxyp f h hā M])
  rw [hrw]
  exact Fintype.sum_equiv e _ (fun N => EDd8.Wt p h2p xsp ysp hxyp f h N * F 0 (iota P p N)) (fun M => rfl)

/-- consistency / non-vacuity: the hypothesis `2P ∣ c` holds for T, and the result agrees with the audited `Ttot` -/
theorem lam_Ttot (hP : P = p ^ 2) (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p) (F : WD P) :
    lam P p h2p xsp ysp hxyp f h (Ttot P F) = lam P p h2p xsp ysp hxyp f h F := by
  rw [← rhoTot_T]
  exact lam_rhoTot P p h2p xsp ysp hxyp hP f h sl2T (by simp [sl2T, gT]) F

end weighted
end EulerP2K

#check @EDd8.Wt
#check @EDd9.Wt_smul
#print axioms EulerP2K.jp
#print axioms EulerP2K.jp_cast
#print axioms EulerP2K.jp_mul_int
#print axioms EulerP2K.jp_inj
#print axioms EulerP2K.jp_add
#print axioms EulerP2K.iota
#print axioms EulerP2K.iota_inj
#print axioms EulerP2K.iota_smul
#print axioms EulerP2K.iota_pmult
#print axioms EulerP2K.rhoP_at_pmult
#print axioms EulerP2K.lam
#print axioms EulerP2K.lam_add
#print axioms EulerP2K.lam_smul
#print axioms EulerP2K.rho2_row0
#print axioms EulerP2K.rhoTot_zero
#print axioms EulerP2K.lam_rhoTot
#print axioms EulerP2K.lam_Ttot
