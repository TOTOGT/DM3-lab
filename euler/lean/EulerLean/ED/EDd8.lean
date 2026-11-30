import StageA4o
import EDd1

/-!
# EDd8.lean : Route D precursor — periodic weight, formal theta coefficients, Hecke coefficient identities

STATUS: cloud-compiled (Lean v4.32.0 against the StageA4o / EDd1 oleans; NOT CI, NOT a repo build).
Purely finite algebra on norm shells.  NO modularity, NO cuspidality, NO analytic theta series, NO spectral
transfer is proved or assumed here.  It does NOT address the Ramanujan bound.

`wt f h x` is the periodic weight on the Hurwitz order: `f [rhoT x * h]` if `red x` is invertible mod p,
`0` otherwise (including x = 0).  `theta f h n` is the formal n-th coefficient
Σ_{x ∈ Hn n} wt f h x.  Results:
 D1 `wt_red_eq`, `wt_of_sub`, `red_eq_iff`   : the weight factors through O/pO
 D3 `theta_eq_Tn`                            : theta f h n = 24 * Tn n f [h]   (¬ p ∣ n)
 D4 `theta_one`                              : theta f h 1 = 24 * f [h]
 D5 `normalized_coeff`, `normalized_coeff_Tl`: eigenfunction, f [h] ≠ 0 ⇒ theta ℓ / theta 1 = μ
 D6 `theta_coset_decomp`                     : theta n = Σ_{M ∈ M₂(F_p)} cosetCount n M * Wt M
 D7 `theta_Tn_rel`                           : coefficient form of the Hecke relation (trivial character)
-/

namespace EDd8
open Section71d SectionA4o SectionA4e SectionA4l SectionA4m2

section D
variable (p : ℕ) [Fact p.Prime] (h2p : (2 : ZMod p) ≠ 0) (xsp ysp : ZMod p)
  (hxyp : xsp ^ 2 + ysp ^ 2 = -1)

/-- weight on residue matrices (classes of O/pO ≅ M₂(F_p)): zero on singular ones -/
noncomputable def Wt (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℂ :=
  if hM : IsUnit M then
    f (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2p xsp ysp hxyp))
      (QuotientGroup.mk hM.unit * h))
  else 0

/-- D1: the periodic weight on the Hurwitz order -/
noncomputable def wt (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p)
    (x : Quaternion ℚ) : ℂ :=
  Wt p h2p xsp ysp hxyp f h (Section74b.red p xsp ysp x)

theorem wt_eq_of_unit (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p)
    {x : Quaternion ℚ} (hx : IsUnit (Section74b.red p xsp ysp x)) :
    wt p h2p xsp ysp hxyp f h x =
      f (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2p xsp ysp hxyp))
        (rhoT p xsp ysp x * h)) := by
  unfold wt Wt
  rw [dif_pos hx, rhoT_of_unit p xsp ysp hx]

theorem wt_eq_zero (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p)
    {x : Quaternion ℚ} (hx : ¬ IsUnit (Section74b.red p xsp ysp x)) :
    wt p h2p xsp ysp hxyp f h x = 0 := by
  unfold wt Wt; rw [dif_neg hx]

theorem wt_zero (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p) :
    wt p h2p xsp ysp hxyp f h 0 = 0 := by
  apply wt_eq_zero
  have h0 : Section74b.red p xsp ysp 0 = 0 := by
    have := Section75b.red_sub p xsp ysp Section73b.QH_one Section73b.QH_one
    simpa using this
  rw [h0]; exact not_isUnit_zero

/-- the weight depends only on the residue class `red x` -/
theorem wt_red_eq (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p)
    {x y : Quaternion ℚ} (hr : Section74b.red p xsp ysp x = Section74b.red p xsp ysp y) :
    wt p h2p xsp ysp hxyp f h x = wt p h2p xsp ysp hxyp f h y := by
  unfold wt; rw [hr]

/-- x ≡ y mod pO ⇒ equal residues -/
theorem red_eq_of_sub {x y z : Quaternion ℚ} (hx : QH x) (hy : QH y) (hz : QH z)
    (hxy' : x - y = (p : ℚ) • z) :
    Section74b.red p xsp ysp x = Section74b.red p xsp ysp y := by
  have h1 := Section75b.red_sub p xsp ysp hx hy
  rw [hxy', Section75b.red_smul_p p xsp ysp hz] at h1
  exact (sub_eq_zero.1 h1.symm)

include h2p hxyp in
/-- residues agree iff the difference lies in pO: the weight factors through O/pO -/
theorem red_eq_iff {x y : Quaternion ℚ} (hx : QH x) (hy : QH y) :
    Section74b.red p xsp ysp x = Section74b.red p xsp ysp y ↔
      ∃ z, QH z ∧ x - y = (p : ℚ) • z := by
  constructor
  · intro h
    have h1 : Section74b.red p xsp ysp (x - y) = 0 := by
      rw [Section75b.red_sub p xsp ysp hx hy, h, sub_self]
    exact Section74b.red_ker p h2p xsp ysp hxyp (QH_sub hx hy) h1
  · rintro ⟨z, hz, h⟩; exact red_eq_of_sub p xsp ysp hx hy hz h

theorem wt_of_sub (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p)
    {x y z : Quaternion ℚ} (hx : QH x) (hy : QH y) (hz : QH z) (hxy' : x - y = (p : ℚ) • z) :
    wt p h2p xsp ysp hxyp f h x = wt p h2p xsp ysp hxyp f h y :=
  wt_red_eq p h2p xsp ysp hxyp f h (red_eq_of_sub p xsp ysp hx hy hz hxy')

/-- D2: formal theta coefficient (finite norm shell; no convergence) -/
noncomputable def theta (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p)
    (n : ℕ) : ℂ :=
  ∑ x ∈ (Section77a.Hn_finite n).toFinset, wt p h2p xsp ysp hxyp f h x

/-- D3: `a_n = 24 * (T_n f)(h)` on the exact domain of `Tn` (`¬ p ∣ n`) -/
theorem theta_eq_Tn (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p)
    (n : ℕ) (hn : ¬ p ∣ n) :
    theta p h2p xsp ysp hxyp f h n =
      24 * SectionA4g.Tn p h2p xsp ysp hxyp n hn f
        (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2p xsp ysp hxyp)) h) := by
  have e : SectionA4g.Tn p h2p xsp ysp hxyp n hn f
      (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2p xsp ysp hxyp)) h) =
      U p h2p xsp ysp hxyp n hn f
      (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2p xsp ysp hxyp)) h) / 24 := rfl
  rw [e, U_mk p h2p xsp ysp hxyp n hn f h]
  unfold theta
  rw [mul_div_cancel₀ _ (by norm_num : (24 : ℂ) ≠ 0)]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  have hxH : x ∈ Section75a.Hn n := (Section77a.Hn_finite n).mem_toFinset.1 hx
  exact wt_eq_of_unit p h2p xsp ysp hxyp f h (isUnit_red_of_mem p h2p xsp ysp hxyp hn hxH)

theorem mk_gam_mul {γ : SectionA2.PGL2 p} (hγ : γ ∈ SectionA3b.Gam p h2p xsp ysp hxyp)
    (g : SectionA2.PGL2 p) :
    (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2p xsp ysp hxyp)) (γ * g)) =
      Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2p xsp ysp hxyp)) g := by
  apply Quotient.sound
  refine QuotientGroup.rightRel_apply.2 ?_
  have : g * (γ * g)⁻¹ = γ⁻¹ := by group
  rw [this]; exact inv_mem hγ

/-- D4: `a_1 = 24 * f(h)` -/
theorem theta_one (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p) :
    theta p h2p xsp ysp hxyp f h 1 =
      24 * f (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2p xsp ysp hxyp)) h) := by
  unfold theta
  have hconst : ∀ x ∈ (Section77a.Hn_finite 1).toFinset, wt p h2p xsp ysp hxyp f h x =
      f (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2p xsp ysp hxyp)) h) := by
    intro x hx
    have hxH : x ∈ Section75a.Hn 1 := (Section77a.Hn_finite 1).mem_toFinset.1 hx
    rw [wt_eq_of_unit p h2p xsp ysp hxyp f h
      (isUnit_red_of_mem p h2p xsp ysp hxyp (SectionA3a.not_dvd_one_p p) hxH),
      mk_gam_mul p h2p xsp ysp hxyp (SectionA4h.rhoT_unit_mem p h2p xsp ysp hxyp hxH)]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hc : ((Section77a.Hn_finite 1).toFinset).card = 24 := by
    rw [← Set.ncard_eq_toFinset_card _ (Section77a.Hn_finite 1), Section79b.h_one]
  rw [hc]; norm_num

/-- D5: for an eigenfunction with `f [h] ≠ 0`, the normalized coefficient is the eigenvalue -/
theorem normalized_coeff (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p)
    (n : ℕ) (hn : ¬ p ∣ n) (μ : ℂ)
    (heig : ∀ y, SectionA4g.Tn p h2p xsp ysp hxyp n hn f y = μ * f y)
    (hfh : f (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2p xsp ysp hxyp)) h) ≠ 0) :
    theta p h2p xsp ysp hxyp f h n / theta p h2p xsp ysp hxyp f h 1 = μ := by
  rw [theta_eq_Tn p h2p xsp ysp hxyp f h n hn, theta_one p h2p xsp ysp hxyp f h, heig]
  field_simp

/-- D5 for the actual linear operator `Tl` on `EY` -/
theorem normalized_coeff_Tl (f : EY p h2p xsp ysp hxyp) (h : SectionA2.PGL2 p)
    (n : ℕ) (hAdm : Adm p n) (μ : ℂ) (heig : Tl p h2p xsp ysp hxyp n f = μ • f)
    (hfh : f.ofLp (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2p xsp ysp hxyp)) h)
      ≠ 0) :
    theta p h2p xsp ysp hxyp f.ofLp h n / theta p h2p xsp ysp hxyp f.ofLp h 1 = μ := by
  apply normalized_coeff p h2p xsp ysp hxyp f.ofLp h n hAdm.2 μ _ hfh
  intro y
  have h1 := Tl_apply p h2p xsp ysp hxyp n hAdm f y
  rw [heig] at h1
  simpa using h1.symm

open Classical in
/-- number of norm-n elements in the residue class `M` of `O/pO ≅ M₂(F_p)`
(the n-th coefficient of the coset theta series of `r + pO`, for any lift `r` of `M`) -/
noncomputable def cosetCount (n : ℕ) (M : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℕ :=
  ((Section77a.Hn_finite n).toFinset.filter (fun x => Section74b.red p xsp ysp x = M)).card

open Classical in
/-- D6: finite residue-class decomposition of the theta coefficients -/
theorem theta_coset_decomp (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p)
    (n : ℕ) :
    theta p h2p xsp ysp hxyp f h n =
      ∑ M : Matrix (Fin 2) (Fin 2) (ZMod p),
        (cosetCount p xsp ysp n M : ℂ) * Wt p h2p xsp ysp hxyp f h M := by
  unfold theta
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => Section74b.red p xsp ysp x)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun M _ => ?_)
  have : ∀ x ∈ (Section77a.Hn_finite n).toFinset.filter
      (fun x => Section74b.red p xsp ysp x = M),
      wt p h2p xsp ysp hxyp f h x = Wt p h2p xsp ysp hxyp f h M := by
    intro x hx
    unfold wt; rw [(Finset.mem_filter.1 hx).2]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  rfl

include h2p hxyp in
/-- every residue class has a lift (and `red_eq_iff` identifies the class with `r + pO`) -/
theorem cosetCount_lift (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∃ r, QH r ∧ Section74b.red p xsp ysp r = M :=
  Section74c.red_surj p h2p xsp ysp hxyp M

/-- D7: the Hecke relation on formal coefficients (trivial character, `ℓ ≠ p`, `p ∤ m`):
`a_m(Θ_{T_ℓ f}) = a_{ℓ m}(Θ_f) + ℓ · a_{m/ℓ}(Θ_f)`. -/
theorem theta_Tn_rel (l : ℕ) [Fact l.Prime] (h2l : (2 : ZMod l) ≠ 0) (xsl ysl : ZMod l)
    (hxyl : xsl ^ 2 + ysl ^ 2 = -1) (hpl : ¬ p ∣ l) (m : ℕ) (hpm : ¬ p ∣ m)
    (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p) :
    theta p h2p xsp ysp hxyp (SectionA4g.Tn p h2p xsp ysp hxyp l hpl f) h m =
      theta p h2p xsp ysp hxyp f h (l * m) +
        (l : ℂ) * (if l ∣ m then theta p h2p xsp ysp hxyp f h (m / l) else 0) := by
  have hlm : ¬ p ∣ l * m := fun hd =>
    ((Nat.Prime.dvd_mul (Fact.out : p.Prime)).1 hd).elim hpl hpm
  rw [theta_eq_Tn p h2p xsp ysp hxyp _ h m hpm,
    SectionA4g.Tn_rel p h2p xsp ysp hxyp l h2l xsl ysl hxyl hpl m hpm f,
    theta_eq_Tn p h2p xsp ysp hxyp f h (l * m) hlm]
  by_cases hd : l ∣ m
  · rw [dif_pos hd, if_pos hd,
      theta_eq_Tn p h2p xsp ysp hxyp f h (m / l)
        (fun h' => hpm (dvd_trans h' (Nat.div_dvd_of_dvd hd)))]
    ring
  · rw [dif_neg hd, if_neg hd]; ring

end D
end EDd8

#print axioms EDd8.wt_zero
#print axioms EDd8.red_eq_iff
#print axioms EDd8.wt_of_sub
#print axioms EDd8.theta_eq_Tn
#print axioms EDd8.theta_one
#print axioms EDd8.normalized_coeff
#print axioms EDd8.normalized_coeff_Tl
#print axioms EDd8.theta_coset_decomp
#print axioms EDd8.theta_Tn_rel
#print axioms EDd8.wt_red_eq
#print axioms EDd8.mk_gam_mul
#print axioms EDd8.cosetCount_lift
