import EDd8

/-!
# EDd9.lean : finite algebra for Route D — all-m Hecke coefficient relation and determinant cancellation

STATUS: cloud-compiled (Lean v4.32.0 against the StageA4o / EDd1 oleans and a locally built EDd8.olean; NOT CI,
NOT a repo build).  Finite algebra only.  NO modularity, NO theta transformation law, NO cuspidality, NO spectral
transfer, NO Ramanujan bound.  Imports EDd8 (frozen, unchanged).

 E9.1 `theta_eq_zero_of_dvd`      : p ∣ n ⇒ theta f h n = 0
 E9.2 `theta_Tn_rel_all`          : Hecke coefficient relation for ALL m (incl. m = 0); needs ℓ odd prime (h2l), p ∤ ℓ
 E9.3 `Wt_smul`                   : Wt (c • M) = Wt M for c ≠ 0
 E9.9 `det_fibre_transitive`      : same determinant ⇒ ∃ A, det A = 1 ∧ A * M = M'
 `sum_Fu`, `sum_FuCu`             : Σ over GL₂(F_p) of Fu (resp. Fu·χ∘det) = |Z|·12·Σ_Y f (resp. χ(h)·|Z|·12·Σ_Y f χ)
 `Sd_scal`                        : fibre sums are constant on square classes
 E9.6 `orth_sums`                 : f ⟂ oneY, chiE ⇒ Σ_Y f = 0 and Σ_Y f·chiY = 0
 E9.7 `Sd_zero`                   : every determinant-fibre sum of the periodic weight vanishes (all d, incl. 0)
 E9.8 `sum_psi_zero`, `cancellation` : Σ_M Wt(M) ψ(det M) = 0 for ARBITRARY ψ : F_p → ℂ
(The proposed `card_lifts` (E9.4) / `sum_PGL2_fibre` (E9.5) are not needed: the scalar-invariance argument
`Sd_scal` + the GL₂→PGL₂→Y_p fibre sums replace them.  E9.10, E9.11 are not implemented.)
-/

namespace EDd9
open Section71d SectionA4o SectionA4e SectionA4l SectionA4m2 EDd8

section A1
variable (p : ℕ) [Fact p.Prime] (h2p : (2 : ZMod p) ≠ 0) (xsp ysp : ZMod p)
  (hxyp : xsp ^ 2 + ysp ^ 2 = -1)

/-- E9.1 -/
theorem theta_eq_zero_of_dvd (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p)
    {n : ℕ} (hn : p ∣ n) : theta p h2p xsp ysp hxyp f h n = 0 := by
  unfold theta
  refine Finset.sum_eq_zero (fun x hx => ?_)
  have hxH : x ∈ Section75a.Hn n := (Section77a.Hn_finite n).mem_toFinset.1 hx
  apply wt_eq_zero
  intro hu
  have hd := Section74c.det_red p h2p xsp ysp hxyp hxH.1 n hxH.2
  have h0 : ((n : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).2 hn
  rw [h0] at hd
  have := (Matrix.isUnit_iff_isUnit_det _).1 hu
  rw [hd] at this
  exact not_isUnit_zero this

/-- E9.2 : the Hecke coefficient relation for ALL m (no `¬ p ∣ m`); includes `m = 0`. -/
theorem theta_Tn_rel_all (l : ℕ) [Fact l.Prime] (h2l : (2 : ZMod l) ≠ 0) (xsl ysl : ZMod l)
    (hxyl : xsl ^ 2 + ysl ^ 2 = -1) (hpl : ¬ p ∣ l) (m : ℕ)
    (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p) :
    theta p h2p xsp ysp hxyp (SectionA4g.Tn p h2p xsp ysp hxyp l hpl f) h m =
      theta p h2p xsp ysp hxyp f h (l * m) +
        (l : ℂ) * (if l ∣ m then theta p h2p xsp ysp hxyp f h (m / l) else 0) := by
  by_cases hpm : p ∣ m
  · rw [theta_eq_zero_of_dvd p h2p xsp ysp hxyp _ h hpm,
      theta_eq_zero_of_dvd p h2p xsp ysp hxyp f h (dvd_mul_of_dvd_right hpm l)]
    by_cases hd : l ∣ m
    · rw [if_pos hd]
      have : p ∣ m / l := by
        obtain ⟨k, hk⟩ := hd
        have hk' : m / l = k := by rw [hk]; exact Nat.mul_div_cancel_left k (Fact.out : l.Prime).pos
        rw [hk']
        rw [hk] at hpm
        exact ((Nat.Prime.dvd_mul (Fact.out : p.Prime)).1 hpm).resolve_left hpl
      rw [theta_eq_zero_of_dvd p h2p xsp ysp hxyp f h this]; simp
    · rw [if_neg hd]; simp
  · exact theta_Tn_rel p h2p xsp ysp hxyp l h2l xsl ysl hxyl hpl m hpm f h

end A1


section B
open Classical

variable (p : ℕ) [Fact p.Prime] (h2p : (2 : ZMod p) ≠ 0) (xsp ysp : ZMod p)
  (hxyp : xsp ^ 2 + ysp ^ 2 = -1)

abbrev GLp := (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ

/-- the scalar unit `r • 1` -/
noncomputable def scalU (r : ZMod p) (hr : r ≠ 0) : GLp p :=
  Units.map (Matrix.scalar (Fin 2) : ZMod p →+* Matrix (Fin 2) (Fin 2) (ZMod p)).toMonoidHom
    (Units.mk0 r hr)

theorem scalU_coe (r : ZMod p) (hr : r ≠ 0) :
    ((scalU p r hr : GLp p) : Matrix (Fin 2) (Fin 2) (ZMod p)) = Matrix.scalar (Fin 2) r := rfl

theorem scalU_det (r : ZMod p) (hr : r ≠ 0) :
    ((scalU p r hr : GLp p) : Matrix (Fin 2) (Fin 2) (ZMod p)).det = r ^ 2 := by
  rw [scalU_coe]; simp [Matrix.scalar_apply, Matrix.det_diagonal, sq]

theorem scalU_mem_center (r : ZMod p) (hr : r ≠ 0) :
    scalU p r hr ∈ Subgroup.center (GLp p) :=
  Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.2 ⟨r, rfl⟩

/-- E9.3 : the weight is invariant under nonzero scalars -/
theorem Wt_smul (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p)
    {c : ZMod p} (hc : c ≠ 0) (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Wt p h2p xsp ysp hxyp f h (c • M) = Wt p h2p xsp ysp hxyp f h M := by
  have hcu : IsUnit c := IsUnit.mk0 c hc
  have hdet : (c • M).det = c ^ 2 * M.det := by simp
  have hiff : IsUnit (c • M) ↔ IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, hdet]
    exact ⟨fun h' => (IsUnit.mul_iff.1 h').2, fun h' => (hcu.pow 2).mul h'⟩
  by_cases hM : IsUnit M
  · have hcM : IsUnit (c • M) := hiff.2 hM
    unfold Wt
    rw [dif_pos hM, dif_pos hcM]
    congr 2
    congr 1
    rw [QuotientGroup.eq]
    have hb : hcM.unit = hM.unit * scalU p c hc := by
      apply Units.ext
      ext i j
      simp [scalU_coe, Matrix.scalar_apply, Matrix.mul_diagonal, mul_comm]
    rw [hb]
    have : (hM.unit * scalU p c hc)⁻¹ * hM.unit = (scalU p c hc)⁻¹ := by group
    rw [this]
    exact inv_mem (scalU_mem_center p c hc)
  · have hcM : ¬ IsUnit (c • M) := fun h' => hM (hiff.1 h')
    unfold Wt; rw [dif_neg hM, dif_neg hcM]

/-- E9.9 -/
theorem det_fibre_transitive (M M' : GLp p)
    (hd : (M : Matrix (Fin 2) (Fin 2) (ZMod p)).det = (M' : Matrix (Fin 2) (Fin 2) (ZMod p)).det) :
    ∃ A : GLp p, (A : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 ∧ A * M = M' := by
  refine ⟨M' * M⁻¹, ?_, by simp⟩
  have hM : (M : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 := by
    have := (Matrix.isUnit_iff_isUnit_det (M : Matrix (Fin 2) (Fin 2) (ZMod p))).1 M.isUnit
    exact this.ne_zero
  have h1 : ((M' * M⁻¹ : GLp p) : Matrix (Fin 2) (Fin 2) (ZMod p)).det *
      (M : Matrix (Fin 2) (Fin 2) (ZMod p)).det = (M' : Matrix (Fin 2) (Fin 2) (ZMod p)).det := by
    rw [← Matrix.det_mul]; simp
  rw [← hd] at h1
  exact mul_right_cancel₀ hM (by rw [h1, one_mul])

section C
variable (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p)

/-- the weight lifted to `GL₂(F_p)`: `u ↦ f [ [u] h ]` -/
noncomputable def Fu (u : GLp p) : ℂ :=
  f (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2p xsp ysp hxyp))
    (QuotientGroup.mk u * h))

theorem Wt_coe (u : GLp p) :
    Wt p h2p xsp ysp hxyp f h (u : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      Fu p h2p xsp ysp hxyp f h u := by
  unfold Wt Fu
  rw [dif_pos u.isUnit]
  have : (u.isUnit).unit = u := Units.ext (IsUnit.unit_spec _)
  rw [this]

theorem Fu_center {s : GLp p} (hs : s ∈ Subgroup.center (GLp p)) (u : GLp p) :
    Fu p h2p xsp ysp hxyp f h (s * u) = Fu p h2p xsp ysp hxyp f h u := by
  unfold Fu
  rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff s).2 hs, one_mul]

/-- determinant-`d` fibre sum of the lifted weight -/
noncomputable def Sd (d : ZMod p) : ℂ :=
  ∑ u ∈ Finset.univ.filter
      (fun u : GLp p => (u : Matrix (Fin 2) (Fin 2) (ZMod p)).det = d),
    Fu p h2p xsp ysp hxyp f h u

theorem det_scalU_mul (r : ZMod p) (hr : r ≠ 0) (u : GLp p) :
    ((scalU p r hr * u : GLp p) : Matrix (Fin 2) (Fin 2) (ZMod p)).det =
      r ^ 2 * (u : Matrix (Fin 2) (Fin 2) (ZMod p)).det := by
  rw [Units.val_mul, Matrix.det_mul, scalU_det]

theorem Sd_scal (r : ZMod p) (hr : r ≠ 0) (d : ZMod p) :
    Sd p h2p xsp ysp hxyp f h (r ^ 2 * d) = Sd p h2p xsp ysp hxyp f h d := by
  unfold Sd
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  refine Finset.sum_bij' (fun u _ => (scalU p r hr)⁻¹ * u) (fun u _ => scalU p r hr * u)
    ?_ ?_ ?_ ?_ ?_
  · intro u hu
    have hu' := (Finset.mem_filter.1 hu).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have h1 := det_scalU_mul p r hr ((scalU p r hr)⁻¹ * u)
    rw [mul_inv_cancel_left, hu'] at h1
    exact (mul_left_cancel₀ hr2 h1).symm
  · intro u hu
    have hu' := (Finset.mem_filter.1 hu).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [det_scalU_mul, hu']
  · intro u _; exact mul_inv_cancel_left _ _
  · intro u _; exact inv_mul_cancel_left _ _
  · intro u _
    exact (Fu_center p h2p xsp ysp hxyp f h (inv_mem (scalU_mem_center p r hr)) u).symm

/-- the character values as complex numbers -/
noncomputable def Cu (u : GLp p) : ℂ := (((SectionA4k.chiGL p u : ℤˣ) : ℤ) : ℂ)

theorem sum_Fu [Fintype (SectionA2.PGL2 p)]
    [Fintype (SectionA2.PGL2 p ⧸ SectionA3b.Gam p h2p xsp ysp hxyp)]
    [Fintype (SectionA3b.Gam p h2p xsp ysp hxyp)] :
    ∑ u : GLp p, Fu p h2p xsp ysp hxyp f h u =
      (Fintype.card (Subgroup.center (GLp p)) : ℂ) * (12 * ∑ y, f y) := by
  have h1 := SectionA3c.sum_lift_left_coset (Subgroup.center (GLp p))
    (fun q : SectionA2.PGL2 p => f (Quotient.mk (QuotientGroup.rightRel
      (SectionA3b.Gam p h2p xsp ysp hxyp)) (q * h)))
  have h2 : ∑ q : SectionA2.PGL2 p, f (Quotient.mk (QuotientGroup.rightRel
      (SectionA3b.Gam p h2p xsp ysp hxyp)) (q * h)) =
      ∑ q : SectionA2.PGL2 p, f (Quotient.mk (QuotientGroup.rightRel
      (SectionA3b.Gam p h2p xsp ysp hxyp)) q) :=
    Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun q => rfl)
  have h3 := SectionA3c.sum_Yp p h2p xsp ysp hxyp f
  unfold Fu
  rw [h1, h2, h3]
  simp [nsmul_eq_mul]

end C

section D2
variable (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p)

theorem units_sq (a : ℤˣ) : (((a : ℤ) : ℂ)) * ((a : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> simp

theorem sum_FuCu [Fintype (SectionA2.PGL2 p)]
    [Fintype (SectionA2.PGL2 p ⧸ SectionA3b.Gam p h2p xsp ysp hxyp)]
    [Fintype (SectionA3b.Gam p h2p xsp ysp hxyp)] :
    ∑ u : GLp p, Fu p h2p xsp ysp hxyp f h u * Cu p u =
      (((SectionA4k.chiP p h : ℤˣ) : ℤ) : ℂ) *
        ((Fintype.card (Subgroup.center (GLp p)) : ℂ) *
          (12 * ∑ y, f y * SectionA4k.chiY p h2p xsp ysp hxyp y)) := by
  set Φ : SectionA2.PGL2 p → ℂ := fun q => f (Quotient.mk (QuotientGroup.rightRel
      (SectionA3b.Gam p h2p xsp ysp hxyp)) (q * h)) * (((SectionA4k.chiP p q : ℤˣ) : ℤ) : ℂ)
    with hΦ
  have h1 := SectionA3c.sum_lift_left_coset (Subgroup.center (GLp p)) Φ
  have h2 : ∑ q : SectionA2.PGL2 p, Φ q =
      ∑ q : SectionA2.PGL2 p, (((SectionA4k.chiP p h : ℤˣ) : ℤ) : ℂ) *
        (f (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2p xsp ysp hxyp)) q) *
          (((SectionA4k.chiP p q : ℤˣ) : ℤ) : ℂ)) := by
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun q => ?_)
    simp only [hΦ, Equiv.coe_mulRight, map_mul, Units.val_mul, Int.cast_mul]
    have := units_sq (SectionA4k.chiP p h)
    linear_combination (-(f (Quotient.mk (QuotientGroup.rightRel
        (SectionA3b.Gam p h2p xsp ysp hxyp)) (q * h)) * (((SectionA4k.chiP p q : ℤˣ) : ℤ) : ℂ))) * this
  have h3 := SectionA3c.sum_Yp p h2p xsp ysp hxyp
    (fun y => f y * SectionA4k.chiY p h2p xsp ysp hxyp y)
  have h4 : ∑ q : SectionA2.PGL2 p,
      f (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2p xsp ysp hxyp)) q) *
        (((SectionA4k.chiP p q : ℤˣ) : ℤ) : ℂ) =
      12 * ∑ y, f y * SectionA4k.chiY p h2p xsp ysp hxyp y := by
    have := h3
    simp only [SectionA4k.chiY_mk, nsmul_eq_mul] at this
    simpa using this
  have e1 : ∑ u : GLp p, Fu p h2p xsp ysp hxyp f h u * Cu p u = ∑ g : GLp p, Φ (g : SectionA2.PGL2 p) :=
    Finset.sum_congr rfl (fun u _ => rfl)
  rw [e1, h1, h2, ← Finset.mul_sum, h4, nsmul_eq_mul]
  ring

end D2

section E2
variable (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p)

theorem det_ne_zero (u : GLp p) : (u : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 u.isUnit).ne_zero

theorem Cu_eq (u : GLp p) :
    Cu p u = ((quadraticChar (ZMod p) (u : Matrix (Fin 2) (Fin 2) (ZMod p)).det : ℤ) : ℂ) := by
  unfold Cu; rw [SectionA4k.chiGL_val]

/-- sum over the matrices whose determinant has quadratic character `e` vanishes -/
theorem Te_zero [Fintype (SectionA2.PGL2 p)]
    [Fintype (SectionA2.PGL2 p ⧸ SectionA3b.Gam p h2p xsp ysp hxyp)]
    [Fintype (SectionA3b.Gam p h2p xsp ysp hxyp)]
    (hA : ∑ y, f y = 0) (hB : ∑ y, f y * SectionA4k.chiY p h2p xsp ysp hxyp y = 0)
    (e : ℤ) (he : e = 1 ∨ e = -1) :
    ∑ u ∈ Finset.univ.filter
        (fun u : GLp p => quadraticChar (ZMod p) (u : Matrix (Fin 2) (Fin 2) (ZMod p)).det = e),
      Fu p h2p xsp ysp hxyp f h u = 0 := by
  have he2 : ((e : ℤ) : ℂ) * ((e : ℤ) : ℂ) = 1 := by
    rcases he with rfl | rfl <;> simp
  have hterm : ∀ u : GLp p,
      (if quadraticChar (ZMod p) (u : Matrix (Fin 2) (Fin 2) (ZMod p)).det = e
        then Fu p h2p xsp ysp hxyp f h u else 0) =
      (1 / 2 : ℂ) * (Fu p h2p xsp ysp hxyp f h u +
        ((e : ℤ) : ℂ) * (Fu p h2p xsp ysp hxyp f h u * Cu p u)) := by
    intro u
    have hd := det_ne_zero p u
    rcases quadraticChar_dichotomy hd with hc | hc
    · rw [Cu_eq, hc]
      by_cases hee : (1 : ℤ) = e
      · subst hee; simp; ring
      · have : e = -1 := by rcases he with h' | h'; exact absurd h'.symm hee; exact h'
        subst this; simp
    · rw [Cu_eq, hc]
      by_cases hee : (-1 : ℤ) = e
      · subst hee; simp; ring
      · have : e = 1 := by rcases he with h' | h'; exact h'; exact absurd h'.symm hee
        subst this; simp
  have key : ∑ u ∈ Finset.univ.filter
        (fun u : GLp p => quadraticChar (ZMod p) (u : Matrix (Fin 2) (Fin 2) (ZMod p)).det = e),
      Fu p h2p xsp ysp hxyp f h u =
      ∑ u : GLp p, (1 / 2 : ℂ) * (Fu p h2p xsp ysp hxyp f h u +
        ((e : ℤ) : ℂ) * (Fu p h2p xsp ysp hxyp f h u * Cu p u)) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun u _ => hterm u)
  rw [key, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_Fu p h2p xsp ysp hxyp f h, sum_FuCu p h2p xsp ysp hxyp f h, hA, hB]
  simp

end E2

section F2
variable (f : SectionA3b.Yp p h2p xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p)

/-- E9.7 : every determinant fibre sum of the periodic weight vanishes -/
theorem Sd_zero [Fintype (SectionA2.PGL2 p)]
    [Fintype (SectionA2.PGL2 p ⧸ SectionA3b.Gam p h2p xsp ysp hxyp)]
    [Fintype (SectionA3b.Gam p h2p xsp ysp hxyp)]
    (hA : ∑ y, f y = 0) (hB : ∑ y, f y * SectionA4k.chiY p h2p xsp ysp hxyp y = 0)
    (d : ZMod p) : Sd p h2p xsp ysp hxyp f h d = 0 := by
  by_cases hd : d = 0
  · subst hd
    unfold Sd
    refine Finset.sum_eq_zero (fun u hu => ?_)
    exact absurd (Finset.mem_filter.1 hu).2 (det_ne_zero p u)
  · set e : ℤ := quadraticChar (ZMod p) d with he_def
    have he : e = 1 ∨ e = -1 := quadraticChar_dichotomy hd
    have hT := Te_zero p h2p xsp ysp hxyp f h hA hB e he
    set s := Finset.univ.filter
      (fun u : GLp p => quadraticChar (ZMod p) (u : Matrix (Fin 2) (Fin 2) (ZMod p)).det = e)
      with hs
    set t : Finset (ZMod p) := Finset.univ.filter
      (fun d' => d' ≠ 0 ∧ quadraticChar (ZMod p) d' = e) with ht
    have hmaps : ∀ u ∈ s, (u : Matrix (Fin 2) (Fin 2) (ZMod p)).det ∈ t := by
      intro u hu
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, det_ne_zero p u, (Finset.mem_filter.1 hu).2⟩
    have hfib := Finset.sum_fiberwise_of_maps_to (s := s) (t := t)
      (g := fun u : GLp p => (u : Matrix (Fin 2) (Fin 2) (ZMod p)).det) hmaps
      (fun u => Fu p h2p xsp ysp hxyp f h u)
    have hSd : ∀ d' ∈ t, Sd p h2p xsp ysp hxyp f h d' = Sd p h2p xsp ysp hxyp f h d := by
      intro d' hd'
      obtain ⟨_, hd'0, hd'e⟩ := Finset.mem_filter.1 hd'
      have h1 : quadraticChar (ZMod p) (d' * d) = 1 := by
        rw [map_mul, hd'e]
        have : (e : ℤ) * (quadraticChar (ZMod p) d) = 1 := by
          rw [← he_def]; rcases he with h' | h' <;> rw [h'] <;> norm_num
        exact this
      have hsq := (quadraticChar_one_iff_isSquare (mul_ne_zero hd'0 hd)).1 h1
      obtain ⟨r0, hr0⟩ := hsq
      have hr00 : r0 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hr0; exact mul_ne_zero hd'0 hd hr0
      have hr : r0 * d⁻¹ ≠ 0 := mul_ne_zero hr00 (inv_ne_zero hd)
      have : d' = (r0 * d⁻¹) ^ 2 * d := by
        field_simp
        linear_combination hr0
      rw [this]
      exact Sd_scal p h2p xsp ysp hxyp f h _ hr d
    have hinner : ∀ d' ∈ t, ∑ u ∈ s.filter
        (fun u : GLp p => (u : Matrix (Fin 2) (Fin 2) (ZMod p)).det = d'),
        Fu p h2p xsp ysp hxyp f h u = Sd p h2p xsp ysp hxyp f h d' := by
      intro d' hd'
      obtain ⟨_, _, hd'e⟩ := Finset.mem_filter.1 hd'
      unfold Sd
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext u
      simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun hh => hh.2
      · intro hh; exact ⟨by rw [hh]; exact hd'e, hh⟩
    have hdt : d ∈ t :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hd, rfl⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_congr rfl hSd, Finset.sum_const,
      nsmul_eq_mul] at hfib
    have hcard : (t.card : ℂ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.2 ⟨d, hdt⟩).ne'
    rw [hT] at hfib
    exact (mul_eq_zero.1 hfib).resolve_left hcard

/-- E9.8 : for ARBITRARY ψ, the weighted matrix sum vanishes -/
theorem sum_psi_zero [Fintype (SectionA2.PGL2 p)]
    [Fintype (SectionA2.PGL2 p ⧸ SectionA3b.Gam p h2p xsp ysp hxyp)]
    [Fintype (SectionA3b.Gam p h2p xsp ysp hxyp)]
    (hA : ∑ y, f y = 0) (hB : ∑ y, f y * SectionA4k.chiY p h2p xsp ysp hxyp y = 0)
    (ψ : ZMod p → ℂ) :
    ∑ M : Matrix (Fin 2) (Fin 2) (ZMod p),
      Wt p h2p xsp ysp hxyp f h M * ψ M.det = 0 := by
  have h1 : ∑ M : Matrix (Fin 2) (Fin 2) (ZMod p), Wt p h2p xsp ysp hxyp f h M * ψ M.det =
      ∑ u : GLp p, Fu p h2p xsp ysp hxyp f h u *
        ψ (u : Matrix (Fin 2) (Fin 2) (ZMod p)).det := by
    symm
    refine Fintype.sum_of_injective (fun u : GLp p => (u : Matrix (Fin 2) (Fin 2) (ZMod p)))
      Units.val_injective _ _ ?_ ?_
    · intro M hM
      have hnu : ¬ IsUnit M := fun hu => hM ⟨hu.unit, IsUnit.unit_spec hu⟩
      have : Wt p h2p xsp ysp hxyp f h M = 0 := by unfold Wt; rw [dif_neg hnu]
      rw [this, zero_mul]
    · intro u
      rw [Wt_coe]
  rw [h1, ← Finset.sum_fiberwise Finset.univ
    (fun u : GLp p => (u : Matrix (Fin 2) (Fin 2) (ZMod p)).det)]
  refine Finset.sum_eq_zero (fun d _ => ?_)
  have : ∑ u ∈ Finset.univ.filter
      (fun u : GLp p => (u : Matrix (Fin 2) (Fin 2) (ZMod p)).det = d),
      Fu p h2p xsp ysp hxyp f h u * ψ (u : Matrix (Fin 2) (Fin 2) (ZMod p)).det =
      ψ d * Sd p h2p xsp ysp hxyp f h d := by
    unfold Sd
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [(Finset.mem_filter.1 hu).2]; ring
  rw [this, Sd_zero p h2p xsp ysp hxyp f h hA hB d, mul_zero]

end F2

section G2
/-- E9.6 : orthogonality to `oneY` and `chiE` gives vanishing character-class sums -/
theorem orth_sums (f : EY p h2p xsp ysp hxyp)
    (h1 : inner ℂ (oneY p h2p xsp ysp hxyp) f = 0)
    (h2 : inner ℂ (chiE p h2p xsp ysp hxyp) f = 0) :
    (∑ y, f.ofLp y = 0) ∧
      (∑ y, f.ofLp y * SectionA4k.chiY p h2p xsp ysp hxyp y = 0) := by
  constructor
  · simpa [oneY, PiLp.inner_apply] using h1
  · have := h2
    simp only [chiE, PiLp.inner_apply] at this
    have hreal : ∀ y, (starRingEnd ℂ) (SectionA4k.chiY p h2p xsp ysp hxyp y) =
        SectionA4k.chiY p h2p xsp ysp hxyp y := by
      intro y
      induction y using Quotient.inductionOn with
      | h g => rw [SectionA4k.chiY_mk]; simp
    simpa [hreal] using this
end G2

section H2
/-- cancellation theorem in the form used for cuspidality: for `f ⟂ oneY, chiE` and ARBITRARY `ψ`,
`Σ_{M ∈ M₂(F_p)} Wt(M) ψ(det M) = 0`. -/
theorem cancellation (f : EY p h2p xsp ysp hxyp) (h : SectionA2.PGL2 p)
    (h1 : inner ℂ (oneY p h2p xsp ysp hxyp) f = 0)
    (h2 : inner ℂ (chiE p h2p xsp ysp hxyp) f = 0) (ψ : ZMod p → ℂ) :
    ∑ M : Matrix (Fin 2) (Fin 2) (ZMod p),
      Wt p h2p xsp ysp hxyp f.ofLp h M * ψ M.det = 0 :=
  sum_psi_zero p h2p xsp ysp hxyp f.ofLp h (orth_sums p h2p xsp ysp hxyp f h1 h2).1
    (orth_sums p h2p xsp ysp hxyp f h1 h2).2 ψ
end H2

end B
end EDd9

#print axioms EDd9.theta_eq_zero_of_dvd
#print axioms EDd9.theta_Tn_rel_all
#print axioms EDd9.Wt_smul
#print axioms EDd9.det_fibre_transitive
#print axioms EDd9.sum_Fu
#print axioms EDd9.sum_FuCu
#print axioms EDd9.Sd_scal
#print axioms EDd9.Te_zero
#print axioms EDd9.orth_sums
#print axioms EDd9.Sd_zero
#print axioms EDd9.sum_psi_zero
#print axioms EDd9.cancellation
