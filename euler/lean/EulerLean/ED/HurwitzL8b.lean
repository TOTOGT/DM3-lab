import Mathlib
import HurwitzL8a
open Section71d EulerP2 Complex Real

noncomputable section

namespace L8b

/-- the term `e(τ |u|²/4)` for a doubled integer vector `u` (so `|u|²/4 = N(toQ u)`) -/
def E (τ : ℂ) (u : Fin 4 → ℤ) : ℂ :=
  cexp (2 * π * I * (τ * ((∑ i, u i ^ 2 : ℤ) : ℂ) / 4))

/-- `Lam 1 ≃ Lam p`, `w ↦ p²·w` -/
def lamP (p : ℕ) (hp : p ≠ 0) : Lam 1 ≃ Lam p where
  toFun w := ⟨((p : ℤ) ^ 2) • w.1, by
    obtain ⟨n, e, h⟩ := w.2
    exact ⟨n, e, fun i => by simp [h i]⟩⟩
  invFun k := ⟨fun i => k.1 i / (p : ℤ) ^ 2, by
    obtain ⟨n, e, h⟩ := k.2
    exact ⟨n, e, fun i => by
      have hp' : ((p : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp)
      simp [h i, hp']⟩⟩
  left_inv w := by
    apply Subtype.ext; funext i
    have hp' : ((p : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp)
    simp [hp']
  right_inv k := by
    apply Subtype.ext; funext i
    obtain ⟨n, e, h⟩ := k.2
    have hp' : ((p : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp)
    simp [h i, hp']

/-- `Θ_{p z}(τ) = Σ_{w ∈ Lam 1} e(τ |z + p w|²/4)` -/
theorem thetaR_pz (p : ℕ) (hp : p ≠ 0) (τ : ℂ) (z : Lam 1) :
    thetaR p τ (((p : ℤ)) • z.1) = ∑' w : Lam 1, E τ (z.1 + ((p : ℤ)) • w.1) := by
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  rw [thetaR_eq_lam hp, ← (lamP p hp).tsum_eq]
  refine tsum_congr fun w => ?_
  unfold E
  congr 1
  have : ∑ i, ((((lamP p hp w).1 i + (((p : ℤ)) • z.1) i : ℤ)) : ℂ) ^ 2 =
      (p : ℂ) ^ 2 * ((∑ i, (z.1 i + ((p : ℤ)) • w.1 i : ℤ) ^ 2 : ℤ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [lamP]; ring
  rw [this]
  field_simp
  rfl


section fib
variable (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (xsp ysp : ZMod p) (hxyp : xsp ^ 2 + ysp ^ 2 = -1)

/-- the residue fibre in `Lam 1` -/
abbrev Fib (M : Matrix (Fin 2) (Fin 2) (ZMod p)) : Type :=
  {u : Lam 1 // Section74b.red p xsp ysp (toQ u.1) = M}

include hp2 hxyp

/-- `w ↦ z + p w` is a bijection `Lam 1 ≃ {u : red u = red z}` -/
def fibEquiv (z : Lam 1) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : Section74b.red p xsp ysp (toQ z.1) = M) : Lam 1 ≃ Fib p xsp ysp M :=
  Equiv.ofBijective
    (fun w => ⟨⟨z.1 + ((p : ℤ)) • w.1, by
        exact (Lam 1).add_mem z.2 ((Lam 1).zsmul_mem w.2 _)⟩, by
      rw [← hM]
      have hz := QH_toQ z.2
      have hw := QH_toQ w.2
      have hzw := QH_toQ ((Lam 1).add_mem z.2 ((Lam 1).zsmul_mem w.2 (p : ℤ)))
      refine EDd8.red_eq_of_sub p xsp ysp hzw hz hw ?_
      rw [toQ_add, toQ_smul]; simp⟩)
    ⟨by
      intro a b hab
      have h := congrArg (fun x : Fib p xsp ysp M => x.1.1) hab
      simp only at h
      have hp0 : ((p : ℤ)) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      apply Subtype.ext
      funext i
      have := congrFun h i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      exact mul_left_cancel₀ hp0 (add_left_cancel this),
     by
      rintro ⟨u, hu⟩
      have h2p := EulerP2.two_ne_zero_of_ne p hp2
      have hz := QH_toQ z.2
      have hu' := QH_toQ u.2
      obtain ⟨y', hy', hsub⟩ := (EDd8.red_eq_iff p h2p xsp ysp hxyp hu' hz).1 (by rw [hu, hM])
      obtain ⟨w, hw, rfl⟩ := QH_inv hy'
      refine ⟨⟨w, hw⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      apply toQ_inj
      show toQ (z.1 + ((p : ℤ)) • w) = toQ u.1
      rw [toQ_add, toQ_smul]
      have : toQ u.1 = toQ z.1 + (p : ℚ) • toQ w := by
        rw [← hsub]; abel
      rw [this]; simp⟩


theorem Thv_pz (τ : ℂ) (z : Lam 1) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : Section74b.red p xsp ysp (toQ z.1) = M) :
    Thv p τ (QuotientAddGroup.mk (L8.shOf p z)) = ∑' u : Fib p xsp ysp M, E τ u.1.1 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set d : Qd p := QuotientAddGroup.mk (L8.shOf p z) with hd
  have h1 : (QuotientAddGroup.mk (secq p d) : Qd p) = QuotientAddGroup.mk (L8.shOf p z) :=
    (mk_secq d).trans hd
  have h2 := (QuotientAddGroup.eq).1 h1
  rw [AddSubgroup.mem_addSubgroupOf] at h2
  have hk : (L8.shOf p z).1 - (secq p d).1 ∈ Lam p := by
    have := h2
    simpa [sub_eq_add_neg, add_comm] using this
  have h3 := thetaR_shift hp τ (secq p d).1 hk
  have h4 : (secq p d).1 + ((L8.shOf p z).1 - (secq p d).1) = (L8.shOf p z).1 := by abel
  rw [h4] at h3
  show thetaR p τ (secq p d).1 = _
  rw [← h3]
  have h5 : (L8.shOf p z).1 = ((p : ℤ)) • z.1 := rfl
  rw [h5, thetaR_pz p hp τ z, ← (fibEquiv p hp2 xsp ysp hxyp z M hM).tsum_eq]
  rfl

end fib


section summ
open EulerTheta

theorem summable_hur {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun x : hurSet => cexp (2 * π * I * τ * ∑ i, (((x.1 i : ℝ) : ℂ)) ^ 2)) := by
  set F : (Fin 4 → ℝ) → ℂ := fun x => cexp (2 * π * I * τ * ∑ i, (((x i : ℝ) : ℂ)) ^ 2) with hF
  have c0 : (fun _ : Fin 4 => (0 : ℝ)) = fun _ => 0 := rfl
  have s1 := summable_four_gen (fun i n => g1 ((0 : ℝ) : ℂ) τ n) (fun i => g1_summable_norm hτ _)
  have s2 := summable_four_gen (fun i n => g1 (((0 : ℝ) : ℂ) + 1 / 2) τ n)
    (fun i => g1_summable_norm hτ _)
  have h1 : Summable fun n : Fin 4 → ℤ => F (fun i => (n i : ℝ)) := by
    refine s1.congr fun n => ?_
    have := term_int τ (fun _ => (0 : ℝ)) n
    simpa [hF] using this.symm
  have h2 : Summable fun n : Fin 4 → ℤ => F (fun i => (n i : ℝ) + 1 / 2) := by
    refine s2.congr fun n => ?_
    have := term_half τ (fun _ => (0 : ℝ)) n
    simpa [hF] using this.symm
  rw [← hurEquiv.summable_iff]
  refine Summable.sum _ ?_ ?_
  · exact h1
  · exact h2

theorem summable_E {τ : ℂ} (hτ : 0 < τ.im) : Summable (fun u : Lam 1 => E τ u.1) := by
  have h := summable_hur hτ
  rw [← (lamEquiv (p := 1) one_ne_zero).summable_iff] at h
  have key : ∀ u : Lam 1,
      cexp (2 * π * I * τ * ∑ i, ((((lamEquiv (p := 1) one_ne_zero u).1 i : ℝ)) : ℂ) ^ 2) = E τ u.1 := by
    intro u
    have e : ∀ i, ((((lamEquiv (p := 1) one_ne_zero u).1 i : ℝ)) : ℂ) = ((u.1 i : ℤ) : ℂ) / 2 := by
      intro i
      have e0 : (lamEquiv (p := 1) one_ne_zero u).1 i = ((u.1 i : ℤ) : ℝ) / (2 * ((1 : ℕ) : ℝ) ^ 2) := by
        first
          | rfl
          | simp only [lamEquiv, Equiv.ofBijective_apply]
      rw [e0]
      first
        | (push_cast; ring)
        | (push_cast; field_simp; done)
        | (push_cast; field_simp; ring)
    have hs : ∑ i, ((((lamEquiv (p := 1) one_ne_zero u).1 i : ℝ)) : ℂ) ^ 2
        = (∑ i, ((u.1 i : ℤ) : ℂ) ^ 2) / 4 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [e i]; ring
    have hc : (((∑ i, u.1 i ^ 2 : ℤ)) : ℂ) = ∑ i, ((u.1 i : ℤ) : ℂ) ^ 2 := by
      first
        | (push_cast; done)
        | (push_cast; rfl)
        | simp
    unfold E
    first
      | (rw [hs, hc]; congr 1; ring)
      | (rw [hs]; congr 1; push_cast; ring)
      | (congr 1; rw [hs]; push_cast; ring)
  refine h.congr fun u => ?_
  first
    | exact key u
    | (simp only [Function.comp]; exact key u)

end summ


section regroup

/-- `Σ uᵢ² = 4·N` for `u ∈ Lam 1`, with `N` a natural number -/
theorem lam1_sum_sq (u : Lam 1) : ∃ N : ℕ, (∑ i, u.1 i ^ 2 : ℤ) = 4 * (N : ℤ) := by
  obtain ⟨n, e, h⟩ := u.2
  have key : (∑ i, u.1 i ^ 2 : ℤ) = 4 * (∑ i, (n i) ^ 2 + e * ∑ i, n i + e ^ 2) := by
    simp only [Nat.cast_one, one_pow, one_mul] at h
    simp only [h, Fin.sum_univ_four]; ring
  have hnn : 0 ≤ ∑ i, u.1 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨(∑ i, (n i) ^ 2 + e * ∑ i, n i + e ^ 2).toNat, ?_⟩
  rw [key] at hnn ⊢
  rw [Int.toNat_of_nonneg (by linarith)]

/-- the norm of `u ∈ Lam 1` as a natural number -/
def nrm (u : Lam 1) : ℕ := (lam1_sum_sq u).choose

theorem four_nrm (u : Lam 1) : (∑ i, u.1 i ^ 2 : ℤ) = 4 * (nrm u : ℤ) := (lam1_sum_sq u).choose_spec

theorem E_eq_exp (τ : ℂ) (u : Lam 1) : E τ u.1 = cexp (2 * π * I * τ * (nrm u : ℂ)) := by
  unfold E
  rw [four_nrm]
  congr 1
  push_cast
  ring

theorem normSq_nrm (u : Lam 1) : Quaternion.normSq (toQ u.1) = (nrm u : ℚ) := by
  rw [normSq_toQ, four_nrm]; push_cast; ring


section shell
variable (p : ℕ) [Fact p.Prime] (xsp ysp : ZMod p)

theorem card_shell (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (n : ℕ) :
    Nat.card {b : Fib p xsp ysp M // nrm b.1 = n} = EDd8.cosetCount p xsp ysp n M := by
  classical
  unfold EDd8.cosetCount
  rw [← Fintype.card_coe]
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective
    (fun b => ⟨toQ b.1.1.1, ?_⟩) ⟨?_, ?_⟩)
  · rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨⟨QH_toQ b.1.1.2, by rw [normSq_nrm, b.2]⟩, b.1.2⟩
  · intro a b hab
    have := congrArg Subtype.val hab
    simp only at this
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    exact toQ_inj this
  · rintro ⟨x, hx⟩
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hx
    obtain ⟨⟨hxQ, hxn⟩, hxr⟩ := hx
    obtain ⟨z, hz, rfl⟩ := QH_inv hxQ
    refine ⟨⟨⟨⟨z, hz⟩, hxr⟩, ?_⟩, ?_⟩
    · have := normSq_nrm ⟨z, hz⟩
      rw [hxn] at this
      exact_mod_cast this.symm
    · apply Subtype.ext; rfl


theorem hasSum_class {τ : ℂ} (hτ : 0 < τ.im) (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    HasSum (fun n : ℕ => (EDd8.cosetCount p xsp ysp n M : ℂ) * cexp (2 * π * I * τ * (n : ℂ)))
      (∑' u : Fib p xsp ysp M, E τ u.1.1) := by
  classical
  have hs : Summable (fun u : Fib p xsp ysp M => E τ u.1.1) :=
    (summable_E hτ).comp_injective (f := fun u : Lam 1 => E τ u.1)
      (i := fun u : Fib p xsp ysp M => u.1) Subtype.val_injective
  have h := hs.hasSum.tsum_fiberwise (fun u : Fib p xsp ysp M => nrm u.1)
  have hfun : (fun n : ℕ => (EDd8.cosetCount p xsp ysp n M : ℂ) * cexp (2 * π * I * τ * (n : ℂ))) =
      fun c => ∑' (b : ↑((fun u : Fib p xsp ysp M => nrm u.1) ⁻¹' {c})), E τ b.1.1.1 := by
    funext n
    have h1 : ∀ b : ↑((fun u : Fib p xsp ysp M => nrm u.1) ⁻¹' {n}),
        E τ b.1.1.1 = cexp (2 * π * I * τ * (n : ℂ)) := by
      intro b
      have hb : nrm b.1.1 = n := b.2
      rw [E_eq_exp, hb]
    rw [tsum_congr h1, tsum_const]
    have hc : Nat.card ↑((fun u : Fib p xsp ysp M => nrm u.1) ⁻¹' {n}) =
        EDd8.cosetCount p xsp ysp n M := card_shell p xsp ysp M n
    rw [hc, nsmul_eq_mul]
  rw [hfun]; exact h

end shell

end regroup


section main
variable (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (xsp ysp : ZMod p) (hxyp : xsp ^ 2 + ysp ^ 2 = -1)

include hp2 hxyp

/-- the class-`M` component of the arithmetic theta vector is the `M`-fibre q-series -/
theorem ThA_class {τ : ℂ} (hτ : 0 < τ.im) (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    HasSum (fun n : ℕ => (EDd8.cosetCount p xsp ysp n M : ℂ) * cexp (2 * π * I * τ * (n : ℂ)))
      (L6.ThA p hp2 xsp ysp hxyp τ 0 (EulerP2K.iota (p ^ 2) p M)) := by
  have h2p := EulerP2.two_ne_zero_of_ne p hp2
  obtain ⟨x, hx, hxr⟩ := Section74c.red_surj p h2p xsp ysp hxyp M
  obtain ⟨z, hz, rfl⟩ := QH_inv hx
  have e := L8.Edisc_pz p hp2 xsp ysp hxyp ⟨z, hz⟩ M hxr
  have e' : (Edisc p hp2 (L6.xl p hp2 xsp ysp hxyp) (L6.yl p hp2 xsp ysp hxyp)
      (L6.lift_sq p hp2 xsp ysp hxyp) (L6.p_odd' p hp2)).symm (0, EulerP2K.iota (p ^ 2) p M) =
      QuotientAddGroup.mk (L8.shOf p ⟨z, hz⟩) :=
    (AddEquiv.symm_apply_eq _).2 e.symm
  have hT : L6.ThA p hp2 xsp ysp hxyp τ 0 (EulerP2K.iota (p ^ 2) p M) =
      Thv p τ (QuotientAddGroup.mk (L8.shOf p ⟨z, hz⟩)) := by
    show Thv p τ ((Edisc p hp2 (L6.xl p hp2 xsp ysp hxyp) (L6.yl p hp2 xsp ysp hxyp)
      (L6.lift_sq p hp2 xsp ysp hxyp) (L6.p_odd' p hp2)).symm (0, EulerP2K.iota (p ^ 2) p M)) = _
    rw [e']
  rw [hT, Thv_pz p hp2 xsp ysp hxyp τ ⟨z, hz⟩ M hxr]
  exact hasSum_class p xsp ysp hτ M

/-- **L8c.** `Fsc(τ) = Σₙ θ_{f,h}(n) e(nτ)` -/
theorem hasSum_Fsc {τ : ℂ} (hτ : 0 < τ.im)
    (f : SectionA3b.Yp p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp → ℂ) (h : SectionA2.PGL2 p) :
    HasSum (fun n : ℕ => EDd8.theta p (EulerP2.two_ne_zero_of_ne p hp2) xsp ysp hxyp f h n *
        cexp (2 * π * I * τ * (n : ℂ))) (L6.Fsc p hp2 xsp ysp hxyp f h τ) := by
  classical
  have h2p := EulerP2.two_ne_zero_of_ne p hp2
  unfold L6.Fsc EulerP2K.lam
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))))
    (fun M _ => (ThA_class p hp2 xsp ysp hxyp hτ M).mul_left
      (EDd8.Wt p h2p xsp ysp hxyp f h M))
  have hfun : (fun n : ℕ => EDd8.theta p h2p xsp ysp hxyp f h n * cexp (2 * π * I * τ * (n : ℂ))) =
      fun n => ∑ M : Matrix (Fin 2) (Fin 2) (ZMod p), EDd8.Wt p h2p xsp ysp hxyp f h M *
        ((EDd8.cosetCount p xsp ysp n M : ℂ) * cexp (2 * π * I * τ * (n : ℂ))) := by
    funext n
    rw [EDd8.theta_coset_decomp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun M _ => by ring
  rw [hfun]
  exact hsum

end main

end L8b
end

#print axioms L8b.thetaR_pz
#print axioms L8b.fibEquiv
#print axioms L8b.Thv_pz
#print axioms L8b.summable_hur
#print axioms L8b.summable_E
#print axioms L8b.lam1_sum_sq
#print axioms L8b.E_eq_exp
#print axioms L8b.normSq_nrm
#print axioms L8b.card_shell
#print axioms L8b.hasSum_class
#print axioms L8b.ThA_class
#print axioms L8b.hasSum_Fsc
