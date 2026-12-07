import Mathlib
import HurwitzCosets
import HurwitzCard
open Complex Real EulerTheta

noncomputable section

/-- the summand of the dual-lattice sum of `thetaL_S` for `c = r/(2p)` -/
def Fm (p : ℕ) (τ : ℂ) (r : Fin 4 → ℤ) (m : Fin 4 → ℤ) : ℂ :=
  cexp (2 * π * I * (τ * (∑ i, ((m i : ℤ) : ℂ) ^ 2) / (4 * (((p : ℝ)) : ℂ) ^ 2) +
    (∑ i, ((m i : ℤ) : ℂ) * ((((r i : ℝ) / (2 * (p : ℝ)) : ℝ)) : ℂ)) / (((p : ℝ)) : ℂ)))

theorem Fm_summable {p : ℕ} (hp : p ≠ 0) {τ : ℂ} (hτ : 0 < τ.im) (r : Fin 4 → ℤ) :
    Summable (Fm p τ r) := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have hP : (((p : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hp'
  set P : ℂ := ((p : ℝ) : ℂ) with hPdef
  have hτ' : 0 < (τ / (4 * P ^ 2)).im := by
    have : (4 * P ^ 2 : ℂ) = ((4 * (p : ℝ) ^ 2 : ℝ) : ℂ) := by simp [hPdef]
    rw [this, Complex.div_ofReal_im]; positivity
  let f : Fin 4 → ℤ → ℂ := fun i n =>
    cexp (2 * π * I * (τ * ((n : ℤ) : ℂ) ^ 2 / (4 * P ^ 2) +
      ((n : ℂ) * ((((r i : ℝ) / (2 * (p : ℝ)) : ℝ)) : ℂ)) / P))
  have hf : ∀ i, Summable fun n => ‖f i n‖ := by
    intro i
    have hs := g1_summable_norm hτ' 0
    refine hs.congr fun n => ?_
    have : f i n = g1 0 (τ / (4 * P ^ 2)) n *
        cexp (((2 * π * ((n : ℝ) * ((r i : ℝ) / (2 * (p : ℝ))) / (p : ℝ)) : ℝ) : ℂ) * I) := by
      simp only [f, g1, ← Complex.exp_add]
      congr 1
      simp only [hPdef]
      push_cast
      ring
    rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have := summable_four_gen f hf
  refine this.congr fun m => ?_
  simp only [Fm, f, Fin.prod_univ_four, ← Complex.exp_add, Fin.sum_univ_four]
  congr 1
  ring


section
variable {p : ℕ}

/-- the actual discriminant module `D = Sh / Lam p` -/
abbrev Qd (p : ℕ) := Sh ⧸ (Lam p).addSubgroupOf Sh

theorem Qd_finite (hp : p ≠ 0) : Finite (Qd p) := by
  haveI : NeZero p := ⟨hp⟩
  apply Nat.finite_of_card_ne_zero
  rw [card_D]
  positivity

/-- a section of the quotient map -/
def secq (p : ℕ) : Qd p → Sh := Function.surjInv (QuotientAddGroup.mk_surjective)

lemma mk_secq (d : Qd p) : (QuotientAddGroup.mk (secq p d) : Qd p) = d :=
  Function.surjInv_eq QuotientAddGroup.mk_surjective d

lemma mk_lam {k : Fin 4 → ℤ} (hk : k ∈ Lam p) :
    (QuotientAddGroup.mk (⟨k, Lam_le_Sh p hk⟩ : Sh) : Qd p) = 0 := by
  rw [QuotientAddGroup.eq_zero_iff]
  simpa [AddSubgroup.mem_addSubgroupOf] using hk

def psi (p : ℕ) : Qd p × Lam p → Sh := fun x => secq p x.1 + ⟨x.2.1, Lam_le_Sh p x.2.2⟩

theorem psi_bij : Function.Bijective (psi p) := by
  constructor
  · rintro ⟨d, k⟩ ⟨d', k'⟩ h
    have h1 := congrArg (fun x : Sh => (QuotientAddGroup.mk x : Qd p)) h
    simp only [psi, QuotientAddGroup.mk_add, mk_secq, mk_lam k.2, mk_lam k'.2, add_zero] at h1
    subst h1
    have h2 := add_left_cancel h
    have : k = k' := Subtype.ext (by simpa using congrArg Subtype.val h2)
    rw [this]
  · intro m
    refine ⟨(QuotientAddGroup.mk m, ⟨(m - secq p (QuotientAddGroup.mk m)).1, ?_⟩), ?_⟩
    · have : (QuotientAddGroup.mk (m - secq p (QuotientAddGroup.mk m)) : Qd p) = 0 := by
        rw [QuotientAddGroup.mk_sub, mk_secq, sub_self]
      rw [QuotientAddGroup.eq_zero_iff] at this
      simpa [AddSubgroup.mem_addSubgroupOf] using this
    · apply Subtype.ext
      simp [psi]

def psiEquiv (p : ℕ) : Qd p × Lam p ≃ Sh := Equiv.ofBijective _ (psi_bij (p := p))

/-- **Finite-coset decomposition of the dual-lattice sum.** -/
theorem coset_decomp [Fintype (Qd p)] (hp : p ≠ 0) {τ : ℂ} (hτ : 0 < τ.im) (r : Fin 4 → ℤ) :
    (∑' m : Fin 4 → ℤ, if Even (∑ i, m i) then Fm p τ r m else 0) =
      ∑ d : Qd p, ∑' k : Lam p, Fm p τ r ((secq p d).1 + k.1) := by
  have hS := Fm_summable hp hτ r
  have h1 : (fun m : Fin 4 → ℤ => if Even (∑ i, m i) then Fm p τ r m else 0) =
      (Sh : Set (Fin 4 → ℤ)).indicator (Fm p τ r) := by
    funext m
    by_cases h : Even (∑ i, m i)
    · rw [if_pos h, Set.indicator_of_mem]; exact h
    · rw [if_neg h, Set.indicator_of_notMem]; exact h
  rw [h1, ← tsum_subtype (Sh : Set (Fin 4 → ℤ)) (Fm p τ r)]
  have h2 : Summable (fun x : Sh => Fm p τ r x.1) := hS.subtype _
  have e1 : (∑' x : (Sh : Set (Fin 4 → ℤ)), Fm p τ r x.1) = ∑' x : Sh, Fm p τ r x.1 := rfl
  rw [e1, ← (psiEquiv p).tsum_eq (fun x : Sh => Fm p τ r x.1)]
  have h3 : Summable (fun x : Qd p × Lam p => Fm p τ r (psiEquiv p x).1) :=
    ((psiEquiv p).summable_iff (f := fun x : Sh => Fm p τ r x.1)).2 h2
  rw [h3.tsum_prod' (fun d => h3.prod_factor d), tsum_fintype]
  rfl

#print axioms coset_decomp

end
