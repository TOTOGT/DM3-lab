import Mathlib
import HurwitzVecS
open Complex Real EulerTheta

noncomputable section

lemma exp_eq_of_int {X Y : ℂ} (z : ℤ) (h : X = Y + (z : ℂ) * (2 * π * I)) : cexp X = cexp Y := by
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- the Fourier phase `e(B(c,d))` on representatives, `B(c,d) = c·d/(2p²)` -/
def ePh (p : ℕ) (r s : Fin 4 → ℤ) : ℂ :=
  cexp (2 * π * I * (((∑ i, r i * s i : ℤ) : ℂ) / (2 * (p : ℂ) ^ 2)))

/-- Each summand over a coset splits as phase × theta-summand (phase constant on the coset). -/
theorem Fm_coset {p : ℕ} (hp : p ≠ 0) (τ : ℂ) {r : Fin 4 → ℤ} (hr : r ∈ Sh) (s : Fin 4 → ℤ)
    {k : Fin 4 → ℤ} (hk : k ∈ Lam p) :
    Fm p τ r (s + k) = ePh p r s *
      cexp (2 * π * I * (τ * (∑ i, (((k i + s i : ℤ)) : ℂ) ^ 2) / (4 * (p : ℂ) ^ 2))) := by
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  obtain ⟨z, hz⟩ := phase_int hk hr
  have hz4 : (k 0 : ℂ) * r 0 + k 1 * r 1 + k 2 * r 2 + k 3 * r 3 = 2 * (p : ℂ) ^ 2 * z := by
    have := hz
    simp only [Fin.sum_univ_four] at this
    exact_mod_cast this
  have hzc : (z : ℂ) = ((k 0 : ℂ) * r 0 + k 1 * r 1 + k 2 * r 2 + k 3 * r 3) / (2 * (p : ℂ) ^ 2) := by
    rw [hz4]; field_simp
  unfold ePh
  rw [← Complex.exp_add]
  unfold Fm
  apply exp_eq_of_int z
  simp only [Fin.sum_univ_four, Pi.add_apply]
  push_cast
  rw [hzc]
  field_simp
  ring


section
variable {p : ℕ}

/-- the theta vector on the actual discriminant module `D = Sh/Lam p` -/
def Thv (p : ℕ) (τ : ℂ) (d : Qd p) : ℂ := thetaR p τ (secq p d).1

/-- the Fourier phase `e(B(c,d))` on classes (via the fixed section) -/
def eB (p : ℕ) (c d : Qd p) : ℂ := ePh p (secq p c).1 (secq p d).1

/-- **Vector S-law, positive Fourier phase.** -/
theorem vecS_pos [Fintype (Qd p)] (hp : p ≠ 0) {τ : ℂ} (hτ : 0 < τ.im) (c : Qd p) :
    Thv p (-1 / τ) c = -(τ ^ 2 / (2 * (p : ℂ) ^ 4)) * ∑ d : Qd p, eB p c d * Thv p τ d := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have key : (∑ d : Qd p, eB p c d * Thv p τ d) =
      ∑' m : Fin 4 → ℤ, if Even (∑ i, m i) then Fm p τ (secq p c).1 m else 0 := by
    rw [coset_decomp hp hτ]
    refine Finset.sum_congr rfl fun d _ => ?_
    have h := fun k : Lam p => Fm_coset hp τ (secq p c).2 (secq p d).1 k.2
    calc eB p c d * Thv p τ d
        = ePh p (secq p c).1 (secq p d).1 * ∑' k : Lam p, cexp (2 * π * I * (τ *
            (∑ i, (((k.1 i + (secq p d).1 i : ℤ)) : ℂ) ^ 2) / (4 * (p : ℂ) ^ 2))) := by
          unfold eB Thv; rw [thetaR_eq_lam hp]
      _ = ∑' k : Lam p, ePh p (secq p c).1 (secq p d).1 * cexp (2 * π * I * (τ *
            (∑ i, (((k.1 i + (secq p d).1 i : ℤ)) : ℂ) ^ 2) / (4 * (p : ℂ) ^ 2))) :=
          (tsum_mul_left).symm
      _ = _ := (tsum_congr fun k => (h k).symm)
  rw [key]
  unfold Thv thetaR
  rw [thetaL_S hp0 hτ]
  simp only [Complex.ofReal_natCast]
  rfl

lemma secq_neg (d : Qd p) :
    ∃ k ∈ Lam p, (secq p (-d)).1 = -(secq p d).1 + k := by
  have h : (QuotientAddGroup.mk (secq p (-d) + secq p d) : Qd p) = 0 := by
    rw [QuotientAddGroup.mk_add, mk_secq, mk_secq, neg_add_cancel]
  rw [QuotientAddGroup.eq_zero_iff] at h
  have h' : ((secq p (-d)).1 + (secq p d).1) ∈ Lam p := by
    simpa [AddSubgroup.mem_addSubgroupOf] using h
  exact ⟨_, h', by abel⟩

/-- **theta_neg on classes**: `Θ_{-d} = Θ_d`. -/
theorem Thv_neg (hp : p ≠ 0) (τ : ℂ) (d : Qd p) : Thv p τ (-d) = Thv p τ d := by
  obtain ⟨k, hk, hk'⟩ := secq_neg d
  unfold Thv
  rw [hk', thetaR_shift hp τ _ hk, thetaR_neg]

/-- the phase at the negated class: `e(B(c,-d)) = e(-B(c,d))` -/
theorem eB_neg (hp : p ≠ 0) (c d : Qd p) :
    eB p c (-d) = cexp (-(2 * π * I * (((∑ i, (secq p c).1 i * (secq p d).1 i : ℤ) : ℂ) /
      (2 * (p : ℂ) ^ 2)))) := by
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  obtain ⟨k, hk, hk'⟩ := secq_neg d
  obtain ⟨z, hz⟩ := phase_int hk (secq p c).2
  unfold eB ePh
  rw [hk']
  apply exp_eq_of_int z
  have hz' : ((∑ i, k i * (secq p c).1 i : ℤ) : ℂ) = 2 * (p : ℂ) ^ 2 * z := by exact_mod_cast hz
  have e1z : (∑ i, (secq p c).1 i * (-(secq p d).1 + k) i : ℤ) =
      -(∑ i, (secq p c).1 i * (secq p d).1 i : ℤ) + ∑ i, k i * (secq p c).1 i := by
    simp only [Fin.sum_univ_four, Pi.add_apply, Pi.neg_apply]; ring
  have e1 : ((∑ i, (secq p c).1 i * (-(secq p d).1 + k) i : ℤ) : ℂ) =
      -((∑ i, (secq p c).1 i * (secq p d).1 i : ℤ) : ℂ) + ((∑ i, k i * (secq p c).1 i : ℤ) : ℂ) := by
    rw [e1z]; push_cast; ring
  rw [e1, hz']
  field_simp

/-- the phase with negative sign, used by `rhoTot` -/
def eBn (p : ℕ) (c d : Qd p) : ℂ :=
  cexp (-(2 * π * I * (((∑ i, (secq p c).1 i * (secq p d).1 i : ℤ) : ℂ) / (2 * (p : ℂ) ^ 2))))

/-- **Vector S-law, negative Fourier phase** (`rhoTot` convention):
`Θ_c(-1/τ) = -(τ²/(2p⁴)) ∑_d e(-B(c,d)) Θ_d(τ)`. -/
theorem vecS_neg [Fintype (Qd p)] (hp : p ≠ 0) {τ : ℂ} (hτ : 0 < τ.im) (c : Qd p) :
    Thv p (-1 / τ) c = -(τ ^ 2 / (2 * (p : ℂ) ^ 4)) * ∑ d : Qd p, eBn p c d * Thv p τ d := by
  rw [vecS_pos hp hτ c]
  congr 1
  rw [← Equiv.sum_comp (Equiv.neg (Qd p)) (fun d => eB p c d * Thv p τ d)]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Equiv.neg_apply]
  rw [eB_neg hp, Thv_neg hp]
  rfl

end

#print axioms Fm_coset
#print axioms vecS_pos
#print axioms Thv_neg
#print axioms eB_neg
#print axioms vecS_neg
