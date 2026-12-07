import Mathlib
import HurwitzL5a
import HurwitzVecS2
open Section71d EulerP2 Complex Real

noncomputable section

section
variable (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2))
  (hxy : x' ^ 2 + y' ^ 2 = -1) (hodd : Odd p)

/-- **The actual discriminant module, transported to the `rhoTot` index space**:
`Qd p ≃+ D₂ × (A × A)`, `A = (ℤ/p²)²`, with `D₂ = Fin 2 × Fin 2`. -/
def Edisc : Qd p ≃+ EulerP2G.D2 × (EulerP2G.A (p ^ 2) × EulerP2G.A (p ^ 2)) :=
  (Dfull p hp2 x' y' hxy hodd).trans (AddEquiv.prodCongr d2adapt (AddEquiv.refl _))

theorem Edisc_fst (c : Qd p) :
    (Edisc p hp2 x' y' hxy hodd c).1 = d2adapt (Dfull p hp2 x' y' hxy hodd c).1 := rfl

theorem Edisc_snd (c : Qd p) :
    (Edisc p hp2 x' y' hxy hodd c).2 = (Dfull p hp2 x' y' hxy hodd c).2 := rfl

lemma e_neg_inv (P : ℕ) [NeZero P] (n : ZMod P) :
    EulerP2G.e P (-n) = cexp (-(2 * π * I * (n.val : ℂ) / (P : ℂ))) := by
  have h : EulerP2G.e P (-n) = (EulerP2G.e P n)⁻¹ := AddChar.map_neg_eq_inv _ n
  rw [h]
  have h2 : EulerP2G.e P n = cexp (2 * π * I * (n.val : ℂ) / (P : ℂ)) := by
    show ZMod.stdAddChar n = _
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rw [h2, ← Complex.exp_neg]

lemma exp_half_sg (b : Fin 2) : cexp (-(2 * π * I * ((b.val : ℚ) / 2 : ℚ))) = EulerP2G.sg b := by
  fin_cases b
  · simp [EulerP2G.sg]
  · simp [EulerP2G.sg]
    have : -(2 * (π : ℂ) * I * 2⁻¹) = -(π * I) := by ring
    rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

/-- **Pairing compatibility.**  For classes `c, d` with transported images `(ε,w)`, `(ε',w')`:
`e(-B(c,d)) = sg(b₂(ε,ε')) · e_P(-(u·v' + u'·v))`. -/
theorem eBn_transport (c d : Qd p) :
    eBn p c d =
      EulerP2G.sg (EulerP2G.b2 (Edisc p hp2 x' y' hxy hodd c).1 (Edisc p hp2 x' y' hxy hodd d).1) *
      EulerP2G.e (p ^ 2) (-((Edisc p hp2 x' y' hxy hodd c).2.1 ⬝ᵥ (Edisc p hp2 x' y' hxy hodd d).2.2 +
        (Edisc p hp2 x' y' hxy hodd d).2.1 ⬝ᵥ (Edisc p hp2 x' y' hxy hodd c).2.2)) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp0
  set m := (secq p c).1 with hm
  set m' := (secq p d).1 with hm'
  have hmS : m ∈ Sh := (secq p c).2
  have hmS' : m' ∈ Sh := (secq p d).2
  have hmm : m + m' ∈ Sh := Sh.add_mem hmS hmS'
  -- polarization in ℚ
  have hpol : (((∑ i, m i * m' i : ℤ) : ℚ) / (2 * (p : ℚ) ^ 2)) =
      qm p (m + m') - qm p m - qm p m' := by
    have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp0
    unfold qm
    simp only [Pi.add_apply]
    push_cast
    simp only [Fin.sum_univ_four]
    field_simp
    ring
  -- classes
  have hc : (QuotientAddGroup.mk (⟨m, hmS⟩ : Sh) : Qd p) = c := mk_secq c
  have hd : (QuotientAddGroup.mk (⟨m', hmS'⟩ : Sh) : Qd p) = d := mk_secq d
  have hcd : (QuotientAddGroup.mk (⟨m + m', hmm⟩ : Sh) : Qd p) = c + d := by
    rw [← hc, ← hd]; rfl
  have q1 := Dfull_q p hp2 x' y' hxy hodd m hmS
  have q2' := Dfull_q p hp2 x' y' hxy hodd m' hmS'
  have q12 := Dfull_q p hp2 x' y' hxy hodd (m + m') hmm
  rw [hc] at q1
  rw [hd] at q2'
  rw [hcd, map_add] at q12
  -- circle identity
  set X := Dfull p hp2 x' y' hxy hodd c with hX
  set Y := Dfull p hp2 x' y' hxy hodd d with hY
  simp only [Prod.fst_add, Prod.snd_add] at q12
  set n : ZMod (p ^ 2) := X.2.1 ⬝ᵥ Y.2.2 + Y.2.1 ⬝ᵥ X.2.2 with hn
  have hdot : (X.2.1 + Y.2.1) ⬝ᵥ (X.2.2 + Y.2.2) =
      X.2.1 ⬝ᵥ X.2.2 + Y.2.1 ⬝ᵥ Y.2.2 + n := by
    simp only [hn, add_dotProduct, dotProduct_add]; abel
  have e2 := b2_compat X.1 Y.1
  have hAC : (((∑ i, m i * m' i : ℤ) : ℚ) / (2 * (p : ℚ) ^ 2) : ℚ) = _ := rfl
  have hAC2 : ((((∑ i, m i * m' i : ℤ) : ℚ) / (2 * (p : ℚ) ^ 2) : ℚ) : AddCircle (1 : ℚ)) =
      ((((EulerP2G.b2 (d2adapt X.1) (d2adapt Y.1)).val : ℚ) / 2 : ℚ) : AddCircle (1 : ℚ)) +
        qZ (p ^ 2) n := by
    rw [hpol, AddCircle.coe_sub, AddCircle.coe_sub, q12, q1, q2', ← e2]
    unfold qHyp
    simp only [Prod.fst_add, Prod.snd_add]
    rw [hdot, qZ_add, qZ_add]
    abel
  have h0 : (((((∑ i, m i * m' i : ℤ) : ℚ) / (2 * (p : ℚ) ^ 2) -
      (((EulerP2G.b2 (d2adapt X.1) (d2adapt Y.1)).val : ℚ) / 2 +
        ((n.val : ℕ) : ℚ) / ((p ^ 2 : ℕ) : ℚ)) : ℚ)) : AddCircle (1 : ℚ)) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_add, hAC2]
    unfold qZ
    abel
  obtain ⟨k, hk⟩ := (circ_eq_zero_iff _).mp h0
  have hkC : ((∑ i, m i * m' i : ℤ) : ℂ) / (2 * (p : ℂ) ^ 2) =
      ((EulerP2G.b2 (d2adapt X.1) (d2adapt Y.1)).val : ℂ) / 2 +
        (n.val : ℂ) / ((p ^ 2 : ℕ) : ℂ) + (k : ℂ) := by
    have hk' : (((∑ i, m i * m' i : ℤ) : ℚ) / (2 * (p : ℚ) ^ 2)) =
        (((EulerP2G.b2 (d2adapt X.1) (d2adapt Y.1)).val : ℚ) / 2 +
          ((n.val : ℕ) : ℚ) / ((p ^ 2 : ℕ) : ℚ)) + k := by linarith
    have := congrArg (fun r : ℚ => (r : ℂ)) hk'
    push_cast at this ⊢
    exact this
  unfold eBn
  show cexp _ = EulerP2G.sg (EulerP2G.b2 (d2adapt X.1) (d2adapt Y.1)) * EulerP2G.e (p ^ 2) (-n)
  rw [e_neg_inv, ← exp_half_sg, ← Complex.exp_add]
  apply exp_eq_of_int (-k)
  rw [hkC]
  push_cast
  ring

end
