import Mathlib
import HurwitzL5b
import EulerP2J
open Section71d EulerP2 Complex Real

noncomputable section

section
variable (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2))
  (hxy : x' ^ 2 + y' ^ 2 = -1) (hodd : Odd p)

/-- **The transported theta vector** in the `rhoTot` index space `D₂ → (A×A → ℂ)`. -/
def ThT (τ : ℂ) : EulerP2G.WD (p ^ 2) :=
  fun ε w => Thv p τ ((Edisc p hp2 x' y' hxy hodd).symm (ε, w))

lemma exp_half_pos (b : Fin 2) : cexp (2 * π * I * ((b.val : ℚ) / 2 : ℚ)) = EulerP2G.sg b := by
  fin_cases b
  · simp [EulerP2G.sg]
  · simp [EulerP2G.sg]
    have : (2 * (π : ℂ) * I * 2⁻¹) = (π * I) := by ring
    rw [this, Complex.exp_pi_mul_I]

/-- **T-phase transport**: `e(q(d)) = (±1)·e_P(u·v)` for `(ε,(u,v)) = E d`. -/
theorem eT_transport (d : Qd p) :
    cexp (2 * π * I * (((qm p (secq p d).1 : ℚ)) : ℂ)) =
      EulerP2G.sg (EulerP2G.q2 (Edisc p hp2 x' y' hxy hodd d).1) *
        EulerP2G.e (p ^ 2) ((Edisc p hp2 x' y' hxy hodd d).2.1 ⬝ᵥ (Edisc p hp2 x' y' hxy hodd d).2.2) := by
  have hmS : (secq p d).1 ∈ Sh := (secq p d).2
  have hd : (QuotientAddGroup.mk (⟨(secq p d).1, hmS⟩ : Sh) : Qd p) = d := mk_secq d
  have q1 := Dfull_q p hp2 x' y' hxy hodd (secq p d).1 hmS
  rw [hd] at q1
  set X := Dfull p hp2 x' y' hxy hodd d with hX
  set n : ZMod (p ^ 2) := X.2.1 ⬝ᵥ X.2.2 with hn
  have h0 : ((((qm p (secq p d).1 : ℚ) -
      (((EulerP2G.q2 (d2adapt X.1)).val : ℚ) / 2 + ((n.val : ℕ) : ℚ) / ((p ^ 2 : ℕ) : ℚ)) : ℚ)) :
        AddCircle (1 : ℚ)) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_add, q1, q2_compat]
    unfold qHyp qZ
    simp only [hn]
    abel
  obtain ⟨k, hk⟩ := (circ_eq_zero_iff _).mp h0
  have hkC : ((qm p (secq p d).1 : ℚ) : ℂ) =
      ((EulerP2G.q2 (d2adapt X.1)).val : ℂ) / 2 + (n.val : ℂ) / ((p ^ 2 : ℕ) : ℂ) + (k : ℂ) := by
    have hk' : (qm p (secq p d).1 : ℚ) =
        (((EulerP2G.q2 (d2adapt X.1)).val : ℚ) / 2 + ((n.val : ℕ) : ℚ) / ((p ^ 2 : ℕ) : ℚ)) + k := by
      linarith
    have := congrArg (fun r : ℚ => (r : ℂ)) hk'
    push_cast at this ⊢
    exact this
  show cexp _ = EulerP2G.sg (EulerP2G.q2 (d2adapt X.1)) * EulerP2G.e (p ^ 2) n
  have h2 : EulerP2G.e (p ^ 2) n = cexp (2 * π * I * (n.val : ℂ) / ((p ^ 2 : ℕ) : ℂ)) := by
    show ZMod.stdAddChar n = _
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rw [h2, ← exp_half_pos, ← Complex.exp_add]
  apply exp_eq_of_int k
  rw [hkC]
  push_cast
  ring

end
