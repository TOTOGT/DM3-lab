import Mathlib
import HurwitzL5c
import HurwitzVecT
open Section71d EulerP2 Complex Real

noncomputable section

section
variable (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2))
  (hxy : x' ^ 2 + y' ^ 2 = -1) (hodd : Odd p)

/-- **T-law for the transported vector, in the `rhoTot` form**: `Θ(τ+1) = Ttot Θ(τ)`. -/
theorem ThT_T (τ : ℂ) :
    ThT p hp2 x' y' hxy hodd (τ + 1) = EulerP2G.Ttot (p ^ 2) (ThT p hp2 x' y' hxy hodd τ) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  funext ε w
  set c := (Edisc p hp2 x' y' hxy hodd).symm (ε, w) with hc
  have hE : Edisc p hp2 x' y' hxy hodd c = (ε, w) := by simp [hc]
  show Thv p (τ + 1) c = _
  rw [vecT hp0 τ c, eT_transport p hp2 x' y' hxy hodd c, hE]
  simp only [EulerP2G.Ttot, EulerP2G.tens, EulerP2G.mact, EulerP2G.pw, EulerP2G.TL,
    LinearMap.coe_mk, AddHom.coe_mk, EulerP2G.Tact, EulerP2G.T2, Matrix.diagonal_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ε]
  · simp only [if_true, EulerP2G.sg_q2]
    have h : ThT p hp2 x' y' hxy hodd τ ε w = Thv p τ c := rfl
    rw [h]; ring
  · intro b _ hb; simp [hb.symm]
  · intro h; exact absurd (Finset.mem_univ ε) h

/-- **S-law for the transported vector, in the `rhoTot` form**: for `Im τ > 0`,
`Θ(−1/τ) = τ² • Stot Θ(τ)`. -/
theorem ThT_S {τ : ℂ} (hτ : 0 < τ.im) :
    ThT p hp2 x' y' hxy hodd (-1 / τ) =
      τ ^ 2 • EulerP2G.Stot (p ^ 2) (ThT p hp2 x' y' hxy hodd τ) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  haveI := Qd_finite hp0
  haveI : Fintype (Qd p) := Fintype.ofFinite _
  funext ε w
  set c := (Edisc p hp2 x' y' hxy hodd).symm (ε, w) with hc
  have hE : Edisc p hp2 x' y' hxy hodd c = (ε, w) := by simp [hc]
  show Thv p (-1 / τ) c = _
  rw [vecS_neg hp0 hτ c]
  rw [← Equiv.sum_comp (Edisc p hp2 x' y' hxy hodd).toEquiv.symm
    (fun d => eBn p c d * Thv p τ d)]
  rw [Fintype.sum_prod_type]
  simp only [EulerP2G.Stot, EulerP2G.tens, EulerP2G.mact, EulerP2G.pw, EulerP2G.SL,
    LinearMap.coe_mk, AddHom.coe_mk, EulerP2G.Sact, EulerP2G.S2, Matrix.of_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε' _ => ?_
  refine Finset.sum_congr rfl fun w' _ => ?_
  have hB := eBn_transport p hp2 x' y' hxy hodd c ((Edisc p hp2 x' y' hxy hodd).symm (ε', w'))
  have hE' : Edisc p hp2 x' y' hxy hodd ((Edisc p hp2 x' y' hxy hodd).symm (ε', w')) = (ε', w') := by
    simp
  rw [hE, hE'] at hB
  simp only [EulerP2G.sg_b2] at hB
  have h0 : (Edisc p hp2 x' y' hxy hodd).toEquiv.symm (ε', w') =
      (Edisc p hp2 x' y' hxy hodd).symm (ε', w') := rfl
  rw [h0, hB]
  have h1 : ThT p hp2 x' y' hxy hodd τ ε' w' =
      Thv p τ ((Edisc p hp2 x' y' hxy hodd).symm (ε', w')) := rfl
  rw [h1]
  have hP : (((p ^ 2 : ℕ) : ℂ) ^ 2) = (p : ℂ) ^ 4 := by push_cast; ring
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp0
  rw [hP]
  field_simp

end
