import Mathlib
import HurwitzIso2
open Section71d EulerP2

noncomputable section

/-- the 2-primary quadratic form on `(ℤ/2)²`: `0` on `0`, `1/2` on the three nonzero classes -/
def q2 (a : ZMod 2 × ZMod 2) : AddCircle (1 : ℚ) :=
  if a = 0 then 0 else (((1 : ℚ) / 2 : ℚ) : AddCircle (1 : ℚ))

lemma q2_eq (a : ZMod 2 × ZMod 2) :
    q2 a = (((if a = 0 then (0 : ℚ) else 1 / 2 : ℚ)) : AddCircle (1 : ℚ)) := by
  unfold q2; split_ifs <;> simp

/-- scalar decomposition `m = p²m + (1−p²)m` of the norm -/
lemma qm_decomp (p : ℕ) (hp : p ≠ 0) (m : Fin 4 → ℤ) :
    qm p m = qm p ((p : ℤ) ^ 2 • m) + qm p ((1 - (p : ℤ) ^ 2) • m) +
      ((∑ i, m i * ((1 - (p : ℤ) ^ 2) • m) i : ℤ) : ℚ) / 2 := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have e : (∑ i, m i ^ 2 : ℤ) = (∑ i, ((p : ℤ) ^ 2 • m) i ^ 2) +
      (∑ i, ((1 - (p : ℤ) ^ 2) • m) i ^ 2) +
      2 * (p : ℤ) ^ 2 * ∑ i, m i * ((1 - (p : ℤ) ^ 2) • m) i := by
    simp only [Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]; ring
  unfold qm
  rw [e]
  push_cast
  field_simp
  ring

theorem Dequiv_q (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2))
    (hxy : x' ^ 2 + y' ^ 2 = -1) (hodd : Odd p) (m : Fin 4 → ℤ) (hm : m ∈ Sh) :
    (((qm p m : ℚ)) : AddCircle (1 : ℚ)) =
      q2 (Dequiv p hp2 x' y' hxy hodd (QuotientAddGroup.mk ⟨m, hm⟩)).1 +
        qM p (Dequiv p hp2 x' y' hxy hodd (QuotientAddGroup.mk ⟨m, hm⟩)).2 := by
  rw [Dequiv_mk]
  have hz : (1 - (p : ℤ) ^ 2) • m ∈ Lam 1 := (primary_decomp hodd m).2
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h1 : (Ghom p x' y' hodd ⟨m, hm⟩).1 = phi2 m := rfl
  have h2 : (Ghom p x' y' hodd ⟨m, hm⟩).2 = red_p_sq p x' y' (toQ ((1 - (p : ℤ) ^ 2) • m)) := rfl
  rw [h1, h2, q2_eq,
    ← q_class_eq_qM p hp2 x' y' hxy (QH_toQ hz), ← AddCircle.coe_add]
  obtain ⟨k1, hk1⟩ := q_embed hodd m
  obtain ⟨k2, hk2⟩ := q1_values hm
  obtain ⟨c, hc⟩ := primary_orth hm hz
  refine circ_eq _ _ (k1 + k2 + c) ?_
  rw [qm_decomp p hp0 m, hk1, hk2, hc, normSq_toQ]
  have hqz : qm p ((1 - (p : ℤ) ^ 2) • m) =
      ((∑ i, ((1 - (p : ℤ) ^ 2) • m) i ^ 2 : ℤ) : ℚ) / 4 / ((p ^ 2 : ℕ) : ℚ) := by
    unfold qm; push_cast; field_simp
  rw [hqz]
  push_cast
  ring

/-- hyperbolic coordinates in the p-part -/
def Dfull (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2))
    (hxy : x' ^ 2 + y' ^ 2 = -1) (hodd : Odd p) :
    (Sh ⧸ (Lam p).addSubgroupOf Sh) ≃+
      (ZMod 2 × ZMod 2) × ((Fin 2 → ZMod (p ^ 2)) × (Fin 2 → ZMod (p ^ 2))) :=
  (Dequiv p hp2 x' y' hxy hodd).trans (AddEquiv.prodCongr (AddEquiv.refl _) hypSplit)

/-- **Quadratic-form preservation for the full index space**:
`q_D[m] = q₂(ε) + (u·v)/p² (mod ℤ)`. -/
theorem Dfull_q (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2))
    (hxy : x' ^ 2 + y' ^ 2 = -1) (hodd : Odd p) (m : Fin 4 → ℤ) (hm : m ∈ Sh) :
    (((qm p m : ℚ)) : AddCircle (1 : ℚ)) =
      q2 (Dfull p hp2 x' y' hxy hodd (QuotientAddGroup.mk ⟨m, hm⟩)).1 +
        qHyp p (Dfull p hp2 x' y' hxy hodd (QuotientAddGroup.mk ⟨m, hm⟩)).2 := by
  rw [Dequiv_q p hp2 x' y' hxy hodd m hm, qM_eq_qHyp]
  rfl

theorem Dfull_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2))
    (hxy : x' ^ 2 + y' ^ 2 = -1) (hodd : Odd p) :
    Dfull p hp2 x' y' hxy hodd 0 = 0 := map_zero _

theorem Dfull_neg (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2))
    (hxy : x' ^ 2 + y' ^ 2 = -1) (hodd : Odd p) (d) :
    Dfull p hp2 x' y' hxy hodd (-d) = -Dfull p hp2 x' y' hxy hodd d := map_neg _ _

#print axioms qm_decomp
#print axioms Dequiv_q
#print axioms Dfull_q
#print axioms Dfull_zero
#print axioms Dfull_neg
