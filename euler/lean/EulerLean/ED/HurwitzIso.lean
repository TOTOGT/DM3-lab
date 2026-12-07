import Mathlib
import EulerP2F
import HurwitzTwo
open Section71d EulerP2

noncomputable section

/-- the quaternion `z/2` attached to a doubled integer vector -/
def toQ (z : Fin 4 → ℤ) : Quaternion ℚ :=
  ⟨(z 0 : ℚ) / 2, (z 1 : ℚ) / 2, (z 2 : ℚ) / 2, (z 3 : ℚ) / 2⟩

lemma toQ_add (a b : Fin 4 → ℤ) : toQ (a + b) = toQ a + toQ b := by
  ext <;> simp [toQ] <;> ring

lemma toQ_zero : toQ 0 = 0 := by ext <;> simp [toQ] <;> rfl

lemma toQ_smul (n : ℤ) (z : Fin 4 → ℤ) : toQ (n • z) = (n : ℚ) • toQ z := by
  ext <;> simp [toQ] <;> ring

lemma toQ_inj {a b : Fin 4 → ℤ} (h : toQ a = toQ b) : a = b := by
  have h0 := congrArg (fun q : Quaternion ℚ => q.re) h
  have h1 := congrArg (fun q : Quaternion ℚ => q.imI) h
  have h2 := congrArg (fun q : Quaternion ℚ => q.imJ) h
  have h3 := congrArg (fun q : Quaternion ℚ => q.imK) h
  simp only [toQ] at h0 h1 h2 h3
  funext i; fin_cases i
  · simpa using (by linarith : (a 0 : ℚ) = b 0)
  · simpa using (by linarith : (a 1 : ℚ) = b 1)
  · simpa using (by linarith : (a 2 : ℚ) = b 2)
  · simpa using (by linarith : (a 3 : ℚ) = b 3)

lemma normSq_toQ (z : Fin 4 → ℤ) :
    Quaternion.normSq (toQ z) = ((∑ i, z i ^ 2 : ℤ) : ℚ) / 4 := by
  simp [Quaternion.normSq_def', toQ, Fin.sum_univ_four]; ring

/-- `Lam 1` is exactly the Hurwitz order in doubled coordinates -/
theorem QH_toQ {z : Fin 4 → ℤ} (hz : z ∈ Lam 1) : QH (toQ z) := by
  obtain ⟨n, e, h⟩ := hz
  simp only [Nat.cast_one, one_pow, one_mul] at h
  unfold QH Section71c.H
  rcases Int.even_or_odd' e with ⟨k, rfl | rfl⟩
  · left
    refine ⟨n 0 + k, n 1 + k, n 2 + k, n 3 + k, ?_, ?_, ?_, ?_⟩ <;>
      simp [toQ, h] <;> ring
  · right
    refine ⟨n 0 + k, n 1 + k, n 2 + k, n 3 + k, ?_, ?_, ?_, ?_⟩ <;>
      simp [toQ, h] <;> ring

theorem QH_inv {x : Quaternion ℚ} (hx : QH x) : ∃ z ∈ Lam 1, x = toQ z := by
  unfold QH Section71c.H at hx
  rcases hx with ⟨p, q, r, s, h1, h2, h3, h4⟩ | ⟨p, q, r, s, h1, h2, h3, h4⟩
  · refine ⟨![2 * p, 2 * q, 2 * r, 2 * s], ⟨![p, q, r, s], 0, fun i => by fin_cases i <;> simp⟩, ?_⟩
    ext <;> simp [toQ, h1, h2, h3, h4]
  · refine ⟨![2 * p + 1, 2 * q + 1, 2 * r + 1, 2 * s + 1],
      ⟨![p, q, r, s], 1, fun i => by fin_cases i <;> simp⟩, ?_⟩
    ext <;> simp [toQ, h1, h2, h3, h4] <;> ring

section
variable (p : ℕ) [Fact p.Prime] (x' y' : ZMod (p ^ 2))

/-- the reduction `Lam 1 →+ M₂(ℤ/p²)` -/
def Rhom : Lam 1 →+ Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) where
  toFun z := red_p_sq p x' y' (toQ z.1)
  map_zero' := by simp [toQ_zero, red_p_sq_zero]
  map_add' a b := by
    simp only [AddSubgroup.coe_add, toQ_add]
    exact red_p_sq_add p x' y' (QH_toQ a.2) (QH_toQ b.2)

theorem Rhom_p2 (hp2 : p ≠ 2) (hxy : x' ^ 2 + y' ^ 2 = -1) (u : Lam 1) :
    Rhom p x' y' (((p : ℤ) ^ 2) • u) = 0 := by
  show red_p_sq p x' y' (toQ (((p : ℤ) ^ 2 • u : Lam 1)).1) = 0
  rw [red_p_sq_ker_iff p hp2 x' y' hxy (QH_toQ (((p : ℤ) ^ 2 • u : Lam 1)).2)]
  refine ⟨toQ u.1, QH_toQ u.2, ?_⟩
  rw [AddSubgroup.coe_zsmul, toQ_smul]; push_cast; rfl

/-- p-part of a class: `m ↦ (1-p²)m ∈ Lam 1` -/
def pHom (hodd : Odd p) : Sh →+ Lam 1 where
  toFun m := ⟨(1 - (p : ℤ) ^ 2) • m.1, (primary_decomp hodd m.1).2⟩
  map_zero' := by ext; simp
  map_add' a b := by ext; simp; ring

/-- the combined homomorphism `Sh → (ℤ/2)² × M₂(ℤ/p²)` -/
def Ghom (hodd : Odd p) :
    Sh →+ (ZMod 2 × ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) :=
  EulerLean.Hurwitz.phiSh.prod ((Rhom p x' y').comp (pHom p hodd))

end

#print axioms QH_toQ
#print axioms QH_inv
#print axioms Rhom_p2
