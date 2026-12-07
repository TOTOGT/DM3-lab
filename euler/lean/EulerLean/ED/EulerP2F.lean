import EulerP2Ext

/-!
# EulerP2F.lean : F1-F3, the finite quadratic module O/p²O ≅ M₂(ℤ/p²) with q = det/p² and its hyperbolic splitting
(UNREVIEWED, cloud-compiled only; scratch.  Imports the audited EulerP2 and EulerP2Ext unchanged.)

F1  additive quotient equivalence  Hur ⧸ p²Hur ≃+ M₂(ZMod p²)  and its cardinality p⁸
F2  integrality of the polar form from norm integrality; q well defined on classes; q(red x) = N(x)/p² mod ℤ
F3  hyperbolic coordinates M ↦ (u, v) with det M = u·v, additivity/polarization, nondegenerate pairing
No Fourier, Poisson, modular-form or geometric content.
-/

namespace EulerP2
open Section71d Section74b

/-! ## F2, norm side: polarization and integrality -/

theorem normSq_nat' {x : Quaternion ℚ} (hx : QH x) : ∃ n : ℕ, Quaternion.normSq x = (n : ℚ) :=
  Section73c.normSq_nat hx

/-- the polar form `B(x,y) = N(x+y) - N(x) - N(y)` takes integer values on the Hurwitz order -/
theorem bilin_int {x y : Quaternion ℚ} (hx : QH x) (hy : QH y) :
    ∃ k : ℤ, Quaternion.normSq (x + y) - Quaternion.normSq x - Quaternion.normSq y = (k : ℚ) := by
  obtain ⟨a, ha⟩ := normSq_nat' hx
  obtain ⟨b, hb⟩ := normSq_nat' hy
  obtain ⟨c, hc⟩ := normSq_nat' (QH_add' hx hy)
  exact ⟨(c : ℤ) - a - b, by rw [ha, hb, hc]; push_cast; ring⟩

theorem normSq_add_smul (N : ℕ) (x z : Quaternion ℚ) :
    Quaternion.normSq (x + (N : ℚ) • z) =
      Quaternion.normSq x
        + (N : ℚ) * (Quaternion.normSq (x + z) - Quaternion.normSq x - Quaternion.normSq z)
        + (N : ℚ) ^ 2 * Quaternion.normSq z := by
  simp only [Quaternion.normSq_def']
  simp
  ring

/-- `N(y + N z) = N(y) + N·k` with `k` an integer, for Hurwitz `y`, `z` -/
theorem normSq_congr (N : ℕ) {y z : Quaternion ℚ} (hy : QH y) (hz : QH z) :
    ∃ k : ℤ, Quaternion.normSq (y + (N : ℚ) • z) = Quaternion.normSq y + (N : ℚ) * k := by
  obtain ⟨b, hb⟩ := bilin_int hy hz
  obtain ⟨n, hn⟩ := normSq_nat' hz
  refine ⟨b + (N : ℤ) * n, ?_⟩
  rw [normSq_add_smul, hb, hn]
  push_cast
  ring

/-! ## the finite circle valued form on `ZMod P` -/

section circle

theorem circ_eq (a b : ℚ) (k : ℤ) (h : a = b + k) :
    ((a : ℚ) : AddCircle (1 : ℚ)) = ((b : ℚ) : AddCircle (1 : ℚ)) := by
  have h0 : (((a - b : ℚ)) : AddCircle (1 : ℚ)) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨k, by simp [h]⟩
  rwa [AddCircle.coe_sub, sub_eq_zero] at h0

theorem circ_eq_zero_iff (a : ℚ) : ((a : ℚ) : AddCircle (1 : ℚ)) = 0 ↔ ∃ k : ℤ, a = k := by
  rw [AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by simpa using hn.symm⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by simp [hn]⟩

variable (P : ℕ) [NeZero P]

/-- `n ↦ val(n)/P  mod ℤ` -/
noncomputable def qZ (n : ZMod P) : AddCircle (1 : ℚ) :=
  (((n.val : ℕ) : ℚ) / (P : ℚ) : ℚ)

theorem P_pos_Q : (0 : ℚ) < (P : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)

theorem qZ_natCast (n : ℕ) : qZ P (n : ZMod P) = (((n : ℚ) / (P : ℚ) : ℚ) : AddCircle (1 : ℚ)) := by
  unfold qZ
  rw [ZMod.val_natCast]
  have hP : (P : ℚ) ≠ 0 := (P_pos_Q P).ne'
  have h := Nat.div_add_mod n P
  generalize n / P = q at h
  generalize n % P = r at h
  have h' : (n : ℚ) = (P : ℚ) * (q : ℚ) + (r : ℚ) := by exact_mod_cast h.symm
  refine circ_eq _ _ (-(q : ℤ)) ?_
  push_cast
  field_simp
  linarith [h']

theorem qZ_add (a b : ZMod P) : qZ P (a + b) = qZ P a + qZ P b := by
  have ha : a = ((a.val : ℕ) : ZMod P) := (ZMod.natCast_zmod_val a).symm
  have hb : b = ((b.val : ℕ) : ZMod P) := (ZMod.natCast_zmod_val b).symm
  have hab : a + b = (((a.val + b.val : ℕ)) : ZMod P) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hab, qZ_natCast]
  unfold qZ
  rw [← AddCircle.coe_add]
  congr 1
  push_cast
  ring

theorem qZ_eq_zero_iff (n : ZMod P) : qZ P n = 0 ↔ n = 0 := by
  constructor
  · intro h
    unfold qZ at h
    obtain ⟨k, hk⟩ := (circ_eq_zero_iff _).mp h
    have hP := P_pos_Q P
    have hv : ((n.val : ℕ) : ℤ) = (P : ℤ) * k := by
      have : ((n.val : ℕ) : ℚ) = (P : ℚ) * k := by
        field_simp at hk
        linarith
      exact_mod_cast this
    have hlt : ((n.val : ℕ) : ℤ) < (P : ℤ) := by exact_mod_cast ZMod.val_lt n
    have hge : (0 : ℤ) ≤ ((n.val : ℕ) : ℤ) := by positivity
    have hPz : (0 : ℤ) < (P : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · nlinarith
      · nlinarith
    rw [hk0, mul_zero] at hv
    exact (ZMod.val_eq_zero n).mp (by exact_mod_cast hv)
  · rintro rfl
    unfold qZ
    simp

end circle

/-! ## F2 : the form `q = det/p²` on `M₂(ℤ/p²)` and its compatibility with `N/p²` -/

section F2
variable (p : ℕ) [Fact p.Prime]

instance : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩

/-- the finite quadratic form `q(M) = det M / p²  mod ℤ` -/
noncomputable def qM (M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) : AddCircle (1 : ℚ) :=
  qZ (p ^ 2) M.det

/-- determinant compatibility: `q(red x) = N(x)/p²` -/
theorem qM_red (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2)) (hxy : x' ^ 2 + y' ^ 2 = -1)
    {x : Quaternion ℚ} (hx : QH x) (n : ℕ) (hn : Quaternion.normSq x = (n : ℚ)) :
    qM p (red_p_sq p x' y' x) =
      (((n : ℚ) / ((p ^ 2 : ℕ) : ℚ) : ℚ) : AddCircle (1 : ℚ)) := by
  unfold qM
  rw [red_p_sq_det p hp2 x' y' hxy hx n hn, qZ_natCast]

/-- the quadratic form `N/p² mod ℤ` is well defined on classes modulo `p²O`:
equal reductions give equal values -/
theorem q_class_invariant (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2)) (hxy : x' ^ 2 + y' ^ 2 = -1)
    {x y : Quaternion ℚ} (hx : QH x) (hy : QH y)
    (h : red_p_sq p x' y' x = red_p_sq p x' y' y) :
    ((Quaternion.normSq x / ((p ^ 2 : ℕ) : ℚ) : ℚ) : AddCircle (1 : ℚ)) =
      ((Quaternion.normSq y / ((p ^ 2 : ℕ) : ℚ) : ℚ) : AddCircle (1 : ℚ)) := by
  obtain ⟨z, hz, hxz⟩ := (red_p_sq_eq_iff p hp2 x' y' hxy hx hy).mp h
  have hx' : x = y + ((p ^ 2 : ℕ) : ℚ) • z := by rw [← hxz]; abel
  obtain ⟨k, hk⟩ := normSq_congr (p ^ 2) hy hz
  refine circ_eq _ _ k ?_
  have hP : ((p ^ 2 : ℕ) : ℚ) ≠ 0 := (P_pos_Q (p ^ 2)).ne'
  rw [hx', hk]
  field_simp

/-- the classical identification `q([x]) = N(x)/p² = det(red x)/p²` as an equality in the circle -/
theorem q_class_eq_qM (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2)) (hxy : x' ^ 2 + y' ^ 2 = -1)
    {x : Quaternion ℚ} (hx : QH x) :
    ((Quaternion.normSq x / ((p ^ 2 : ℕ) : ℚ) : ℚ) : AddCircle (1 : ℚ)) =
      qM p (red_p_sq p x' y' x) := by
  obtain ⟨n, hn⟩ := normSq_nat' hx
  rw [qM_red p hp2 x' y' hxy hx n hn, hn]

end F2

/-! ## F1 : additive quotient equivalence -/

section F1
variable (p : ℕ) [Fact p.Prime]

/-- the additive subgroup `p²·O` of the Hurwitz order -/
def p2Hur : AddSubgroup Hur where
  carrier := {x | ∃ z : Hur, x.1 = ((p ^ 2 : ℕ) : ℚ) • z.1}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨za, ha⟩ ⟨zb, hb⟩
    exact ⟨za + zb, by simp [ha, hb, smul_add]⟩
  neg_mem' := by
    rintro a ⟨za, ha⟩
    exact ⟨-za, by simp [ha]⟩

theorem redHom_ker_eq (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2)) (hxy : x' ^ 2 + y' ^ 2 = -1) :
    (redHom p hp2 x' y' hxy).toAddMonoidHom.ker = p2Hur p := by
  ext x
  rw [AddMonoidHom.mem_ker]
  exact redHom_ker p hp2 x' y' hxy x

/-- F1: the additive equivalence `O/p²O ≃+ M₂(ℤ/p²)` induced by the reduction -/
noncomputable def hurQuotEquiv (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2)) (hxy : x' ^ 2 + y' ^ 2 = -1) :
    (Hur ⧸ p2Hur p) ≃+ Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) :=
  (QuotientAddGroup.quotientAddEquivOfEq (redHom_ker_eq p hp2 x' y' hxy).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (redHom p hp2 x' y' hxy).toAddMonoidHom
      (redHom_surjective p hp2 x' y' hxy))

theorem card_hurQuot (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2)) (hxy : x' ^ 2 + y' ^ 2 = -1) :
    Nat.card (Hur ⧸ p2Hur p) = p ^ 8 := by
  rw [Nat.card_congr (hurQuotEquiv p hp2 x' y' hxy).toEquiv]
  have h1 : Nat.card (Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) =
      Nat.card (Fin 2 → Fin 2 → ZMod (p ^ 2)) := rfl
  rw [h1, Nat.card_fun, Nat.card_fun, Nat.card_zmod]
  simp
  ring

end F1

/-! ## F3 : hyperbolic coordinates -/

section F3
variable {R : Type*} [CommRing R]

/-- `M = (a b; c d) ↦ (u, v)` with `u = (a, c)`, `v = (d, -b)` -/
def hypSplit : Matrix (Fin 2) (Fin 2) R ≃+ (Fin 2 → R) × (Fin 2 → R) where
  toFun M := (![M 0 0, M 1 0], ![M 1 1, - M 0 1])
  invFun uv := !![uv.1 0, -uv.2 1; uv.1 1, uv.2 0]
  left_inv M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  right_inv uv := by
    ext i
    · fin_cases i <;> simp
    · fin_cases i <;> simp
  map_add' M N := by
    ext i
    · fin_cases i <;> simp
    · fin_cases i <;> simp <;> ring

/-- the determinant is the hyperbolic form `u · v` -/
theorem det_eq_dot (M : Matrix (Fin 2) (Fin 2) R) :
    M.det = (hypSplit M).1 ⬝ᵥ (hypSplit M).2 := by
  simp [hypSplit, Matrix.det_fin_two, dotProduct, Fin.sum_univ_two]
  ring

/-- the polar bilinear form of the hyperbolic form `(u, v) ↦ u · v` -/
def hypB (a b : (Fin 2 → R) × (Fin 2 → R)) : R := a.1 ⬝ᵥ b.2 + b.1 ⬝ᵥ a.2

theorem det_add_hyp (M N : Matrix (Fin 2) (Fin 2) R) :
    (M + N).det = M.det + N.det + hypB (hypSplit M) (hypSplit N) := by
  rw [det_eq_dot (M + N), det_eq_dot M, det_eq_dot N]
  simp only [map_add, Prod.fst_add, Prod.snd_add, hypB, add_dotProduct, dotProduct_add]
  ring

end F3

section F3q
variable (p : ℕ) [Fact p.Prime]

/-- the hyperbolic quadratic form on `A ⊕ A^∨`, `A = (ℤ/p²)²` -/
noncomputable def qHyp (a : (Fin 2 → ZMod (p ^ 2)) × (Fin 2 → ZMod (p ^ 2))) : AddCircle (1 : ℚ) :=
  qZ (p ^ 2) (a.1 ⬝ᵥ a.2)

/-- transport: `q(M) = q_hyp(u, v)` -/
theorem qM_eq_qHyp (M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) :
    qM p M = qHyp p (hypSplit M) := by
  unfold qM qHyp
  rw [det_eq_dot]

/-- the pairing `A × A^∨ → ℚ/ℤ`, `(u, v) ↦ u·v/p²`, is nondegenerate in the second variable -/
theorem pairing_nondeg_right (v : Fin 2 → ZMod (p ^ 2))
    (h : ∀ u : Fin 2 → ZMod (p ^ 2), qZ (p ^ 2) (u ⬝ᵥ v) = 0) : v = 0 := by
  ext i
  have := (qZ_eq_zero_iff (p ^ 2) _).mp (h (Pi.single i 1))
  simpa [dotProduct, Pi.single_apply, Fin.sum_univ_two] using this

theorem pairing_nondeg_left (u : Fin 2 → ZMod (p ^ 2))
    (h : ∀ v : Fin 2 → ZMod (p ^ 2), qZ (p ^ 2) (u ⬝ᵥ v) = 0) : u = 0 := by
  ext i
  have := (qZ_eq_zero_iff (p ^ 2) _).mp (h (Pi.single i 1))
  simpa [dotProduct, Pi.single_apply, Fin.sum_univ_two] using this

end F3q

end EulerP2

#print axioms EulerP2.bilin_int
#print axioms EulerP2.normSq_congr
#print axioms EulerP2.qZ_natCast
#print axioms EulerP2.qZ_add
#print axioms EulerP2.qZ_eq_zero_iff
#print axioms EulerP2.qM_red
#print axioms EulerP2.q_class_invariant
#print axioms EulerP2.q_class_eq_qM
#print axioms EulerP2.redHom_ker_eq
#print axioms EulerP2.hurQuotEquiv
#print axioms EulerP2.card_hurQuot
#print axioms EulerP2.hypSplit
#print axioms EulerP2.det_eq_dot
#print axioms EulerP2.det_add_hyp
#print axioms EulerP2.qM_eq_qHyp
#print axioms EulerP2.pairing_nondeg_right
#print axioms EulerP2.pairing_nondeg_left
