import EulerP2

/-!
# EulerP2Ext.lean : additive / unit / kernel interface for the reduction modulo p^2
(UNREVIEWED, cloud-compiled only; extension of the audited baseline EulerP2.lean, which is imported unchanged.)

Adds: additivity, zero, one, neg, sub, reverse kernel inclusion, kernel iff, equality-of-reductions iff,
and (optionally) a genuine `RingHom` from the Hurwitz subring to `M₂(ℤ/p²)`.
No Fourier, Poisson, modular-form or geometric content.
-/

namespace EulerP2
open Section71d Section74b

theorem QH_add' {x y : Quaternion ℚ} (hx : QH x) (hy : QH y) : QH (x + y) := by
  have h := Section71c.H_add hx hy
  exact h

theorem QH_neg' {x : Quaternion ℚ} (hx : QH x) : QH (-x) := by
  have h := Section71c.H_neg hx
  exact h

theorem QH_zero' : QH (0 : Quaternion ℚ) := by
  have h := QH_sub Section73b.QH_one Section73b.QH_one
  simpa using h

section general
variable {K : Type*} [CommRing K]

theorem czK_zero (i2 : K) : czK i2 (0 : ℚ) = 0 := by
  have := czK_eq i2 (0 : ℚ) 0 (by norm_num)
  simpa using this

theorem czK_add (i2 : K) {q r : ℚ} {a b : ℤ} (hq : 2 * q = (a : ℚ)) (hr : 2 * r = (b : ℚ)) :
    czK i2 (q + r) = czK i2 q + czK i2 r := by
  rw [czK_eq i2 (q + r) (a + b) (by push_cast; linarith), czK_eq i2 q a hq, czK_eq i2 r b hr]
  push_cast; ring

theorem czK_neg (i2 : K) {q : ℚ} {a : ℤ} (hq : 2 * q = (a : ℚ)) :
    czK i2 (-q) = - czK i2 q := by
  rw [czK_eq i2 (-q) (-a) (by push_cast; linarith), czK_eq i2 q a hq]
  push_cast; ring

theorem psi_add' (x y a b c d a' b' c' d' : K) :
    Section74a.psi x y (a + a') (b + b') (c + c') (d + d') =
      Section74a.psi x y a b c d + Section74a.psi x y a' b' c' d' := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Section74a.psi] <;> ring

theorem psi_neg' (x y a b c d : K) :
    Section74a.psi x y (-a) (-b) (-c) (-d) = - Section74a.psi x y a b c d := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Section74a.psi] <;> ring

theorem psi_zero' (x y : K) : Section74a.psi x y 0 0 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Section74a.psi]

theorem redK_zero (i2 xs ys : K) : redK i2 xs ys 0 = 0 := by
  unfold redK
  have e0 : (0 : Quaternion ℚ).re = 0 := by first | rfl | simp
  have e1 : (0 : Quaternion ℚ).imI = 0 := by first | rfl | simp
  have e2 : (0 : Quaternion ℚ).imJ = 0 := by first | rfl | simp
  have e3 : (0 : Quaternion ℚ).imK = 0 := by first | rfl | simp
  rw [e0, e1, e2, e3, czK_zero]
  exact psi_zero' xs ys

theorem redK_one (i2 : K) (hi : 2 * i2 = 1) (xs ys : K) : redK i2 xs ys 1 = 1 := by
  unfold redK
  have e0 : (1 : Quaternion ℚ).re = 1 := by first | rfl | simp
  have e1 : (1 : Quaternion ℚ).imI = 0 := by first | rfl | simp
  have e2 : (1 : Quaternion ℚ).imJ = 0 := by first | rfl | simp
  have e3 : (1 : Quaternion ℚ).imK = 0 := by first | rfl | simp
  have c1 : czK i2 (1 : ℚ) = 1 := by
    rw [czK_eq i2 (1 : ℚ) 2 (by norm_num)]
    push_cast
    exact hi
  rw [e0, e1, e2, e3, c1, czK_zero]
  exact Section74a.psi_one xs ys

theorem redK_add (i2 : K) (xs ys : K) {x y : Quaternion ℚ} (hx : QH x) (hy : QH y) :
    redK i2 xs ys (x + y) = redK i2 xs ys x + redK i2 xs ys y := by
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3⟩ := coord_int hx
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3⟩ := coord_int hy
  unfold redK
  have s0 : (x + y).re = x.re + y.re := by first | rfl | simp
  have s1 : (x + y).imI = x.imI + y.imI := by first | rfl | simp
  have s2 : (x + y).imJ = x.imJ + y.imJ := by first | rfl | simp
  have s3 : (x + y).imK = x.imK + y.imK := by first | rfl | simp
  rw [s0, s1, s2, s3, czK_add i2 ha0 hb0, czK_add i2 ha1 hb1, czK_add i2 ha2 hb2,
    czK_add i2 ha3 hb3]
  exact psi_add' xs ys _ _ _ _ _ _ _ _

theorem redK_neg (i2 : K) (xs ys : K) {x : Quaternion ℚ} (hx : QH x) :
    redK i2 xs ys (-x) = - redK i2 xs ys x := by
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3⟩ := coord_int hx
  unfold redK
  have s0 : (-x).re = -x.re := by first | rfl | simp
  have s1 : (-x).imI = -x.imI := by first | rfl | simp
  have s2 : (-x).imJ = -x.imJ := by first | rfl | simp
  have s3 : (-x).imK = -x.imK := by first | rfl | simp
  rw [s0, s1, s2, s3, czK_neg i2 ha0, czK_neg i2 ha1, czK_neg i2 ha2, czK_neg i2 ha3]
  exact psi_neg' xs ys _ _ _ _

theorem redK_sub (i2 : K) (xs ys : K) {x y : Quaternion ℚ} (hx : QH x) (hy : QH y) :
    redK i2 xs ys (x - y) = redK i2 xs ys x - redK i2 xs ys y := by
  rw [sub_eq_add_neg, redK_add i2 xs ys hx (QH_neg' hy), redK_neg i2 xs ys hy, ← sub_eq_add_neg]

/-- reverse kernel inclusion: `N • y` reduces to zero as soon as `(N : K) = 0` (only `QH y` is used). -/
theorem redK_smul_eq_zero (i2 : K) (xs ys : K) (N : ℕ) (hN : (N : K) = 0)
    {y : Quaternion ℚ} (hy : QH y) : redK i2 xs ys ((N : ℚ) • y) = 0 := by
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3⟩ := coord_int hy
  have key : ∀ r : ℚ, ∀ b : ℤ, 2 * r = (b : ℚ) → czK i2 ((N : ℚ) * r) = 0 := by
    intro r b hb
    rw [czK_eq i2 ((N : ℚ) * r) ((N : ℤ) * b) (by push_cast; rw [← hb]; ring)]
    push_cast
    rw [hN, zero_mul, zero_mul]
  unfold redK
  have s0 : ((N : ℚ) • y).re = (N : ℚ) * y.re := by first | simp | rfl
  have s1 : ((N : ℚ) • y).imI = (N : ℚ) * y.imI := by first | simp | rfl
  have s2 : ((N : ℚ) • y).imJ = (N : ℚ) * y.imJ := by first | simp | rfl
  have s3 : ((N : ℚ) • y).imK = (N : ℚ) * y.imK := by first | simp | rfl
  rw [s0, s1, s2, s3, key _ _ hb0, key _ _ hb1, key _ _ hb2, key _ _ hb3]
  exact psi_zero' xs ys

theorem redK_ker_iff (N : ℕ) [NeZero N] (i2 : ZMod N) (hi : 2 * i2 = 1)
    (hcop : IsCoprime (N : ℤ) 2) (xs ys : ZMod N) (hxy : xs ^ 2 + ys ^ 2 = -1)
    {x : Quaternion ℚ} (hx : QH x) :
    redK i2 xs ys x = 0 ↔ ∃ y : Quaternion ℚ, QH y ∧ x = (N : ℚ) • y := by
  constructor
  · intro hz
    exact redK_ker_zmod N i2 hi hcop xs ys hxy hx hz
  · rintro ⟨y, hy, rfl⟩
    exact redK_smul_eq_zero i2 xs ys N (by simp) hy

theorem redK_eq_iff (N : ℕ) [NeZero N] (i2 : ZMod N) (hi : 2 * i2 = 1)
    (hcop : IsCoprime (N : ℤ) 2) (xs ys : ZMod N) (hxy : xs ^ 2 + ys ^ 2 = -1)
    {x y : Quaternion ℚ} (hx : QH x) (hy : QH y) :
    redK i2 xs ys x = redK i2 xs ys y ↔ ∃ z : Quaternion ℚ, QH z ∧ x - y = (N : ℚ) • z := by
  rw [← sub_eq_zero, ← redK_sub i2 xs ys hx hy]
  exact redK_ker_iff N i2 hi hcop xs ys hxy (QH_sub hx hy)

end general

section p2
variable (p : ℕ) [Fact p.Prime]

theorem red_p_sq_add (x' y' : ZMod (p ^ 2)) {x y : Quaternion ℚ} (hx : QH x) (hy : QH y) :
    red_p_sq p x' y' (x + y) = red_p_sq p x' y' x + red_p_sq p x' y' y :=
  redK_add _ x' y' hx hy

theorem red_p_sq_zero (x' y' : ZMod (p ^ 2)) : red_p_sq p x' y' 0 = 0 :=
  redK_zero _ x' y'

theorem red_p_sq_one (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2)) : red_p_sq p x' y' 1 = 1 :=
  redK_one _ (inv2_spec p hp2) x' y'

theorem red_p_sq_neg (x' y' : ZMod (p ^ 2)) {x : Quaternion ℚ} (hx : QH x) :
    red_p_sq p x' y' (-x) = - red_p_sq p x' y' x :=
  redK_neg _ x' y' hx

theorem red_p_sq_sub (x' y' : ZMod (p ^ 2)) {x y : Quaternion ℚ} (hx : QH x) (hy : QH y) :
    red_p_sq p x' y' (x - y) = red_p_sq p x' y' x - red_p_sq p x' y' y :=
  redK_sub _ x' y' hx hy

theorem red_p_sq_ker_reverse (x' y' : ZMod (p ^ 2)) {y : Quaternion ℚ} (hy : QH y) :
    red_p_sq p x' y' (((p ^ 2 : ℕ) : ℚ) • y) = 0 :=
  redK_smul_eq_zero _ x' y' (p ^ 2) (by simp) hy

theorem red_p_sq_ker_iff (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2)) (hxy : x' ^ 2 + y' ^ 2 = -1)
    {x : Quaternion ℚ} (hx : QH x) :
    red_p_sq p x' y' x = 0 ↔ ∃ z : Quaternion ℚ, QH z ∧ x = ((p ^ 2 : ℕ) : ℚ) • z :=
  redK_ker_iff (p ^ 2) _ (inv2_spec p hp2) (isCoprime_p_sq p hp2) x' y' hxy hx

theorem red_p_sq_eq_iff (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2)) (hxy : x' ^ 2 + y' ^ 2 = -1)
    {x y : Quaternion ℚ} (hx : QH x) (hy : QH y) :
    red_p_sq p x' y' x = red_p_sq p x' y' y ↔
      ∃ z : Quaternion ℚ, QH z ∧ x - y = ((p ^ 2 : ℕ) : ℚ) • z :=
  redK_eq_iff (p ^ 2) _ (inv2_spec p hp2) (isCoprime_p_sq p hp2) x' y' hxy hx hy

end p2

/-! ## Optional: the Hurwitz order as a `Subring` and the reduction as a genuine `RingHom`. -/

/-- The Hurwitz order as a subring of the rational quaternions. -/
def Hur : Subring (Quaternion ℚ) where
  carrier := {x | QH x}
  mul_mem' := fun {_ _} hx hy => QH_mul hx hy
  one_mem' := Section73b.QH_one
  add_mem' := fun {_ _} hx hy => QH_add' hx hy
  zero_mem' := QH_zero'
  neg_mem' := fun {_} hx => QH_neg' hx

theorem mem_Hur {x : Quaternion ℚ} : x ∈ Hur ↔ QH x := Iff.rfl

section ringhom
variable (p : ℕ) [Fact p.Prime]

/-- The reduction `Hur →+* M₂(ℤ/p²)` attached to a splitting `(x', y')` with `x'² + y'² = -1`. -/
noncomputable def redHom (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2)) (hxy : x' ^ 2 + y' ^ 2 = -1) :
    Hur →+* Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) where
  toFun x := red_p_sq p x' y' x.1
  map_one' := red_p_sq_one p hp2 x' y'
  map_mul' x y := red_p_sq_mul p hp2 x' y' hxy x.2 y.2
  map_zero' := red_p_sq_zero p x' y'
  map_add' x y := red_p_sq_add p x' y' x.2 y.2

theorem redHom_surjective (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2)) (hxy : x' ^ 2 + y' ^ 2 = -1) :
    Function.Surjective (redHom p hp2 x' y' hxy) := by
  intro M
  obtain ⟨x, hx, hM⟩ := red_p_sq_surj p hp2 x' y' hxy M
  exact ⟨⟨x, hx⟩, hM⟩

theorem redHom_ker (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2)) (hxy : x' ^ 2 + y' ^ 2 = -1) (x : Hur) :
    redHom p hp2 x' y' hxy x = 0 ↔ ∃ z : Hur, x.1 = ((p ^ 2 : ℕ) : ℚ) • z.1 := by
  change red_p_sq p x' y' x.1 = 0 ↔ _
  rw [red_p_sq_ker_iff p hp2 x' y' hxy x.2]
  constructor
  · rintro ⟨z, hz, h⟩
    exact ⟨⟨z, hz⟩, h⟩
  · rintro ⟨z, h⟩
    exact ⟨z.1, z.2, h⟩

end ringhom

end EulerP2

#print axioms EulerP2.red_p_sq_add
#print axioms EulerP2.red_p_sq_zero
#print axioms EulerP2.red_p_sq_one
#print axioms EulerP2.red_p_sq_neg
#print axioms EulerP2.red_p_sq_sub
#print axioms EulerP2.red_p_sq_ker_reverse
#print axioms EulerP2.red_p_sq_ker_iff
#print axioms EulerP2.red_p_sq_eq_iff
#print axioms EulerP2.redHom
#print axioms EulerP2.redHom_surjective
#print axioms EulerP2.redHom_ker
