import Mathlib

/-!
# WeilPairingAlg.lean   (UNTESTED until CI: no Lean toolchain was available when this was written)

Pure algebra: the rank-2 alternating-form identities that sit underneath the "Weil label" statement
`w(phi_g) = chi(g)`.  Nothing here is the geometric theorem.

## NOT established (explicit outstanding dependencies)
* the actual Weil pairing e_p on supersingular curves over F_2-bar, and level-p structures phi_g;
* the geometric vertex equivalence `Yp ≃ V` (Deuring / Hurwitz order identification);
* any spectral input (`RPEigen`, `HPrime`, `HPrime204Restricted`, `HWeak` remain open).
This file only supplies: if a pairing is alternating and bilinear on a rank-2 module over `ZMod p`,
then `E(Ax, Ay) = E(x, y)^(det A)`, and changing the chosen root of unity multiplies the quadratic
label by the single global factor `chi(u)`.

## Hand derivation
(1) x = x0 e1 + x1 e2, y = y0 e1 + y1 e2.  Alternating gives B e1 e1 = B e2 e2 = 0 and, from
    B (e1+e2) (e1+e2) = 0, B e2 e1 = - B e1 e2.  Expanding, B x y = B e1 e2 (x0 y1 - x1 y0).
(2) Apply (1) to A x and A y: (Ax)0 (Ay)1 - (Ax)1 (Ay)0 = det A (x0 y1 - x1 y0) by direct expansion.
(3) Multiplicative: values in a commutative group G of exponent p, scalars act by `z ^ r.val`
    (`pw`).  `pw` is additive/multiplicative in the exponent because z^p = 1.  Same expansion.
(4) If zeta' = zeta^u and pw zeta k = pw zeta' k', injectivity of k ↦ zeta^k gives k = u k',
    so chi k = chi u * chi k'.  The factor chi u does not depend on the pairing value.

## Mathlib names NOT checked (no toolchain), expect to repair against the compiler
ZMod.val_add, ZMod.val_mul (need NeZero p), Matrix.det_fin_two, `dotProduct` (versus Matrix.dotProduct),
Matrix.mulVec unfolding, LinearMap.add_apply, LinearMap.smul_apply, eq_inv_of_mul_eq_one_right,
MulChar.map_mul, `fin_cases i <;> simp` on Fin 2 with `![_, _]`.
-/

namespace WeilPairingAlg

/-- standard basis vectors of `R²` -/
def e1 (R : Type*) [Semiring R] : Fin 2 → R := ![1, 0]
def e2 (R : Type*) [Semiring R] : Fin 2 → R := ![0, 1]

theorem decomp {R : Type*} [CommRing R] (x : Fin 2 → R) :
    x = x 0 • e1 R + x 1 • e2 R := by
  ext i
  fin_cases i <;> simp [e1, e2]

/-! ### (1), (2): additive version over a commutative ring -/

theorem alt_comb {R : Type*} [CommRing R] (B : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] R)
    (halt : ∀ x, B x x = 0) (a b c d : R) :
    B (a • e1 R + b • e2 R) (c • e1 R + d • e2 R) = B (e1 R) (e2 R) * (a * d - b * c) := by
  have h11 : B (e1 R) (e1 R) = 0 := halt _
  have h22 : B (e2 R) (e2 R) = 0 := halt _
  have h21 : B (e2 R) (e1 R) = - B (e1 R) (e2 R) := by
    have h := halt (e1 R + e2 R)
    simp only [map_add, LinearMap.add_apply, h11, h22] at h
    linear_combination h
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    h11, h22, h21]
  ring

/-- (1) `B x y = B e1 e2 * (x0 y1 - x1 y0)` for an alternating bilinear form on `R²`. -/
theorem alt_formula {R : Type*} [CommRing R] (B : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] R)
    (halt : ∀ x, B x x = 0) (x y : Fin 2 → R) :
    B x y = B (e1 R) (e2 R) * (x 0 * y 1 - x 1 * y 0) := by
  have h := alt_comb B halt (x 0) (x 1) (y 0) (y 1)
  rwa [← decomp x, ← decomp y] at h

theorem det_expand {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (x y : Fin 2 → R) :
    (A.mulVec x) 0 * (A.mulVec y) 1 - (A.mulVec x) 1 * (A.mulVec y) 0
      = (x 0 * y 1 - x 1 * y 0) * A.det := by
  rw [Matrix.det_fin_two]
  first
    | (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)
    | (simp only [Matrix.mulVec, Matrix.dotProduct, Fin.sum_univ_two]; ring)
    | (simp [Matrix.mulVec, Fin.sum_univ_two]; ring)

/-- (2) `B (A x) (A y) = det A * B x y`. -/
theorem alt_det {R : Type*} [CommRing R] (B : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] R)
    (halt : ∀ x, B x x = 0) (A : Matrix (Fin 2) (Fin 2) R) (x y : Fin 2 → R) :
    B (A.mulVec x) (A.mulVec y) = A.det * B x y := by
  rw [alt_formula B halt (A.mulVec x) (A.mulVec y), alt_formula B halt x y, det_expand]
  ring

/-! ### (3): multiplicative version over `ZMod p` -/

section Mult

variable {p : ℕ} {G : Type*} [CommGroup G]

/-- scalar action of `ZMod p` on a group of exponent `p`: `z ^ r.val`. -/
def pw (z : G) (r : ZMod p) : G := z ^ r.val

theorem pow_val_mod (hexp : ∀ z : G, z ^ p = 1) (z : G) (n : ℕ) : z ^ (n % p) = z ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n p, pow_add, pow_mul, hexp z, one_pow, mul_one]

theorem pw_add [NeZero p] (hexp : ∀ z : G, z ^ p = 1) (z : G) (r s : ZMod p) :
    pw z (r + s) = pw z r * pw z s := by
  unfold pw
  rw [ZMod.val_add, pow_val_mod hexp, pow_add]

theorem pw_mul [NeZero p] (hexp : ∀ z : G, z ^ p = 1) (z : G) (r s : ZMod p) :
    pw z (r * s) = pw (pw z r) s := by
  unfold pw
  rw [ZMod.val_mul, pow_val_mod hexp, pow_mul]

theorem pw_inv (z : G) (r : ZMod p) : pw z⁻¹ r = (pw z r)⁻¹ := by
  unfold pw
  exact inv_pow z r.val

@[simp] theorem pw_one_base (r : ZMod p) : pw (1 : G) r = 1 := by
  simp [pw]

theorem pw_sub [NeZero p] (hexp : ∀ z : G, z ^ p = 1) (z : G) (r s : ZMod p) :
    pw z (r - s) = pw z r * (pw z s)⁻¹ := by
  have h := pw_add hexp z (r - s) s
  rw [sub_add_cancel] at h
  rw [h]
  simp

/-- `E` is an alternating pairing on `(ZMod p)²` with values in a group of exponent `p`,
bilinear in the multiplicative sense (scalars act by `pw`). -/
structure MulAltPairing (E : (Fin 2 → ZMod p) → (Fin 2 → ZMod p) → G) : Prop where
  exp : ∀ z : G, z ^ p = 1
  add_left : ∀ x x' y, E (x + x') y = E x y * E x' y
  add_right : ∀ x y y', E x (y + y') = E x y * E x y'
  smul_left : ∀ (a : ZMod p) x y, E (a • x) y = pw (E x y) a
  smul_right : ∀ (a : ZMod p) x y, E x (a • y) = pw (E x y) a
  alt : ∀ x, E x x = 1

variable [NeZero p] {E : (Fin 2 → ZMod p) → (Fin 2 → ZMod p) → G}

theorem MulAltPairing.smul_smul (h : MulAltPairing E) (a c : ZMod p) (u v : Fin 2 → ZMod p) :
    E (a • u) (c • v) = pw (E u v) (a * c) := by
  rw [h.smul_left, h.smul_right, ← pw_mul h.exp, mul_comm]

theorem MulAltPairing.swap (h : MulAltPairing E) :
    E (e2 (ZMod p)) (e1 (ZMod p)) = (E (e1 (ZMod p)) (e2 (ZMod p)))⁻¹ := by
  have h1 := h.alt (e1 (ZMod p) + e2 (ZMod p))
  rw [h.add_left, h.add_right, h.add_right, h.alt (e1 (ZMod p)), h.alt (e2 (ZMod p))] at h1
  have h2 : E (e1 (ZMod p)) (e2 (ZMod p)) * E (e2 (ZMod p)) (e1 (ZMod p)) = 1 := by
    simpa using h1
  exact eq_inv_of_mul_eq_one_right h2

theorem MulAltPairing.comb (h : MulAltPairing E) (a b c d : ZMod p) :
    E (a • e1 (ZMod p) + b • e2 (ZMod p)) (c • e1 (ZMod p) + d • e2 (ZMod p))
      = pw (E (e1 (ZMod p)) (e2 (ZMod p))) (a * d - b * c) := by
  rw [h.add_left, h.add_right, h.add_right, h.smul_smul, h.smul_smul, h.smul_smul, h.smul_smul,
    h.alt (e1 (ZMod p)), h.alt (e2 (ZMod p)), h.swap, pw_sub h.exp]
  simp [pw_inv]

/-- `E x y = zeta ^ (x0 y1 - x1 y0)` with `zeta = E e1 e2`. -/
theorem E_formula (h : MulAltPairing E) (x y : Fin 2 → ZMod p) :
    E x y = pw (E (e1 (ZMod p)) (e2 (ZMod p))) (x 0 * y 1 - x 1 * y 0) := by
  have h' := h.comb (x 0) (x 1) (y 0) (y 1)
  rwa [← decomp x, ← decomp y] at h'

/-- (3) `E (A x) (A y) = E x y ^ (det A).val`. -/
theorem E_det (h : MulAltPairing E) (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (x y : Fin 2 → ZMod p) :
    E (A.mulVec x) (A.mulVec y) = E x y ^ (A.det).val := by
  have key : E (A.mulVec x) (A.mulVec y) = pw (E x y) A.det := by
    rw [E_formula h (A.mulVec x) (A.mulVec y), E_formula h x y, ← pw_mul h.exp, det_expand]
  exact key

end Mult

/-! ### (4): change of the chosen root of unity -/

section Label

variable {p : ℕ} [Fact p.Prime] {G : Type*} [CommGroup G]

/-- Replacing `zeta` by `zeta ^ u` multiplies the quadratic label of every pairing value by the
single factor `chi u`, independent of the value: if `zeta ^ k = (zeta ^ u) ^ k'` then
`chi k = chi u * chi k'`. Needs `zeta` of exact order `p` (injectivity of `k ↦ zeta ^ k`). -/
theorem label_change (hexp : ∀ z : G, z ^ p = 1) (zeta : G)
    (hinj : Function.Injective (fun k : ZMod p => pw zeta k))
    (u : (ZMod p)ˣ) (k k' : ZMod p)
    (h : pw zeta k = pw (pw zeta (u : ZMod p)) k') :
    quadraticChar (ZMod p) k = quadraticChar (ZMod p) (u : ZMod p) * quadraticChar (ZMod p) k' := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h' : pw zeta k = pw zeta ((u : ZMod p) * k') :=
    h.trans (pw_mul hexp zeta (u : ZMod p) k').symm
  have hk : k = (u : ZMod p) * k' := hinj h'
  subst hk
  first
    | exact MulChar.map_mul _ _ _
    | exact map_mul _ _ _

end Label

end WeilPairingAlg

#print axioms WeilPairingAlg.alt_formula
#print axioms WeilPairingAlg.alt_det
#print axioms WeilPairingAlg.E_formula
#print axioms WeilPairingAlg.E_det
#print axioms WeilPairingAlg.label_change
