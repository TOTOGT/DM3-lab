import Mathlib
import DeuringVertexBridge7

/-!
# DeuringCardinality.lean   (UNTESTED when written: CI is the only compiler)

Worker A.  Cardinalities for the repository's own quotient types, for every prime p.

* `card_GL2 p`    : `Nat.card (2x2 units over ZMod p) = (p^2 - 1) * (p^2 - p)`     (Mathlib `Matrix.card_GL_field`).
* `card_center p` : `Nat.card (center of those units) = p - 1`                      (Mathlib `GeneralLinearGroup.center_eq_range_scalar`,
                                                                                    injectivity of the scalar embedding, `ZMod.card_units`).
* `card_PGL2 p`   : `Nat.card (SectionA2.PGL2 p) = p * (p^2 - 1)`  for the repository's `units ⧸ center`.
* `card_Yp`       : `12 * Nat.card (SectionA3b.Yp p ..) = p * (p^2 - 1)` (with the repository's `card_PGL_eq_card_Yp_mul`, `card_Gam = 12`),
                    and `Nat.card Yp = p * (p^2 - 1) / 12`.
* `card_YH7`, `card_YE7` : `Nat.card (Yp 7 ..) = 28` and `Nat.card YE = 28`.

All Mathlib names were grepped in Mathlib at tag v4.32.0 (the repository's pin): `Matrix.card_GL_field`,
`Matrix.GeneralLinearGroup.{scalar,coe_scalar,center_eq_range_scalar}`, `Subgroup.card_eq_card_quotient_mul_card_subgroup`,
`ZMod.card_units`, `MonoidHom.ofInjective`.

NOT PROVED: any statement about eigenvalues, RPEigen (OPEN), or geometric identification of Y_p with an isogeny graph.
-/

namespace DeuringCardinality

variable (p : ℕ) [Fact p.Prime]

/-- the group of invertible 2x2 matrices over `ZMod p` (the repository's `PGL2` is this modulo the center) -/
abbrev GL2 : Type := (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ

theorem card_GL2 : Nat.card (GL2 p) = (p ^ 2 - 1) * (p ^ 2 - p) := by
  have h := Matrix.card_GL_field (𝔽 := ZMod p) 2
  rw [Fin.prod_univ_two] at h
  simpa [ZMod.card] using h

theorem scalar_injective :
    Function.Injective
      (Matrix.GeneralLinearGroup.scalar (Fin 2) :
        (ZMod p)ˣ →* Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) := by
  intro u v h
  have h00 := congrArg
    (fun g : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) =>
      (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0) h
  simp [Matrix.GeneralLinearGroup.coe_scalar] at h00
  exact Units.ext h00

theorem card_center : Nat.card (Subgroup.center (GL2 p)) = p - 1 := by
  have hc : Subgroup.center (GL2 p) =
      (Matrix.GeneralLinearGroup.scalar (Fin 2) :
        (ZMod p)ˣ →* Matrix.GeneralLinearGroup (Fin 2) (ZMod p)).range :=
    Matrix.GeneralLinearGroup.center_eq_range_scalar
  rw [hc, ← Nat.card_congr (MonoidHom.ofInjective (scalar_injective p)).toEquiv,
    Nat.card_eq_fintype_card, ZMod.card_units]

theorem card_PGL2 : Nat.card (SectionA2.PGL2 p) = p * (p ^ 2 - 1) := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (GL2 p))
  rw [card_GL2, card_center] at h
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h3 : 1 ≤ p := by omega
  have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : p ≤ p ^ 2 := by nlinarith
  have key : (p ^ 2 - 1) * (p ^ 2 - p) = (p * (p ^ 2 - 1)) * (p - 1) := by
    zify [h1, h2, h3]; ring
  have hpos : 0 < p - 1 := by omega
  have e : Nat.card (GL2 p ⧸ Subgroup.center (GL2 p)) * (p - 1) = (p * (p ^ 2 - 1)) * (p - 1) :=
    h.symm.trans key
  exact Nat.eq_of_mul_eq_mul_right hpos e

variable (h2 : (2 : ZMod p) ≠ 0) (xs ys : ZMod p) (hxy : xs ^ 2 + ys ^ 2 = -1)

theorem card_Yp : 12 * Nat.card (SectionA3b.Yp p h2 xs ys hxy) = p * (p ^ 2 - 1) := by
  have h := SectionA3b.card_PGL_eq_card_Yp_mul p h2 xs ys hxy
  rw [card_PGL2] at h
  rw [Nat.mul_comm]
  exact h.symm

theorem card_Yp_div : Nat.card (SectionA3b.Yp p h2 xs ys hxy) = p * (p ^ 2 - 1) / 12 := by
  rw [← card_Yp p h2 xs ys hxy]
  exact (Nat.mul_div_cancel_left _ (by norm_num)).symm

end DeuringCardinality

namespace DeuringCardinality

theorem card_YH7 : Nat.card DeuringVertexBridge7.YH = 28 := by
  have h : 12 * Nat.card DeuringVertexBridge7.YH = 7 * (7 ^ 2 - 1) :=
    card_Yp 7 DeuringVertexBridge7.h2_7 2 3 DeuringVertexBridge7.hxy_7
  norm_num at h
  omega

theorem card_YE7 : Nat.card DeuringVertexBridge7.YE = 28 := by
  rw [← DeuringVertexBridge7.card_Y_eq]
  exact card_YH7

end DeuringCardinality

#print axioms DeuringCardinality.card_GL2
#print axioms DeuringCardinality.scalar_injective
#print axioms DeuringCardinality.card_center
#print axioms DeuringCardinality.card_PGL2
#print axioms DeuringCardinality.card_Yp
#print axioms DeuringCardinality.card_Yp_div
#print axioms DeuringCardinality.card_YH7
#print axioms DeuringCardinality.card_YE7
