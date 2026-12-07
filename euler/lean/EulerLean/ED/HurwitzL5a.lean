import Mathlib
import EulerP2H
import HurwitzIso3
open Section71d

noncomputable section

/-! ## L5a — the D₂ adapter `ZMod 2 × ZMod 2 ≃+ Fin 2 × Fin 2` and compatibility of the two `q2`'s.
Notation: `_root_.q2` is the 2-primary form of `HurwitzIso3` (values in `AddCircle (1:ℚ)`);
`EulerP2G.q2` is the numerator-over-2 form (values in `Fin 2`) used by `S2`, `T2`. -/

/-- explicit additive equivalence `ZMod 2 ≃+ Fin 2` -/
def zmod2fin : ZMod 2 ≃+ Fin 2 := (ZMod.finEquiv 2).symm.toAddEquiv

/-- the D₂ adapter -/
def d2adapt : ZMod 2 × ZMod 2 ≃+ EulerP2G.D2 := AddEquiv.prodCongr zmod2fin zmod2fin

lemma d2adapt_eq_zero {a : ZMod 2 × ZMod 2} : d2adapt a = 0 ↔ a = 0 :=
  map_eq_zero_iff _ d2adapt.injective

/-- **quadratic compatibility**: `_root_.q2 a = (EulerP2G.q2 (adapt a)).val / 2` in `ℚ/ℤ` -/
theorem q2_compat (a : ZMod 2 × ZMod 2) :
    _root_.q2 a = ((((EulerP2G.q2 (d2adapt a)).val : ℚ) / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  unfold _root_.q2 EulerP2G.q2
  by_cases ha : a = 0
  · subst ha
    simp
  · have : ¬ d2adapt a = 0 := fun h => ha (d2adapt_eq_zero.mp h)
    simp [ha, this]

theorem b2_int : ∀ u v : EulerP2G.D2,
    ((EulerP2G.q2 (u + v)).val : ℤ) - (EulerP2G.q2 u).val - (EulerP2G.q2 v).val =
      (EulerP2G.b2 u v).val + 2 * (if u ≠ 0 ∧ v ≠ 0 then -1 else 0) := by
  decide

/-- **bilinear (polarization) compatibility on D₂**:
`q₂(x+y) − q₂(x) − q₂(y) = (b2(adapt x, adapt y)).val / 2` in `ℚ/ℤ`. -/
theorem b2_compat (x y : ZMod 2 × ZMod 2) :
    _root_.q2 (x + y) - _root_.q2 x - _root_.q2 y =
      ((((EulerP2G.b2 (d2adapt x) (d2adapt y)).val : ℚ) / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  rw [q2_compat, q2_compat, q2_compat, map_add, ← AddCircle.coe_sub, ← AddCircle.coe_sub]
  have h := b2_int (d2adapt x) (d2adapt y)
  have hq : ((((EulerP2G.q2 (d2adapt x + d2adapt y)).val : ℚ) / 2 -
      ((EulerP2G.q2 (d2adapt x)).val : ℚ) / 2 - ((EulerP2G.q2 (d2adapt y)).val : ℚ) / 2 : ℚ)) =
      ((EulerP2G.b2 (d2adapt x) (d2adapt y)).val : ℚ) / 2 +
        ((if d2adapt x ≠ 0 ∧ d2adapt y ≠ 0 then -1 else 0 : ℤ) : ℚ) := by
    have h' : ((((EulerP2G.q2 (d2adapt x + d2adapt y)).val : ℤ) - (EulerP2G.q2 (d2adapt x)).val -
        (EulerP2G.q2 (d2adapt y)).val : ℤ) : ℚ) = (((EulerP2G.b2 (d2adapt x) (d2adapt y)).val : ℤ) +
        2 * (if d2adapt x ≠ 0 ∧ d2adapt y ≠ 0 then (-1 : ℤ) else 0) : ℤ) := by
      exact_mod_cast h
    push_cast at h' ⊢
    linarith
  exact EulerP2.circ_eq _ _ _ hq

#print axioms q2_compat
#print axioms b2_int
#print axioms b2_compat
