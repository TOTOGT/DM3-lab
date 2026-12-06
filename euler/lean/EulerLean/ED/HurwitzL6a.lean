import Mathlib
import HurwitzL5f
import HurwitzHolo
import EulerP2K
open Section71d EulerP2 Complex Real Matrix MatrixGroups UpperHalfPlane

noncomputable section

namespace L6

theorem p_odd' (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2

section a
variable (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (xsp ysp : ZMod p) (hxyp : xsp ^ 2 + ysp ^ 2 = -1)

include hp2 hxyp

/-- existence of the compatible lift (reuse of `EulerP2.splitting_lift_p_sq`) -/
theorem lift_ex :
    ∃ x' y' : ZMod (p ^ 2), x' ^ 2 + y' ^ 2 = -1 ∧
      ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) x' = xsp ∧
      ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) y' = ysp :=
  EulerP2.splitting_lift_p_sq p hp2 xsp ysp hxyp

/-- the chosen lift, first coordinate -/
def xl : ZMod (p ^ 2) := (lift_ex p hp2 xsp ysp hxyp).choose
/-- the chosen lift, second coordinate -/
def yl : ZMod (p ^ 2) := (lift_ex p hp2 xsp ysp hxyp).choose_spec.choose

theorem lift_sq : xl p hp2 xsp ysp hxyp ^ 2 + yl p hp2 xsp ysp hxyp ^ 2 = -1 :=
  (lift_ex p hp2 xsp ysp hxyp).choose_spec.choose_spec.1

theorem lift_x : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (xl p hp2 xsp ysp hxyp) = xsp :=
  (lift_ex p hp2 xsp ysp hxyp).choose_spec.choose_spec.2.1

theorem lift_y : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (yl p hp2 xsp ysp hxyp) = ysp :=
  (lift_ex p hp2 xsp ysp hxyp).choose_spec.choose_spec.2.2


/-- The arithmetic theta vector built from the Hecke splitting `(xsp, ysp)` with no
existential splitting hypothesis remaining. -/
def ThA (τ : ℂ) : EulerP2G.WD (p ^ 2) :=
  ThT p hp2 (xl p hp2 xsp ysp hxyp) (yl p hp2 xsp ysp hxyp) (lift_sq p hp2 xsp ysp hxyp) (p_odd' p hp2) τ

theorem ThA_law (γ : SL(2, ℤ)) (τ : ℍ) :
    ThA p hp2 xsp ysp hxyp ((γ • τ : ℍ) : ℂ) =
      ((((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ 2) •
        EulerP2G.rhoTot (p ^ 2) γ (ThA p hp2 xsp ysp hxyp (τ : ℂ)) :=
  ThT_law p hp2 _ _ _ _ γ τ

end a

section b
variable (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2))
  (hxy : x' ^ 2 + y' ^ 2 = -1) (hodd : Odd p)

theorem Thv_differentiableOn (d : Qd p) :
    DifferentiableOn ℂ (fun τ => Thv p τ d) {τ : ℂ | 0 < τ.im} := by
  have hp : ((p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  unfold Thv thetaR
  exact thetaL_differentiableOn hp _

/-- **L6b**: every component of the transported theta vector is holomorphic on the upper half-plane. -/
theorem ThT_differentiableOn (ε : EulerP2G.D2) (w : EulerP2G.A (p ^ 2) × EulerP2G.A (p ^ 2)) :
    DifferentiableOn ℂ (fun τ => ThT p hp2 x' y' hxy hodd τ ε w) {τ : ℂ | 0 < τ.im} := by
  unfold ThT
  exact Thv_differentiableOn p _

end b
end L6
end
