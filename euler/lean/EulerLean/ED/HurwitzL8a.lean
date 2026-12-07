import Mathlib
import HurwitzL7f
open Section71d EulerP2 Complex Real

noncomputable section

namespace L8

section a
variable (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (xsp ysp : ZMod p) (hxyp : xsp ^ 2 + ysp ^ 2 = -1)

/-- `p · r = jp (r mod p)` in `ℤ/p²` -/
theorem p_mul_eq_jp (r : ZMod (p ^ 2)) :
    (p : ZMod (p ^ 2)) * r = EulerP2K.jp (p ^ 2) p
      (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) r) := by
  have h := EulerP2K.jp_cast (p ^ 2) p rfl ((r.val : ℕ) : ℤ)
  push_cast at h
  have hc : ((r.val : ℕ) : ZMod p) = ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) r := by
    conv_rhs => rw [← ZMod.natCast_zmod_val r]
    rw [map_natCast]
  rw [← hc, h, ZMod.natCast_zmod_val]

def shOf (p : ℕ) (z : Lam 1) : Sh := ⟨(p : ℤ) • z.1, Sh.zsmul_mem (Lam_le_Sh 1 z.2) _⟩

include hp2 hxyp

/-- `Edisc (class of p·z) = (0, ι M)` where `M = red z` (mod-p reduction for the Hecke splitting). -/
theorem Edisc_pz (z : Lam 1) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : Section74b.red p xsp ysp (toQ z.1) = M) :
    Edisc p hp2 (L6.xl p hp2 xsp ysp hxyp) (L6.yl p hp2 xsp ysp hxyp) (L6.lift_sq p hp2 xsp ysp hxyp)
        (L6.p_odd' p hp2) (QuotientAddGroup.mk (shOf p z)) =
      (0, EulerP2K.iota (p ^ 2) p M) := by
  set xl := L6.xl p hp2 xsp ysp hxyp
  set yl := L6.yl p hp2 xsp ysp hxyp
  have hd : Edisc p hp2 xl yl (L6.lift_sq p hp2 xsp ysp hxyp) (L6.p_odd' p hp2) (QuotientAddGroup.mk (shOf p z)) =
      (d2adapt (EulerLean.Hurwitz.phiSh (shOf p z)),
        hypSplit (Rhom p xl yl (pHom p (L6.p_odd' p hp2) (shOf p z)))) := rfl
  rw [hd]
  have h1 : EulerLean.Hurwitz.phiSh (shOf p z) = 0 := by
    have h0 : phi2 z.1 = 0 := (phi2_ker (Lam_le_Sh 1 z.2)).2 z.2
    show phi2 ((p : ℤ) • z.1) = 0
    rw [map_zsmul, h0, smul_zero]
  have h2 : pHom p (L6.p_odd' p hp2) (shOf p z) = (((1 - (p : ℤ) ^ 2) * p : ℤ)) • z := by
    ext i
    simp [pHom, shOf, mul_assoc]
  have hcomp := EulerP2.red_p_sq_compat p hp2 xl yl xsp ysp (L6.lift_x p hp2 xsp ysp hxyp)
    (L6.lift_y p hp2 xsp ysp hxyp) (toQ z.1)
  rw [hM] at hcomp
  have h3 : Rhom p xl yl (pHom p (L6.p_odd' p hp2) (shOf p z)) =
      (p : ZMod (p ^ 2)) • red_p_sq p xl yl (toQ z.1) := by
    rw [h2, map_zsmul]
    show _ • red_p_sq p xl yl (toQ z.1) = _
    have : ((((1 - (p : ℤ) ^ 2) * p : ℤ)) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) := by
      have hpp : ((p : ZMod (p ^ 2))) ^ 2 = 0 := by
        have := ZMod.natCast_self (p ^ 2)
        push_cast at this; exact this
      push_cast
      linear_combination (-(p : ZMod (p ^ 2))) * hpp
    rw [← Int.cast_smul_eq_zsmul (ZMod (p ^ 2)), this]
  rw [h3, h1]
  refine Prod.ext (by simp) ?_
  simp only [EulerP2K.iota, hypSplit, AddEquiv.coe_mk, Equiv.coe_fn_mk, Prod.mk.injEq]
  have hij : ∀ i j, ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
      (red_p_sq p xl yl (toQ z.1) i j) = M i j := fun i j => by
    have := congrFun (congrFun hcomp i) j
    simpa using this
  constructor <;> ext i <;> fin_cases i <;>
    simp [Matrix.smul_apply, p_mul_eq_jp, hij]

end a
#print axioms L8.Edisc_pz
#print axioms L8.p_mul_eq_jp
end L8
end
