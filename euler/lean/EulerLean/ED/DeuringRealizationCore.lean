import Mathlib
import DeuringAut
import DeuringTorsion3
import DeuringHurwitz
import DeuringDegreeBridge
import DeuringGeomEnd
import DeuringGeomEnd2
import DeuringGeomEnd3
import DeuringHurwitzAction
import DeuringE4Link

/-!
# DeuringRealizationCore.lean   (UNTESTED when written: CI is the only compiler)

Audit of `DeuringDegreeBridge.Realization` against the geometric Hurwitz ring action of `DeuringHurwitzAction`.

* `QH_iff_Hur`: the predicate `QH` of the degree bridge (all four coordinates integers, or all four in `Z + 1/2`)
  is membership in `Hur` (the integral Hurwitz order with basis `{1, i, j, c}`).
* `phi0_add`, `phi0_mul`, `phi0_one`: for ANY ring `R` with `HRel I J C K`, the function `ι = phi0 I J C : ℍ[ℚ] → R`
  satisfies the three fields `add`, `mul`, `one` of `Realization` on `QH`.  So three of the four realization
  hypotheses of `DeuringDegreeBridge` are DISCHARGED, in particular for `R = AddMonoid.End (E K).Point`.
* `realization_of_dual`: `Realization (phi0 I J C) dual` follows from `deg_one` alone.
* `natCast_not_injective_F4`: over `F4` the map `ℕ → AddMonoid.End (E F4).Point` is NOT injective (`3 = 0`, since
  `E(F4) = E[3]`), so `degree_eq_norm`'s hypothesis `hinj` cannot hold for `K = F4`.

## NOT proved here
`deg_one` (needs a dual isogeny / degree, absent from Mathlib); additivity of a dual; injectivity of `ℕ → End` over
an algebraically closed field.
-/

open WeierstrassCurve WeierstrassCurve.Affine DeuringAut DeuringTorsion3 DeuringGeomEnd DeuringGeomEnd2
  DeuringGeomEnd3 DeuringHurwitzAction DeuringE4Link

namespace DeuringRealizationCore

open DeuringDegreeBridge

theorem QH_iff_Hur (x : Quaternion ℚ) : QH x ↔ x ∈ Hur := by
  constructor
  · intro hx
    change Section71c.H x.re x.imI x.imJ x.imK at hx
    rcases hx with ⟨p, q, r, s, h0, h1, h2, h3⟩ | ⟨p, q, r, s, h0, h1, h2, h3⟩
    · refine ⟨p - s, q - s, r - s, -2 * s, ?_⟩
      ext <;> simp [comb, h0, h1, h2, h3] <;> push_cast <;> ring
    · refine ⟨p - s, q - s, r - s, -2 * s - 1, ?_⟩
      ext <;> simp [comb, h0, h1, h2, h3] <;> push_cast <;> ring
  · rintro ⟨a, b, d, e, rfl⟩
    change Section71c.H (comb a b d e).re (comb a b d e).imI (comb a b d e).imJ (comb a b d e).imK
    rcases Int.even_or_odd' e with ⟨k, rfl | rfl⟩
    · left
      refine ⟨a - k, b - k, d - k, -k, ?_, ?_, ?_, ?_⟩
      · show (a : ℚ) - ((2 * k : ℤ) : ℚ) / 2 = ((a - k : ℤ) : ℚ)
        push_cast; ring
      · show (b : ℚ) - ((2 * k : ℤ) : ℚ) / 2 = ((b - k : ℤ) : ℚ)
        push_cast; ring
      · show (d : ℚ) - ((2 * k : ℤ) : ℚ) / 2 = ((d - k : ℤ) : ℚ)
        push_cast; ring
      · show -(((2 * k : ℤ) : ℚ) / 2) = ((-k : ℤ) : ℚ)
        push_cast; ring
    · right
      refine ⟨a - k - 1, b - k - 1, d - k - 1, -k - 1, ?_, ?_, ?_, ?_⟩
      · show (a : ℚ) - ((2 * k + 1 : ℤ) : ℚ) / 2 = ((a - k - 1 : ℤ) : ℚ) + 1 / 2
        push_cast; ring
      · show (b : ℚ) - ((2 * k + 1 : ℤ) : ℚ) / 2 = ((b - k - 1 : ℤ) : ℚ) + 1 / 2
        push_cast; ring
      · show (d : ℚ) - ((2 * k + 1 : ℤ) : ℚ) / 2 = ((d - k - 1 : ℤ) : ℚ) + 1 / 2
        push_cast; ring
      · show -(((2 * k + 1 : ℤ) : ℚ) / 2) = ((-k - 1 : ℤ) : ℚ) + 1 / 2
        push_cast; ring

section
variable {R : Type*} [Ring R] {I J C K : R}

theorem phi0_add (h : HRel I J C K) {x y : Quaternion ℚ} (hx : x ∈ Hur) (hy : y ∈ Hur) :
    phi0 I J C (x + y) = phi0 I J C x + phi0 I J C y :=
  (hurHom I J C h).map_add ⟨x, hx⟩ ⟨y, hy⟩

theorem phi0_mul (h : HRel I J C K) {x y : Quaternion ℚ} (hx : x ∈ Hur) (hy : y ∈ Hur) :
    phi0 I J C (x * y) = phi0 I J C x * phi0 I J C y :=
  (hurHom I J C h).map_mul ⟨x, hx⟩ ⟨y, hy⟩

theorem phi0_one (h : HRel I J C K) : phi0 I J C (1 : Quaternion ℚ) = 1 :=
  (hurHom I J C h).map_one

/-- three of the four realization hypotheses are discharged; `deg_one` is the only one left -/
theorem realization_of_dual (h : HRel I J C K) (dual : R →+ R)
    (hdeg : ∀ g : AutE, dual (phi0 I J C (DeuringHurwitz.toHur g)) * phi0 I J C (DeuringHurwitz.toHur g) = 1) :
    Realization (phi0 I J C) dual where
  add := fun x y hx hy => phi0_add h ((QH_iff_Hur x).1 hx) ((QH_iff_Hur y).1 hy)
  mul := fun x y hx hy => phi0_mul h ((QH_iff_Hur x).1 hx) ((QH_iff_Hur y).1 hy)
  one := phi0_one h
  deg_one := hdeg

end

/-! ## Over `F4`, `ℕ → End` is not injective -/

theorem three_nsmul_E4 (Q : E4) : 3 • Q = 0 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul]
  exact three_P Q

theorem three_nsmul_pt (P : (E F4).Point) : 3 • P = 0 := by
  apply ptEquiv.injective
  rw [map_nsmul, three_nsmul_E4, map_zero]

theorem natCast_not_injective_F4 :
    ¬ Function.Injective (Nat.cast : ℕ → AddMonoid.End (E F4).Point) := by
  intro hinj
  have h : ((3 : ℕ) : AddMonoid.End (E F4).Point) = ((0 : ℕ) : AddMonoid.End (E F4).Point) := by
    refine AddMonoidHom.ext fun P => ?_
    have h1 : ((3 : ℕ) : AddMonoid.End (E F4).Point) P = 3 • P := by
      first | exact AddMonoid.End.natCast_apply 3 P | simp
    have h0 : ((0 : ℕ) : AddMonoid.End (E F4).Point) P = 0 := by
      first | exact (AddMonoid.End.natCast_apply 0 P).trans (zero_nsmul P) | simp
    exact h1.trans ((three_nsmul_pt P).trans h0.symm)
  exact absurd (hinj h) (by norm_num)

end DeuringRealizationCore

#print axioms DeuringRealizationCore.QH_iff_Hur
#print axioms DeuringRealizationCore.phi0_add
#print axioms DeuringRealizationCore.phi0_mul
#print axioms DeuringRealizationCore.phi0_one
#print axioms DeuringRealizationCore.realization_of_dual
#print axioms DeuringRealizationCore.three_nsmul_pt
#print axioms DeuringRealizationCore.natCast_not_injective_F4
