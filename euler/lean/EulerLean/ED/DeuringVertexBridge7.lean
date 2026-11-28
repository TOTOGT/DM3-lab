import Mathlib
import DeuringAut
import DeuringTorsion7
import DeuringHurwitz
import DeuringConjugacy7
import EDc7

/-!
# DeuringVertexBridge7.lean   (UNTESTED when written: CI is the only compiler)   STAGE 1

Connects the finite model of `DeuringConjugacy7` to the repo's actual objects `SectionA2.PGL2 7`,
`SectionA3b.Gam`, `SectionA3b.Yp` (the type `Y_7`), at `p = 7, xs = 2, ys = 3`.

## Content
* `red_ofZ`, `red_toHur`: the repo's `Section74b.red 7 2 3` of the Hurwitz quaternion `toHur g` IS the matrix
  `toMat (DeuringConjugacy7.rhoH g)` (a theorem about the repo's `red`, `cz`, `psi`; no copied formula).
* `matE_conj`: the geometric matrix of `g` (`DeuringTorsion7.mat g`, the action on E[7]) equals
  `B * red 7 2 3 (toHur g) * B⁻¹` as LINEAR matrices over `ZMod 7`, with `B = [[1,2],[2,6]]`.
* `homE : AutE →* PGL2 7` (geometric projective image), `GamE := range homE`.
* `GamE_eq`: `GamE = conjP B (Gam 7 2 3)` (equality of subgroups of `PGL2 7`), `card_GamE : Nat.card GamE = 12`.
* `eY : Yp 7 .. ≃ (rightRel GamE quotient)`, `Γ_H A ↦ Γ_E (B A)`; `eY_mk`; `eY_rightmul`: it commutes with
  the ambient right action of `PGL2 7` (represented on cosets by `Γ A ↦ Γ (A h)`).
* `card_Y_eq`: `Nat.card (Yp 7 ..) = Nat.card (quotient by GamE)`.

## NOT proved here
* `Nat.card (Yp 7 ..) = 28`: needs `Nat.card (PGL2 7) = 336` for the repo's quotient type (not in the repo, not here).
* Transport of the constant function, `chiE`, the orthogonal complement, `U`/`T_n` operators (stage 2).
* Any identification of the vertices with supersingular curves or isogeny correspondences; the Hecke operators of
  the repo act by LEFT multiplication by `rhoT x`, so under `Γ A ↦ Γ_E (B A)` they become left multiplication by
  `conjP B (rhoT x)`: that is a transport of the ARITHMETIC operator only.
* `RPEigen` stays OPEN.
-/

open DeuringAut

namespace DeuringVertexBridge7

instance fact7_bridge : Fact (Nat.Prime 7) := ⟨by norm_num⟩

abbrev MF : Type := Matrix (Fin 2) (Fin 2) (ZMod 7)

def toMat (A : DeuringTorsion7.Mat2) : MF :=
  !![(A.a : ZMod 7), (A.b : ZMod 7); (A.c : ZMod 7), (A.d : ZMod 7)]

def Bmat : MF := !![1, 2; 2, 6]
def Binv : MF := !![3, 6; 6, 4]

theorem B_mul_inv : Bmat * Binv = 1 := by decide +kernel
theorem B_inv_mul : Binv * Bmat = 1 := by decide +kernel

def Bu : MFˣ := ⟨Bmat, Binv, B_mul_inv, B_inv_mul⟩

theorem h2_7 : (2 : ZMod 7) ≠ 0 := by decide +kernel
theorem hxy_7 : (2 : ZMod 7) ^ 2 + (3 : ZMod 7) ^ 2 = -1 := by decide +kernel

theorem inv2 : (2 : ZMod 7)⁻¹ = 4 := by
  have h : (2 : ZMod 7) * 4 = 1 := by decide +kernel
  exact inv_eq_of_mul_eq_one_right h

/-! ## The repo's `red` at `p = 7`, `xs = 2`, `ys = 3` on the quaternions `ofZ z` -/

theorem red_ofZ (z : DeuringHurwitz.D4) :
    Section74b.red 7 2 3 (DeuringHurwitz.ofZ z) =
      Section74a.psi (2 : ZMod 7) 3 ((z.1 : ZMod 7) * 4) ((z.2.1 : ZMod 7) * 4)
        ((z.2.2.1 : ZMod 7) * 4) ((z.2.2.2 : ZMod 7) * 4) := by
  have key : ∀ w : ℤ, Section74b.cz 7 ((w : ℚ) / 2) = (w : ZMod 7) * 4 := by
    intro w
    rw [Section74b.cz_eq 7 ((w : ℚ) / 2) w (by ring), inv2]
  unfold Section74b.red
  show Section74a.psi 2 3 (Section74b.cz 7 ((z.1 : ℚ) / 2)) (Section74b.cz 7 ((z.2.1 : ℚ) / 2))
      (Section74b.cz 7 ((z.2.2.1 : ℚ) / 2)) (Section74b.cz 7 ((z.2.2.2 : ℚ) / 2)) = _
  rw [key, key, key, key]

theorem psi_rhoH_all : ∀ g : AutE,
    Section74a.psi (2 : ZMod 7) 3 (((DeuringHurwitz.Zc g).1 : ZMod 7) * 4)
      (((DeuringHurwitz.Zc g).2.1 : ZMod 7) * 4) (((DeuringHurwitz.Zc g).2.2.1 : ZMod 7) * 4)
      (((DeuringHurwitz.Zc g).2.2.2 : ZMod 7) * 4) = toMat (DeuringConjugacy7.rhoH g) := by
  decide +kernel

theorem red_toHur (g : AutE) :
    Section74b.red 7 2 3 (DeuringHurwitz.toHur g) = toMat (DeuringConjugacy7.rhoH g) := by
  show Section74b.red 7 2 3 (DeuringHurwitz.ofZ (DeuringHurwitz.Zc g)) = _
  rw [red_ofZ]
  exact psi_rhoH_all g

theorem matE_conj_all : ∀ g : AutE,
    toMat (DeuringTorsion7.mat g) = Bmat * toMat (DeuringConjugacy7.rhoH g) * Binv := by
  decide +kernel

theorem matE_conj (g : AutE) :
    toMat (DeuringTorsion7.mat g) = Bmat * Section74b.red 7 2 3 (DeuringHurwitz.toHur g) * Binv := by
  rw [red_toHur]
  exact matE_conj_all g

/-! ## The geometric projective image -/

theorem matE_mul_inv : ∀ g : AutE,
    toMat (DeuringTorsion7.mat g) * toMat (DeuringTorsion7.mat g⁻¹) = 1 := by decide +kernel
theorem matE_inv_mul : ∀ g : AutE,
    toMat (DeuringTorsion7.mat g⁻¹) * toMat (DeuringTorsion7.mat g) = 1 := by decide +kernel
theorem matE_one : toMat (DeuringTorsion7.mat 1) = 1 := by decide +kernel
theorem matE_mul : ∀ a b : AutE,
    toMat (DeuringTorsion7.mat (a * b)) = toMat (DeuringTorsion7.mat a) * toMat (DeuringTorsion7.mat b) := by
  decide +kernel

def uE (g : AutE) : MFˣ :=
  ⟨toMat (DeuringTorsion7.mat g), toMat (DeuringTorsion7.mat g⁻¹), matE_mul_inv g, matE_inv_mul g⟩

def uHom : AutE →* MFˣ where
  toFun := uE
  map_one' := Units.ext matE_one
  map_mul' a b := Units.ext (matE_mul a b)

noncomputable def homE : AutE →* SectionA2.PGL2 7 :=
  (QuotientGroup.mk' (Subgroup.center MFˣ)).comp uHom

noncomputable def GamE : Subgroup (SectionA2.PGL2 7) := homE.range

def hurU (g : AutE) : SectionA3a2.HurU :=
  ⟨DeuringHurwitz.toHurUnits g, (SectionA3a2.mem_iff _).2 (DeuringHurwitz.toHur_mem g)⟩

theorem conj_rho (g : AutE) :
    EDc7.conjP 7 Bu (SectionA3a2.rho 7 h2_7 2 3 hxy_7 (hurU g)) = homE g := by
  show EDc7.conjP 7 Bu (SectionA3a2.rhoFun 7 h2_7 2 3 hxy_7 (hurU g)) = homE g
  unfold SectionA3a2.rhoFun
  rw [EDc7.conjP_mk]
  show QuotientGroup.mk _ = QuotientGroup.mk (uE g)
  congr 1
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, SectionA2.redUnit_coe]
  show Bmat * Section74b.red 7 2 3 (DeuringHurwitz.toHur g) * Binv = toMat (DeuringTorsion7.mat g)
  exact (matE_conj g).symm

theorem GamE_eq :
    GamE = (SectionA3b.Gam 7 h2_7 2 3 hxy_7).map (EDc7.conjP 7 Bu) := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨SectionA3a2.rho 7 h2_7 2 3 hxy_7 (hurU g), ⟨hurU g, rfl⟩, conj_rho g⟩
  · rintro ⟨y, ⟨u, rfl⟩, rfl⟩
    obtain ⟨g, hg⟩ := (DeuringHurwitz.hurEquiv_image ((u : (Quaternion ℚ)ˣ) : Quaternion ℚ)).2
      ((SectionA3a2.mem_iff _).1 u.2)
    have hu : u = hurU g := Subtype.ext (Units.ext hg.symm)
    subst hu
    exact ⟨g, (conj_rho g).symm⟩

theorem mem_GamE_conj (g : SectionA2.PGL2 7) :
    EDc7.conjP 7 Bu g ∈ GamE ↔ g ∈ SectionA3b.Gam 7 h2_7 2 3 hxy_7 := by
  rw [GamE_eq]
  exact Subgroup.mem_map_iff_mem (EDc7.conjP_injective 7 Bu)

theorem card_GamE : Nat.card GamE = 12 := by
  rw [GamE_eq]
  have h : Nat.card ((SectionA3b.Gam 7 h2_7 2 3 hxy_7).map (EDc7.conjP 7 Bu)) =
      Nat.card (SectionA3b.Gam 7 h2_7 2 3 hxy_7) :=
    (Nat.card_congr (Subgroup.equivMapOfInjective _ _ (EDc7.conjP_injective 7 Bu)).toEquiv).symm
  rw [h]
  exact SectionA3b.card_Gam 7 h2_7 2 3 hxy_7

/-! ## The quotient equivalence `Γ_H A ↦ Γ_E (B A)` -/

def bP : SectionA2.PGL2 7 := QuotientGroup.mk Bu

theorem conjP_eq (x : SectionA2.PGL2 7) : EDc7.conjP 7 Bu x = bP * x * bP⁻¹ := by
  induction x using QuotientGroup.induction_on with
  | H u => rw [EDc7.conjP_mk]; rfl

abbrev YH : Type := SectionA3b.Yp 7 h2_7 2 3 hxy_7
abbrev YE : Type := Quotient (QuotientGroup.rightRel GamE)

noncomputable def eY : YH ≃ YE :=
  Quotient.congr (Equiv.mulLeft bP) (by
    intro a b
    have key : ∀ x y : SectionA2.PGL2 7,
        (bP * y) * (bP * x)⁻¹ = EDc7.conjP 7 Bu (y * x⁻¹) := by
      intro x y
      rw [conjP_eq]
      group
    constructor
    · intro h
      have h' := QuotientGroup.rightRel_apply.1 h
      apply QuotientGroup.rightRel_apply.2
      show (bP * b) * (bP * a)⁻¹ ∈ GamE
      rw [key]
      exact (mem_GamE_conj _).2 h'
    · intro h
      have h' := QuotientGroup.rightRel_apply.1 h
      apply QuotientGroup.rightRel_apply.2
      have h'' : (bP * b) * (bP * a)⁻¹ ∈ GamE := h'
      rw [key] at h''
      exact (mem_GamE_conj _).1 h'')

theorem eY_mk (g : SectionA2.PGL2 7) :
    eY (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam 7 h2_7 2 3 hxy_7)) g) =
      Quotient.mk (QuotientGroup.rightRel GamE) (bP * g) := rfl

/-- right-equivariance on coset representatives: `Γ_H (A h) ↦ Γ_E (B A h)`. -/
theorem eY_rightmul (g h : SectionA2.PGL2 7) :
    eY (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam 7 h2_7 2 3 hxy_7)) (g * h)) =
      Quotient.mk (QuotientGroup.rightRel GamE) ((bP * g) * h) := by
  rw [eY_mk, mul_assoc]

theorem card_Y_eq : Nat.card YH = Nat.card YE := Nat.card_congr eY

end DeuringVertexBridge7

#print axioms DeuringVertexBridge7.B_mul_inv
#print axioms DeuringVertexBridge7.inv2
#print axioms DeuringVertexBridge7.red_ofZ
#print axioms DeuringVertexBridge7.red_toHur
#print axioms DeuringVertexBridge7.matE_conj
#print axioms DeuringVertexBridge7.matE_mul
#print axioms DeuringVertexBridge7.conj_rho
#print axioms DeuringVertexBridge7.GamE_eq
#print axioms DeuringVertexBridge7.mem_GamE_conj
#print axioms DeuringVertexBridge7.card_GamE
#print axioms DeuringVertexBridge7.eY
#print axioms DeuringVertexBridge7.eY_mk
#print axioms DeuringVertexBridge7.eY_rightmul
#print axioms DeuringVertexBridge7.card_Y_eq
