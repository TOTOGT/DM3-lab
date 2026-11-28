import Mathlib
import DeuringVertexBridge7

/-!
# DeuringSpectral7.lean   (UNTESTED when written: CI is the only compiler)   STAGE 2a

Transport of the determinant character, the constant function, the orthogonal-complement condition and the repo's
Hecke operators `U_n`, `T_n = U_n / 24` along `eY : Y_7 ≃ Γ_E\PGL₂(F₇)` of `DeuringVertexBridge7` (`Γ_H A ↦ Γ_E (B A)`).

* `chi_bP`: `chiP (class of B) = 1` (`det B = 2 = 3^2` in `F_7`, quadratic character 1).
* `chiYE`, `chi_transport`: the determinant character on the quotient by `GamE`, with `chiYE (eY y) = chiY y`.
* `Uf f = f ∘ eY.symm`; `Uf_inner`: it preserves `∑ conj(f) g` (finite counting inner product);
  `Uf_chi`: `Uf chiY = chiYE`; `orth_transport`: `f ⟂ 1, chiY` iff `Uf f ⟂ 1, chiYE` (sum form).
* `UE_formula`: the transported operator `UE f' := Uf (U (f' ∘ eY))` acts on `Γ_E (B g)` by
  `∑_{x ∈ Hn n} f'(Γ_E ((conjP B (rhoT x)) * (B g)))`.  The multipliers are the CONJUGATES `conjP B (rhoT x)`; the repo's
  `U` uses LEFT multiplication by `rhoT x`, so `eY_rightmul` (right translations) is not what intertwines it.
* `eig_transport`: `Tn f = μ f ↔ TE (Uf f) = μ (Uf f)` where `TE` is the transport of `T_n` (division by 24 kept).

## NOT proved here
That `UE` equals an operator defined from geometric endomorphisms or isogenies (the multipliers `conjP B (rhoT x)` for
non-unit `x` are not shown to come from endomorphisms of E: Worker B's domain); `Nat.card (PGL2 7) = 336` and `|Y_7| = 28`
for the repo's quotient (stage 2b); the statement in the `EY`/`Tl` Hilbert-space form of `EDc4.RPEigen` (stage 2c).
`RPEigen` stays OPEN.
-/

open DeuringVertexBridge7

namespace DeuringSpectral7

theorem chi_bP : SectionA4k.chiP 7 bP = 1 := by
  have hd : Matrix.det (Bu : MF) = 2 := by
    show Matrix.det Bmat = 2
    rw [Matrix.det_fin_two]
    decide +kernel
  have h : quadraticChar (ZMod 7) (Matrix.det (Bu : MF)) = 1 := by
    rw [hd, quadraticChar_one_iff_isSquare h2_7]
    exact ⟨3, by decide +kernel⟩
  apply Units.ext
  have hv := SectionA4k.chiGL_val 7 Bu
  show ((SectionA4k.chiP 7 (QuotientGroup.mk Bu) : ℤˣ) : ℤ) = ((1 : ℤˣ) : ℤ)
  rw [SectionA4k.chiP_mk, hv, h]
  rfl

theorem chiP_GamE (γ : SectionA2.PGL2 7) (hγ : γ ∈ GamE) : SectionA4k.chiP 7 γ = 1 := by
  rw [GamE_eq] at hγ
  obtain ⟨y, hy, rfl⟩ := hγ
  rw [EDc7.chiP_conj 7 Bu y]
  exact SectionA4k.chiP_Gam 7 h2_7 2 3 hxy_7 y hy

noncomputable def chiYE : YE → ℂ :=
  Quotient.lift (fun g => (((SectionA4k.chiP 7 g : ℤˣ) : ℤ) : ℂ)) (by
    intro a b hab
    have h := QuotientGroup.rightRel_apply.1 hab
    have h1 : SectionA4k.chiP 7 (b * a⁻¹) = 1 := chiP_GamE _ h
    rw [map_mul, map_inv] at h1
    have h2 : SectionA4k.chiP 7 b = SectionA4k.chiP 7 a := mul_inv_eq_one.1 h1
    show (((SectionA4k.chiP 7 a : ℤˣ) : ℤ) : ℂ) = (((SectionA4k.chiP 7 b : ℤˣ) : ℤ) : ℂ)
    rw [h2])

theorem chi_transport (y : YH) :
    chiYE (eY y) = SectionA4k.chiY 7 h2_7 2 3 hxy_7 y := by
  refine Quotient.inductionOn y (fun g => ?_)
  rw [eY_mk]
  show (((SectionA4k.chiP 7 (bP * g) : ℤˣ) : ℤ) : ℂ) = (((SectionA4k.chiP 7 g : ℤˣ) : ℤ) : ℂ)
  rw [map_mul, chi_bP, one_mul]

/-! ## Function-space transport -/

noncomputable def Uf (f : YH → ℂ) : YE → ℂ := fun z => f (eY.symm z)

theorem Uf_inner [Fintype YH] [Fintype YE] (f g : YH → ℂ) :
    ∑ z : YE, (starRingEnd ℂ) (Uf f z) * Uf g z = ∑ y : YH, (starRingEnd ℂ) (f y) * g y :=
  Fintype.sum_equiv eY.symm _ _ (fun z => rfl)

theorem Uf_one : Uf (fun _ => (1 : ℂ)) = fun _ => (1 : ℂ) := rfl

theorem Uf_chi : Uf (SectionA4k.chiY 7 h2_7 2 3 hxy_7) = chiYE := by
  funext z
  obtain ⟨y, rfl⟩ := eY.surjective z
  show SectionA4k.chiY 7 h2_7 2 3 hxy_7 (eY.symm (eY y)) = chiYE (eY y)
  rw [Equiv.symm_apply_apply, chi_transport]

theorem orth_transport [Fintype YH] [Fintype YE] (f : YH → ℂ) :
    ((∑ y : YH, (starRingEnd ℂ) 1 * f y = 0) ∧
      (∑ y : YH, (starRingEnd ℂ) (SectionA4k.chiY 7 h2_7 2 3 hxy_7 y) * f y = 0)) ↔
    ((∑ z : YE, (starRingEnd ℂ) 1 * Uf f z = 0) ∧
      (∑ z : YE, (starRingEnd ℂ) (chiYE z) * Uf f z = 0)) := by
  have h1 : ∑ z : YE, (starRingEnd ℂ) 1 * Uf f z = ∑ y : YH, (starRingEnd ℂ) 1 * f y :=
    Uf_inner (fun _ => (1 : ℂ)) f
  have h2 : ∑ z : YE, (starRingEnd ℂ) (chiYE z) * Uf f z =
      ∑ y : YH, (starRingEnd ℂ) (SectionA4k.chiY 7 h2_7 2 3 hxy_7 y) * f y := by
    rw [← Uf_chi]
    exact Uf_inner (SectionA4k.chiY 7 h2_7 2 3 hxy_7) f
  rw [h1, h2]

/-! ## Operator transport (arithmetic operators; conjugated left multipliers) -/

noncomputable def UE (n : ℕ) (hn : ¬ 7 ∣ n) (f' : YE → ℂ) : YE → ℂ :=
  Uf (SectionA4e.U 7 h2_7 2 3 hxy_7 n hn (fun y => f' (eY y)))

noncomputable def TE (n : ℕ) (hn : ¬ 7 ∣ n) (f' : YE → ℂ) : YE → ℂ :=
  Uf (SectionA4g.Tn 7 h2_7 2 3 hxy_7 n hn (fun y => f' (eY y)))

theorem Uf_symm_comp (f : YH → ℂ) : (fun y => Uf f (eY y)) = f := by
  funext y
  simp [Uf]

theorem Uf_U (n : ℕ) (hn : ¬ 7 ∣ n) (f : YH → ℂ) :
    Uf (SectionA4e.U 7 h2_7 2 3 hxy_7 n hn f) = UE n hn (Uf f) := by
  simp only [UE]
  rw [Uf_symm_comp]

theorem UE_formula (n : ℕ) (hn : ¬ 7 ∣ n) (f' : YE → ℂ) (g : SectionA2.PGL2 7) :
    UE n hn f' (Quotient.mk (QuotientGroup.rightRel GamE) (bP * g)) =
      ∑ x ∈ (Section77a.Hn_finite n).toFinset,
        f' (Quotient.mk (QuotientGroup.rightRel GamE)
          (EDc7.conjP 7 Bu (SectionA4e.rhoT 7 2 3 x) * (bP * g))) := by
  have hs : eY.symm (Quotient.mk (QuotientGroup.rightRel GamE) (bP * g)) =
      Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam 7 h2_7 2 3 hxy_7)) g :=
    eY.symm_apply_eq.2 (eY_mk g).symm
  simp only [UE, Uf]
  rw [hs, SectionA4e.U_mk 7 h2_7 2 3 hxy_7 n hn]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hm : bP * (SectionA4e.rhoT 7 2 3 x * g) =
      EDc7.conjP 7 Bu (SectionA4e.rhoT 7 2 3 x) * (bP * g) := by
    rw [conjP_eq]
    group
  show f' (eY (Quotient.mk _ (SectionA4e.rhoT 7 2 3 x * g))) = _
  rw [eY_mk, hm]

theorem Uf_Tn_comm (n : ℕ) (hn : ¬ 7 ∣ n) (f : YH → ℂ) :
    Uf (SectionA4g.Tn 7 h2_7 2 3 hxy_7 n hn f) = TE n hn (Uf f) := by
  simp only [TE]
  rw [Uf_symm_comp]

theorem eig_transport (n : ℕ) (hn : ¬ 7 ∣ n) (μ : ℂ) (f : YH → ℂ) :
    SectionA4g.Tn 7 h2_7 2 3 hxy_7 n hn f = μ • f ↔ TE n hn (Uf f) = μ • Uf f := by
  rw [← Uf_Tn_comm]
  constructor
  · intro h
    rw [h]
    rfl
  · intro h
    funext y
    have h' := congrFun h (eY y)
    simpa [Uf] using h'

end DeuringSpectral7

#print axioms DeuringSpectral7.chi_bP
#print axioms DeuringSpectral7.chiP_GamE
#print axioms DeuringSpectral7.chiYE
#print axioms DeuringSpectral7.chi_transport
#print axioms DeuringSpectral7.Uf_inner
#print axioms DeuringSpectral7.Uf_chi
#print axioms DeuringSpectral7.orth_transport
#print axioms DeuringSpectral7.Uf_U
#print axioms DeuringSpectral7.UE_formula
#print axioms DeuringSpectral7.Uf_Tn_comm
#print axioms DeuringSpectral7.eig_transport
