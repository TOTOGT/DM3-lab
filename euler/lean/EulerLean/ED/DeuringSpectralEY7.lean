import Mathlib
import DeuringSpectral7
import EDc8

/-!
# DeuringSpectralEY7.lean   (UNTESTED when written: CI is the only compiler)   STAGE 2c

The transport of `DeuringSpectral7` in the exact Hilbert-space form of `EDc4.RPEigen` at `(p, xs, ys) = (7, 2, 3)`.

* `Uh : EY 7 .. ≃ₗᵢ[ℂ] EuclideanSpace ℂ YE`, `f ↦ f ∘ eY.symm` (linear isometric equivalence; `YE` is the quotient of
  `PGL2 7` by `GamE`, the projective image of the finite automorphism-action model of `DeuringTorsion7`).
* `Uh_inner`, `Uh_one`, `Uh_chi`: inner products, `oneY ↦ oneYE`, `chiE ↦ chiEE`.
* `TlE := Uh ∘ Tl ∘ Uh⁻¹`, `TlE_Uh` (exact intertwining) and `TlE_fun` (on `Adm 7 n` it is the repo's `Tn = U_n/24`
  transported: `Uf (Tn (g ∘ eY))`).
* `RPEigenE`: the statement of `RPEigen` at `(7,2,3)` for `TlE`, `oneYE`, `chiEE`; `rpeigen_iff`:
  `EDcSplitTransport.RPEigenAt 7 .. ↔ RPEigenE`.  Both sides are HYPOTHESES here.

## NOT proved here
`RPEigen`, `RPEigenAt 7 ..` or `RPEigenE` themselves (all stay OPEN: nothing here assumes or derives the Ramanujan bound);
that `YE`/`TlE` is a geometric (isogeny) space/operator: `YE` is built from the finite automorphism-action model, and the
transported operator uses the conjugated multipliers `conjP B (rhoT x)` (see `DeuringSpectral7.UE_formula`).
-/

open DeuringVertexBridge7 DeuringSpectral7
open SectionA4l SectionA4m SectionA4m2 SectionA4n SectionA4o

namespace DeuringSpectralEY7

open Classical

noncomputable instance fintypeYE : Fintype YE := Fintype.ofEquiv YH eY

abbrev EYH : Type := EY 7 h2_7 2 3 hxy_7
abbrev EYE : Type := EuclideanSpace ℂ YE

noncomputable def Uh : EYH ≃ₗᵢ[ℂ] EYE := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eY

theorem Uh_apply (f : EYH) (z : YE) : (Uh f).ofLp z = f.ofLp (eY.symm z) := by
  first | rfl | simp [Uh]

theorem Uh_symm_apply (g : EYE) (y : YH) : (Uh.symm g).ofLp y = g.ofLp (eY y) := by
  have h : Uh (Uh.symm g) = g := Uh.apply_symm_apply g
  have h' := congrArg (fun v : EYE => v.ofLp (eY y)) h
  simp only [Uh_apply, Equiv.symm_apply_apply] at h'
  exact h'

theorem Uh_inner (f g : EYH) : inner ℂ (Uh f) (Uh g) = inner ℂ f g := Uh.inner_map_map f g

theorem Uh_ne_zero (f : EYH) : Uh f ≠ 0 ↔ f ≠ 0 := by
  rw [Ne, Ne, map_eq_zero_iff _ Uh.injective]

noncomputable def oneYE : EYE := WithLp.toLp 2 (fun _ => (1 : ℂ))
noncomputable def chiEE : EYE := WithLp.toLp 2 chiYE

theorem Uh_one : Uh (oneY 7 h2_7 2 3 hxy_7) = oneYE := by
  ext z
  rw [Uh_apply]
  rfl

theorem Uh_chi : Uh (chiE 7 h2_7 2 3 hxy_7) = chiEE := by
  ext z
  rw [Uh_apply]
  have := congrFun Uf_chi z
  exact this

/-! ## The transported Hecke operator -/

noncomputable def TlE (n : ℕ) : EYE →ₗ[ℂ] EYE :=
  (Uh.toLinearEquiv : EYH →ₗ[ℂ] EYE) ∘ₗ (Tl 7 h2_7 2 3 hxy_7 n) ∘ₗ
    (Uh.symm.toLinearEquiv : EYE →ₗ[ℂ] EYH)

theorem TlE_Uh (n : ℕ) (f : EYH) : TlE n (Uh f) = Uh (Tl 7 h2_7 2 3 hxy_7 n f) := by
  simp [TlE]

theorem TlE_fun (n : ℕ) (h : Adm 7 n) (g : EYE) :
    (TlE n g).ofLp = TE n h.2 g.ofLp := by
  funext z
  have h1 : TlE n g = Uh (Tl 7 h2_7 2 3 hxy_7 n (Uh.symm g)) := by
    have := TlE_Uh n (Uh.symm g)
    simpa using this
  rw [h1, Uh_apply, Tl_fun 7 h2_7 2 3 hxy_7 n h]
  have hs : (Uh.symm g).ofLp = fun y => g.ofLp (eY y) := funext (Uh_symm_apply g)
  rw [hs]
  rfl

theorem Tl_eig_iff (n : ℕ) (μ : ℂ) (f : EYH) :
    Tl 7 h2_7 2 3 hxy_7 n f = μ • f ↔ TlE n (Uh f) = μ • Uh f := by
  rw [TlE_Uh, ← map_smul, Uh.injective.eq_iff]

/-! ## `RPEigen` at `(7, 2, 3)`, on the original and the transported side -/

open Classical in
/-- `RPEigen` at `(7,2,3)` for the transported operator, `oneYE`, `chiEE` on `L²(YE)`.  A HYPOTHESIS; never asserted. -/
def RPEigenE : Prop :=
  ∀ (l : ℕ), l.Prime → l % 4 = 3 → Adm 7 l →
    ∀ (μ : ℝ) (f : EYE), f ≠ 0 →
      inner ℂ oneYE f = 0 → inner ℂ chiEE f = 0 →
      TlE l f = (μ : ℂ) • f → |μ| ≤ 2 * Real.sqrt l

theorem rpeigen_iff : EDcSplitTransport.RPEigenAt 7 h2_7 2 3 hxy_7 ↔ RPEigenE := by
  constructor
  · intro hR l hl hl4 hA μ g hg h1 h2 hT
    obtain ⟨f, rfl⟩ := Uh.surjective g
    refine hR l hl hl4 hA μ f ((Uh_ne_zero f).1 hg) ?_ ?_ ?_
    · rw [← Uh_inner, Uh_one]; exact h1
    · rw [← Uh_inner, Uh_chi]; exact h2
    · exact (Tl_eig_iff l (μ : ℂ) f).2 hT
  · intro hE l hl hl4 hA μ f hf h1 h2 hT
    refine hE l hl hl4 hA μ (Uh f) ((Uh_ne_zero f).2 hf) ?_ ?_ ?_
    · rw [← Uh_one, Uh_inner]; exact h1
    · rw [← Uh_chi, Uh_inner]; exact h2
    · exact (Tl_eig_iff l (μ : ℂ) f).1 hT

end DeuringSpectralEY7

#print axioms DeuringSpectralEY7.Uh_apply
#print axioms DeuringSpectralEY7.Uh_symm_apply
#print axioms DeuringSpectralEY7.Uh_inner
#print axioms DeuringSpectralEY7.Uh_ne_zero
#print axioms DeuringSpectralEY7.Uh_one
#print axioms DeuringSpectralEY7.Uh_chi
#print axioms DeuringSpectralEY7.TlE_Uh
#print axioms DeuringSpectralEY7.TlE_fun
#print axioms DeuringSpectralEY7.Tl_eig_iff
#print axioms DeuringSpectralEY7.rpeigen_iff
#print axioms DeuringSpectralEY7.Uh
#print axioms DeuringSpectralEY7.TlE
