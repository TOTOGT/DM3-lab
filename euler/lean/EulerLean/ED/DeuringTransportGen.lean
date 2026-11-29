import Mathlib
import EDc7

/-!
# DeuringTransportGen.lean   (UNTESTED when written: CI is the only compiler)

Worker A, tasks A3 and A4.  Uniform quotient and spectral transport, for EVERY prime `p`, EVERY splitting `(xs, ys)` and
EVERY invertible conjugator `B : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ`.  No `p = 7` literal and no assumption on `det B`.

* `GamE`, `YE` : the conjugated subgroup `conjP B (Gam)` and its coset space (right cosets).
* `eY`         : `Γ_H A ↦ Γ_E (B A)`, with `eY_mk`, right-equivariance `eY_rightmul`, `card_Y_eq`.
* `chiP p bP`  : a unit of `ℤ`, so `±1`.  `chiYE (eY y) = c * chiY y` with `c = ±1` (`chi_transport`, `chi_sign`).
                 No condition `c = 1`.  Span and orthogonal complement of `{1, χ}` are preserved (`Uh_orth`).
* `Uh`         : linear isometric equivalence `EY p .. ≃ₗᵢ[ℂ] L²(YE)`; `Uh_inner`, `Uh_ne_zero`, `Uh_one`.
* `TlE`        : `Uh ∘ Tl ∘ Uh⁻¹`; exact intertwining `TlE_Uh`; `TlE_fun` (on `Adm p n`: the transported `T_n = U_n/24`).
* `UE_formula` : `U_n` transported = sum over `Hn` with left multipliers `conjP B (rhoT x)`.
* `spectral_transport` : eigenvector hypotheses of `RPEigen` (nonzero, ⟂ one, ⟂ χ, eigen-equation) transfer in both directions.

The conjugator is an arbitrary hypothesis-free input here; that a particular `B` intertwines a GEOMETRIC representation with the
arithmetic one (the equality of `GamE` with the image of the geometric automorphism group) is NOT assumed or proved here and
belongs to the geometric side.  This module never assumes or derives any bound on eigenvalues (RPEigen stays OPEN) and does not
introduce another equivalent formulation of RPEigen.
-/

open SectionA4l SectionA4m SectionA4m2 SectionA4n SectionA4o

namespace DeuringTransportGen

variable (p : ℕ) [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (xs ys : ZMod p)
  (hxy : xs ^ 2 + ys ^ 2 = -1) (B : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ)

/-- the class of `B` in `PGL₂(F_p)` -/
abbrev bP : SectionA2.PGL2 p := QuotientGroup.mk B

theorem conjP_eq (x : SectionA2.PGL2 p) : EDc7.conjP p B x = bP p B * x * (bP p B)⁻¹ := by
  induction x using QuotientGroup.induction_on with
  | H u => rw [EDc7.conjP_mk]; rfl

/-- the conjugated subgroup -/
noncomputable abbrev GamE : Subgroup (SectionA2.PGL2 p) :=
  (SectionA3b.Gam p h2 xs ys hxy).map (EDc7.conjP p B)

theorem mem_GamE_conj (x : SectionA2.PGL2 p) :
    EDc7.conjP p B x ∈ GamE p h2 xs ys hxy B ↔ x ∈ SectionA3b.Gam p h2 xs ys hxy :=
  Subgroup.mem_map_iff_mem (EDc7.conjP_injective p B)

theorem card_GamE : Nat.card (GamE p h2 xs ys hxy B) = 12 := by
  have h : Nat.card (GamE p h2 xs ys hxy B) = Nat.card (SectionA3b.Gam p h2 xs ys hxy) :=
    (Nat.card_congr (Subgroup.equivMapOfInjective _ _ (EDc7.conjP_injective p B)).toEquiv).symm
  rw [h]
  exact SectionA3b.card_Gam p h2 xs ys hxy

abbrev YH : Type := SectionA3b.Yp p h2 xs ys hxy
abbrev YE : Type := Quotient (QuotientGroup.rightRel (GamE p h2 xs ys hxy B))

noncomputable def eY : YH p h2 xs ys hxy ≃ YE p h2 xs ys hxy B :=
  Quotient.congr (Equiv.mulLeft (bP p B)) (by
    intro a b
    have key : ∀ x y : SectionA2.PGL2 p,
        (bP p B * y) * (bP p B * x)⁻¹ = EDc7.conjP p B (y * x⁻¹) := by
      intro x y
      rw [conjP_eq]
      group
    constructor
    · intro h
      have h' := QuotientGroup.rightRel_apply.1 h
      apply QuotientGroup.rightRel_apply.2
      show (bP p B * b) * (bP p B * a)⁻¹ ∈ GamE p h2 xs ys hxy B
      rw [key]
      exact (mem_GamE_conj p h2 xs ys hxy B _).2 h'
    · intro h
      have h' := QuotientGroup.rightRel_apply.1 h
      apply QuotientGroup.rightRel_apply.2
      have h'' : (bP p B * b) * (bP p B * a)⁻¹ ∈ GamE p h2 xs ys hxy B := h'
      rw [key] at h''
      exact (mem_GamE_conj p h2 xs ys hxy B _).1 h'')

theorem eY_mk (g : SectionA2.PGL2 p) :
    eY p h2 xs ys hxy B
        (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2 xs ys hxy)) g) =
      Quotient.mk (QuotientGroup.rightRel (GamE p h2 xs ys hxy B)) (bP p B * g) := rfl

theorem eY_rightmul (g h : SectionA2.PGL2 p) :
    eY p h2 xs ys hxy B
        (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2 xs ys hxy)) (g * h)) =
      Quotient.mk (QuotientGroup.rightRel (GamE p h2 xs ys hxy B)) ((bP p B * g) * h) := by
  rw [eY_mk, mul_assoc]

theorem card_Y_eq : Nat.card (YH p h2 xs ys hxy) = Nat.card (YE p h2 xs ys hxy B) :=
  Nat.card_congr (eY p h2 xs ys hxy B)

/-! ## The determinant character: a global sign `c = ±1`, no condition on `det B` -/

/-- the sign of the transported exceptional character, as a complex number -/
noncomputable def cs : ℂ := (((SectionA4k.chiP p (bP p B) : ℤˣ) : ℤ) : ℂ)

theorem chi_sign : cs p B = 1 ∨ cs p B = -1 := by
  unfold cs
  rcases Int.units_eq_one_or (SectionA4k.chiP p (bP p B)) with h | h
  · left; rw [h]; simp
  · right; rw [h]; simp

theorem cs_ne_zero : cs p B ≠ 0 := by
  rcases chi_sign p B with h | h <;> rw [h] <;> norm_num

theorem cs_conj : (starRingEnd ℂ) (cs p B) = cs p B := by
  rcases chi_sign p B with h | h <;> rw [h] <;> simp

theorem chiP_GamE (γ : SectionA2.PGL2 p) (hγ : γ ∈ GamE p h2 xs ys hxy B) :
    SectionA4k.chiP p γ = 1 := by
  obtain ⟨y, hy, rfl⟩ := hγ
  rw [EDc7.chiP_conj p B y]
  exact SectionA4k.chiP_Gam p h2 xs ys hxy y hy

noncomputable def chiYE : YE p h2 xs ys hxy B → ℂ :=
  Quotient.lift (fun g => (((SectionA4k.chiP p g : ℤˣ) : ℤ) : ℂ)) (by
    intro a b hab
    have h := QuotientGroup.rightRel_apply.1 hab
    have h1 : SectionA4k.chiP p (b * a⁻¹) = 1 := chiP_GamE p h2 xs ys hxy B _ h
    rw [map_mul, map_inv] at h1
    have h3 : SectionA4k.chiP p b = SectionA4k.chiP p a := mul_inv_eq_one.1 h1
    show (((SectionA4k.chiP p a : ℤˣ) : ℤ) : ℂ) = (((SectionA4k.chiP p b : ℤˣ) : ℤ) : ℂ)
    rw [h3])

theorem chi_transport (y : YH p h2 xs ys hxy) :
    chiYE p h2 xs ys hxy B (eY p h2 xs ys hxy B y) = cs p B * SectionA4k.chiY p h2 xs ys hxy y := by
  refine Quotient.inductionOn y (fun g => ?_)
  rw [eY_mk]
  show (((SectionA4k.chiP p (bP p B * g) : ℤˣ) : ℤ) : ℂ) =
    (((SectionA4k.chiP p (bP p B) : ℤˣ) : ℤ) : ℂ) * (((SectionA4k.chiP p g : ℤˣ) : ℤ) : ℂ)
  rw [map_mul, Units.val_mul, Int.cast_mul]

/-! ## Function-space transport -/

noncomputable def Uf (f : YH p h2 xs ys hxy → ℂ) : YE p h2 xs ys hxy B → ℂ :=
  fun z => f ((eY p h2 xs ys hxy B).symm z)

theorem Uf_inner [Fintype (YH p h2 xs ys hxy)] [Fintype (YE p h2 xs ys hxy B)]
    (f g : YH p h2 xs ys hxy → ℂ) :
    ∑ z : YE p h2 xs ys hxy B,
        (starRingEnd ℂ) (Uf p h2 xs ys hxy B f z) * Uf p h2 xs ys hxy B g z =
      ∑ y : YH p h2 xs ys hxy, (starRingEnd ℂ) (f y) * g y :=
  Fintype.sum_equiv (eY p h2 xs ys hxy B).symm _ _ (fun z => rfl)

theorem chiYE_apply (z : YE p h2 xs ys hxy B) :
    chiYE p h2 xs ys hxy B z =
      cs p B * Uf p h2 xs ys hxy B (SectionA4k.chiY p h2 xs ys hxy) z := by
  obtain ⟨y, rfl⟩ := (eY p h2 xs ys hxy B).surjective z
  show chiYE p h2 xs ys hxy B (eY p h2 xs ys hxy B y) =
    cs p B * SectionA4k.chiY p h2 xs ys hxy ((eY p h2 xs ys hxy B).symm (eY p h2 xs ys hxy B y))
  rw [Equiv.symm_apply_apply, chi_transport]

theorem orth_transport [Fintype (YH p h2 xs ys hxy)] [Fintype (YE p h2 xs ys hxy B)]
    (f : YH p h2 xs ys hxy → ℂ) :
    ((∑ y : YH p h2 xs ys hxy, (starRingEnd ℂ) 1 * f y = 0) ∧
      (∑ y : YH p h2 xs ys hxy, (starRingEnd ℂ) (SectionA4k.chiY p h2 xs ys hxy y) * f y = 0)) ↔
    ((∑ z : YE p h2 xs ys hxy B, (starRingEnd ℂ) 1 * Uf p h2 xs ys hxy B f z = 0) ∧
      (∑ z : YE p h2 xs ys hxy B, (starRingEnd ℂ) (chiYE p h2 xs ys hxy B z) *
          Uf p h2 xs ys hxy B f z = 0)) := by
  have h1 : ∑ z : YE p h2 xs ys hxy B, (starRingEnd ℂ) 1 * Uf p h2 xs ys hxy B f z =
      ∑ y : YH p h2 xs ys hxy, (starRingEnd ℂ) 1 * f y :=
    Uf_inner p h2 xs ys hxy B (fun _ => (1 : ℂ)) f
  have h2' : ∑ z : YE p h2 xs ys hxy B, (starRingEnd ℂ) (chiYE p h2 xs ys hxy B z) *
        Uf p h2 xs ys hxy B f z =
      cs p B * ∑ y : YH p h2 xs ys hxy,
        (starRingEnd ℂ) (SectionA4k.chiY p h2 xs ys hxy y) * f y := by
    have hz : ∀ z : YE p h2 xs ys hxy B,
        (starRingEnd ℂ) (chiYE p h2 xs ys hxy B z) * Uf p h2 xs ys hxy B f z =
          cs p B * ((starRingEnd ℂ) (Uf p h2 xs ys hxy B (SectionA4k.chiY p h2 xs ys hxy) z) *
            Uf p h2 xs ys hxy B f z) := by
      intro z
      rw [chiYE_apply, map_mul, cs_conj]
      ring
    simp_rw [hz]
    rw [← Finset.mul_sum]
    rw [Uf_inner p h2 xs ys hxy B (SectionA4k.chiY p h2 xs ys hxy) f]
  rw [h1, h2']
  constructor
  · rintro ⟨a, b⟩
    exact ⟨a, by rw [b, mul_zero]⟩
  · rintro ⟨a, b⟩
    refine ⟨a, ?_⟩
    rcases mul_eq_zero.1 b with h | h
    · exact absurd h (cs_ne_zero p B)
    · exact h

/-! ## Operator transport (arithmetic operators; conjugated left multipliers) -/

noncomputable def UE (n : ℕ) (hn : ¬ p ∣ n) (f' : YE p h2 xs ys hxy B → ℂ) :
    YE p h2 xs ys hxy B → ℂ :=
  Uf p h2 xs ys hxy B
    (SectionA4e.U p h2 xs ys hxy n hn (fun y => f' (eY p h2 xs ys hxy B y)))

noncomputable def TE (n : ℕ) (hn : ¬ p ∣ n) (f' : YE p h2 xs ys hxy B → ℂ) :
    YE p h2 xs ys hxy B → ℂ :=
  Uf p h2 xs ys hxy B
    (SectionA4g.Tn p h2 xs ys hxy n hn (fun y => f' (eY p h2 xs ys hxy B y)))

theorem Uf_symm_comp (f : YH p h2 xs ys hxy → ℂ) :
    (fun y => Uf p h2 xs ys hxy B f (eY p h2 xs ys hxy B y)) = f := by
  funext y
  simp [Uf]

theorem Uf_U (n : ℕ) (hn : ¬ p ∣ n) (f : YH p h2 xs ys hxy → ℂ) :
    Uf p h2 xs ys hxy B (SectionA4e.U p h2 xs ys hxy n hn f) =
      UE p h2 xs ys hxy B n hn (Uf p h2 xs ys hxy B f) := by
  simp only [UE]
  rw [Uf_symm_comp]

theorem UE_formula (n : ℕ) (hn : ¬ p ∣ n) (f' : YE p h2 xs ys hxy B → ℂ) (g : SectionA2.PGL2 p) :
    UE p h2 xs ys hxy B n hn f'
        (Quotient.mk (QuotientGroup.rightRel (GamE p h2 xs ys hxy B)) (bP p B * g)) =
      ∑ x ∈ (Section77a.Hn_finite n).toFinset,
        f' (Quotient.mk (QuotientGroup.rightRel (GamE p h2 xs ys hxy B))
          (EDc7.conjP p B (SectionA4e.rhoT p xs ys x) * (bP p B * g))) := by
  have hs : (eY p h2 xs ys hxy B).symm
        (Quotient.mk (QuotientGroup.rightRel (GamE p h2 xs ys hxy B)) (bP p B * g)) =
      Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2 xs ys hxy)) g :=
    (eY p h2 xs ys hxy B).symm_apply_eq.2 (eY_mk p h2 xs ys hxy B g).symm
  simp only [UE, Uf]
  rw [hs, SectionA4e.U_mk p h2 xs ys hxy n hn]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hm : bP p B * (SectionA4e.rhoT p xs ys x * g) =
      EDc7.conjP p B (SectionA4e.rhoT p xs ys x) * (bP p B * g) := by
    rw [conjP_eq]
    group
  show f' (eY p h2 xs ys hxy B (Quotient.mk _ (SectionA4e.rhoT p xs ys x * g))) = _
  rw [eY_mk, hm]

theorem Uf_Tn_comm (n : ℕ) (hn : ¬ p ∣ n) (f : YH p h2 xs ys hxy → ℂ) :
    Uf p h2 xs ys hxy B (SectionA4g.Tn p h2 xs ys hxy n hn f) =
      TE p h2 xs ys hxy B n hn (Uf p h2 xs ys hxy B f) := by
  simp only [TE]
  rw [Uf_symm_comp]

/-! ## Hilbert-space transport using the repository's `EY`, `Tl`, `oneY`, `chiE` -/

open Classical

noncomputable instance fintypeYE : Fintype (YE p h2 xs ys hxy B) :=
  Fintype.ofEquiv (YH p h2 xs ys hxy) (eY p h2 xs ys hxy B)

abbrev EYE : Type := EuclideanSpace ℂ (YE p h2 xs ys hxy B)

noncomputable def Uh : EY p h2 xs ys hxy ≃ₗᵢ[ℂ] EYE p h2 xs ys hxy B :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (eY p h2 xs ys hxy B)

theorem Uh_apply (f : EY p h2 xs ys hxy) (z : YE p h2 xs ys hxy B) :
    (Uh p h2 xs ys hxy B f).ofLp z = f.ofLp ((eY p h2 xs ys hxy B).symm z) := by
  first | rfl | simp [Uh]

theorem Uh_symm_apply (g : EYE p h2 xs ys hxy B) (y : YH p h2 xs ys hxy) :
    ((Uh p h2 xs ys hxy B).symm g).ofLp y = g.ofLp (eY p h2 xs ys hxy B y) := by
  have h : Uh p h2 xs ys hxy B ((Uh p h2 xs ys hxy B).symm g) = g :=
    (Uh p h2 xs ys hxy B).apply_symm_apply g
  have h' := congrArg (fun v : EYE p h2 xs ys hxy B => v.ofLp (eY p h2 xs ys hxy B y)) h
  simp only [Uh_apply, Equiv.symm_apply_apply] at h'
  exact h'

theorem Uh_inner (f g : EY p h2 xs ys hxy) :
    inner ℂ (Uh p h2 xs ys hxy B f) (Uh p h2 xs ys hxy B g) = inner ℂ f g :=
  (Uh p h2 xs ys hxy B).inner_map_map f g

theorem Uh_ne_zero (f : EY p h2 xs ys hxy) : Uh p h2 xs ys hxy B f ≠ 0 ↔ f ≠ 0 := by
  rw [Ne, Ne, map_eq_zero_iff _ (Uh p h2 xs ys hxy B).injective]

noncomputable def oneYE : EYE p h2 xs ys hxy B := WithLp.toLp 2 (fun _ => (1 : ℂ))
noncomputable def chiEE : EYE p h2 xs ys hxy B := WithLp.toLp 2 (chiYE p h2 xs ys hxy B)

theorem Uh_one : Uh p h2 xs ys hxy B (oneY p h2 xs ys hxy) = oneYE p h2 xs ys hxy B := by
  ext z
  rw [Uh_apply]
  rfl

/-- the transported exceptional character is `c ·` the image of `chiE`, with `c = ±1` -/
theorem Uh_chi : chiEE p h2 xs ys hxy B = cs p B • Uh p h2 xs ys hxy B (chiE p h2 xs ys hxy) := by
  ext z
  rw [PiLp.smul_apply, Uh_apply]
  exact chiYE_apply p h2 xs ys hxy B z

/-- the span and orthogonal complement of `{1, χ}` correspond exactly -/
theorem Uh_orth (f : EY p h2 xs ys hxy) :
    (inner ℂ (oneY p h2 xs ys hxy) f = 0 ∧ inner ℂ (chiE p h2 xs ys hxy) f = 0) ↔
    (inner ℂ (oneYE p h2 xs ys hxy B) (Uh p h2 xs ys hxy B f) = 0 ∧
      inner ℂ (chiEE p h2 xs ys hxy B) (Uh p h2 xs ys hxy B f) = 0) := by
  have e1 : inner ℂ (oneYE p h2 xs ys hxy B) (Uh p h2 xs ys hxy B f) =
      inner ℂ (oneY p h2 xs ys hxy) f := by
    rw [← Uh_one p h2 xs ys hxy B, Uh_inner]
  have e2 : inner ℂ (chiEE p h2 xs ys hxy B) (Uh p h2 xs ys hxy B f) =
      (starRingEnd ℂ) (cs p B) * inner ℂ (chiE p h2 xs ys hxy) f := by
    rw [Uh_chi, inner_smul_left, Uh_inner]
  rw [e1, e2]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨a, by rw [b, mul_zero]⟩
  · rintro ⟨a, b⟩
    refine ⟨a, ?_⟩
    rcases mul_eq_zero.1 b with h | h
    · exact absurd h (by rw [cs_conj]; exact cs_ne_zero p B)
    · exact h

noncomputable def TlE (n : ℕ) : EYE p h2 xs ys hxy B →ₗ[ℂ] EYE p h2 xs ys hxy B :=
  ((Uh p h2 xs ys hxy B).toLinearEquiv : EY p h2 xs ys hxy →ₗ[ℂ] EYE p h2 xs ys hxy B) ∘ₗ
    (Tl p h2 xs ys hxy n) ∘ₗ
    ((Uh p h2 xs ys hxy B).symm.toLinearEquiv : EYE p h2 xs ys hxy B →ₗ[ℂ] EY p h2 xs ys hxy)

theorem TlE_Uh (n : ℕ) (f : EY p h2 xs ys hxy) :
    TlE p h2 xs ys hxy B n (Uh p h2 xs ys hxy B f) =
      Uh p h2 xs ys hxy B (Tl p h2 xs ys hxy n f) := by
  simp [TlE]

theorem TlE_fun (n : ℕ) (h : Adm p n) (g : EYE p h2 xs ys hxy B) :
    (TlE p h2 xs ys hxy B n g).ofLp = TE p h2 xs ys hxy B n h.2 g.ofLp := by
  funext z
  have h1 : TlE p h2 xs ys hxy B n g =
      Uh p h2 xs ys hxy B (Tl p h2 xs ys hxy n ((Uh p h2 xs ys hxy B).symm g)) := by
    have := TlE_Uh p h2 xs ys hxy B n ((Uh p h2 xs ys hxy B).symm g)
    simpa using this
  rw [h1, Uh_apply, Tl_fun p h2 xs ys hxy n h]
  have hs : ((Uh p h2 xs ys hxy B).symm g).ofLp = fun y => g.ofLp (eY p h2 xs ys hxy B y) :=
    funext (Uh_symm_apply p h2 xs ys hxy B g)
  rw [hs]
  rfl

theorem Tl_eig_iff (n : ℕ) (μ : ℂ) (f : EY p h2 xs ys hxy) :
    Tl p h2 xs ys hxy n f = μ • f ↔
      TlE p h2 xs ys hxy B n (Uh p h2 xs ys hxy B f) = μ • Uh p h2 xs ys hxy B f := by
  rw [TlE_Uh, ← map_smul, (Uh p h2 xs ys hxy B).injective.eq_iff]

/-- every eigenvector hypothesis of `RPEigen` is equivalent to its transported version -/
theorem spectral_transport (n : ℕ) (μ : ℂ) (f : EY p h2 xs ys hxy) :
    (f ≠ 0 ∧ inner ℂ (oneY p h2 xs ys hxy) f = 0 ∧ inner ℂ (chiE p h2 xs ys hxy) f = 0 ∧
        Tl p h2 xs ys hxy n f = μ • f) ↔
    (Uh p h2 xs ys hxy B f ≠ 0 ∧
        inner ℂ (oneYE p h2 xs ys hxy B) (Uh p h2 xs ys hxy B f) = 0 ∧
        inner ℂ (chiEE p h2 xs ys hxy B) (Uh p h2 xs ys hxy B f) = 0 ∧
        TlE p h2 xs ys hxy B n (Uh p h2 xs ys hxy B f) = μ • Uh p h2 xs ys hxy B f) := by
  rw [Uh_ne_zero, ← Tl_eig_iff]
  have := Uh_orth p h2 xs ys hxy B f
  constructor
  · rintro ⟨a, b, c, d⟩
    exact ⟨a, (this.1 ⟨b, c⟩).1, (this.1 ⟨b, c⟩).2, d⟩
  · rintro ⟨a, b, c, d⟩
    exact ⟨a, (this.2 ⟨b, c⟩).1, (this.2 ⟨b, c⟩).2, d⟩

end DeuringTransportGen

#print axioms DeuringTransportGen.card_GamE
#print axioms DeuringTransportGen.eY
#print axioms DeuringTransportGen.eY_rightmul
#print axioms DeuringTransportGen.card_Y_eq
#print axioms DeuringTransportGen.chi_sign
#print axioms DeuringTransportGen.chi_transport
#print axioms DeuringTransportGen.orth_transport
#print axioms DeuringTransportGen.UE_formula
#print axioms DeuringTransportGen.Uf_Tn_comm
#print axioms DeuringTransportGen.Uh
#print axioms DeuringTransportGen.Uh_inner
#print axioms DeuringTransportGen.Uh_ne_zero
#print axioms DeuringTransportGen.Uh_one
#print axioms DeuringTransportGen.Uh_chi
#print axioms DeuringTransportGen.Uh_orth
#print axioms DeuringTransportGen.TlE
#print axioms DeuringTransportGen.TlE_Uh
#print axioms DeuringTransportGen.TlE_fun
#print axioms DeuringTransportGen.Tl_eig_iff
#print axioms DeuringTransportGen.spectral_transport
