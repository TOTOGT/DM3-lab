import Mathlib
import StageA4o
import DeuringSkolemNoether

/-!
# DeuringHurwitzRho.lean   (UNTESTED when written: CI is the only compiler)

Worker A, task A5.  The arithmetic algebra realization of the reduced Hurwitz order, built on the
repository's existing 'Section74b.red' (the reduction 'psi xs ys (cz ..)' at a splitting 'xs^2+ys^2 = -1') and its
verified properties ('red_one', 'red_mul', 'Section75b.red_sub', 'Section74b.red_ker', 'Section74c.red_surj',
'Section75b.red_smul_p'), WITHOUT re-proving any of them.

* 'OH' : the Hurwitz order as a bundled 'Subring (Quaternion ℚ)' (the repo only had the predicate 'QH').
* 'redHom' : 'OH →+* M_2(F_p)', surjective, with kernel exactly 'p • OH'  (so 'OH/pOH ≃ M_2(F_p)': both sides have
  'p^4' elements; here the isomorphism is exhibited directly through 'red_ker', 'red_surj', no counting).
* 'exists_algEquiv' : any ring hom 'σ : OH →+* M_2(F_p)' that is surjective and kills 'p • OH' factors as
  'σ = α ∘ redHom' with 'α : M_2(F_p) ≃ₐ[F_p] M_2(F_p)' (injectivity of the induced map by finiteness).
* 'conj_of_surj' : (with 'DeuringSkolemNoether.exists_conj') 'σ x = u * red x * u⁻¹' for all 'x ∈ OH', 'u' a unit
  of 'M_2(F_p)'; no condition on 'det u'.
* 'conj_two' : two such 'σ₁, σ₂' are conjugate by a unit.

This is the interface for Worker B: a geometric representation 'σ : OH →+* End(E[p]) ≅ M_2(F_p)' (in any basis of
'E[p]') that is surjective and kills 'p • OH' is automatically conjugate to the arithmetic one.  This file does NOT
construct any geometric representation, does not touch RPEigen (OPEN), and makes no claim about isogenies.
-/

namespace DeuringHurwitzRho

open Section71d

variable (p : ℕ) [Fact p.Prime]

theorem QH_zero : QH (0 : Quaternion ℚ) := by
  have := QH_sub Section73b.QH_one Section73b.QH_one
  simpa using this

theorem QH_neg {x : Quaternion ℚ} (hx : QH x) : QH (-x) := by
  have := QH_sub QH_zero hx
  simpa using this

theorem QH_add {x y : Quaternion ℚ} (hx : QH x) (hy : QH y) : QH (x + y) := by
  have := QH_sub hx (QH_neg hy)
  simpa using this

/-- the Hurwitz order as a bundled subring of the rational quaternions -/
def OH : Subring (Quaternion ℚ) where
  carrier := {x | QH x}
  mul_mem' := fun hx hy => QH_mul hx hy
  one_mem' := Section73b.QH_one
  add_mem' := fun hx hy => QH_add hx hy
  zero_mem' := QH_zero
  neg_mem' := fun hx => QH_neg hx

theorem mem_OH {x : Quaternion ℚ} : x ∈ OH ↔ QH x := Iff.rfl

variable (h2 : (2 : ZMod p) ≠ 0) (xs ys : ZMod p) (hxy : xs ^ 2 + ys ^ 2 = -1)

theorem red_zero : Section74b.red p xs ys 0 = 0 := by
  have := Section75b.red_sub p xs ys Section73b.QH_one Section73b.QH_one
  simpa using this

theorem red_add {x y : Quaternion ℚ} (hx : QH x) (hy : QH y) :
    Section74b.red p xs ys (x + y) = Section74b.red p xs ys x + Section74b.red p xs ys y := by
  have h1 : x + y = x - (0 - y) := by simp
  have h2' := Section75b.red_sub p xs ys QH_zero hy
  rw [h1, Section75b.red_sub p xs ys hx (QH_sub QH_zero hy), h2', red_zero p xs ys]
  simp

/-- the reduction as a ring homomorphism 'O_H → M_2(F_p)' -/
noncomputable def redHom : OH →+* Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun x := Section74b.red p xs ys x.1
  map_one' := Section74b.red_one p h2 xs ys
  map_mul' x y := Section74b.red_mul p h2 xs ys hxy x.2 y.2
  map_zero' := red_zero p xs ys
  map_add' x y := red_add p xs ys x.2 y.2

theorem redHom_apply (x : OH) : redHom p h2 xs ys hxy x = Section74b.red p xs ys x.1 := rfl

theorem redHom_surj : Function.Surjective (redHom p h2 xs ys hxy) := by
  intro M
  obtain ⟨x, hx, hxM⟩ := Section74c.red_surj p h2 xs ys hxy M
  exact ⟨⟨x, hx⟩, hxM⟩

/-- kernel of the reduction is 'p • O_H' -/
theorem redHom_ker (x : OH) (hx : redHom p h2 xs ys hxy x = 0) :
    ∃ y : OH, x.1 = (p : ℚ) • y.1 := by
  obtain ⟨y, hy, hxy'⟩ := Section74b.red_ker p h2 xs ys hxy x.2 hx
  exact ⟨⟨y, hy⟩, hxy'⟩

theorem redHom_smul_p (y : OH) :
    redHom p h2 xs ys hxy ⟨(p : ℚ) • y.1, Section78a.QH_smul_nat p y.2⟩ = 0 :=
  Section75b.red_smul_p p xs ys y.2

/-- a surjective ring hom killing 'p • O_H' is 'α ∘ redHom' for a 'ZMod p'-algebra automorphism 'α' of 'M_2(F_p)' -/
theorem exists_algEquiv (σ : OH →+* Matrix (Fin 2) (Fin 2) (ZMod p))
    (hs : Function.Surjective σ)
    (hp : ∀ y : OH, σ ⟨(p : ℚ) • y.1, Section78a.QH_smul_nat p y.2⟩ = 0) :
    ∃ α : Matrix (Fin 2) (Fin 2) (ZMod p) ≃ₐ[ZMod p] Matrix (Fin 2) (Fin 2) (ZMod p),
      ∀ x : OH, α (redHom p h2 xs ys hxy x) = σ x := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hR := redHom_surj p h2 xs ys hxy
  -- well-definedness of 'σ' along 'redHom'
  have hkey : ∀ x y : OH, redHom p h2 xs ys hxy x = redHom p h2 xs ys hxy y → σ x = σ y := by
    intro x y hxy'
    have h0 : redHom p h2 xs ys hxy (x - y) = 0 := by rw [map_sub, hxy', sub_self]
    obtain ⟨z, hz⟩ := redHom_ker p h2 xs ys hxy (x - y) h0
    have hxyz : x - y = ⟨(p : ℚ) • z.1, Section78a.QH_smul_nat p z.2⟩ := Subtype.ext hz
    have : σ (x - y) = 0 := by rw [hxyz]; exact hp z
    rw [map_sub, sub_eq_zero] at this
    exact this
  let s : Matrix (Fin 2) (Fin 2) (ZMod p) → OH := Function.surjInv hR
  have hs' : ∀ M, redHom p h2 xs ys hxy (s M) = M := Function.surjInv_eq hR
  let φ : Matrix (Fin 2) (Fin 2) (ZMod p) →+* Matrix (Fin 2) (Fin 2) (ZMod p) :=
    { toFun := fun M => σ (s M)
      map_one' := by
        have : σ (s 1) = σ 1 := hkey _ _ (by rw [hs', map_one])
        rw [this, map_one]
      map_mul' := by
        intro A B
        have : σ (s (A * B)) = σ (s A * s B) :=
          hkey _ _ (by rw [hs', map_mul, hs', hs'])
        rw [this, map_mul]
      map_zero' := by
        have : σ (s 0) = σ 0 := hkey _ _ (by rw [hs', map_zero])
        rw [this, map_zero]
      map_add' := by
        intro A B
        have : σ (s (A + B)) = σ (s A + s B) :=
          hkey _ _ (by rw [hs', map_add, hs', hs'])
        rw [this, map_add] }
  have hφ : ∀ x : OH, φ (redHom p h2 xs ys hxy x) = σ x := fun x =>
    hkey _ _ (hs' _)
  have hφsurj : Function.Surjective φ := by
    intro N
    obtain ⟨x, hx⟩ := hs N
    exact ⟨redHom p h2 xs ys hxy x, by rw [hφ, hx]⟩
  have hφinj : Function.Injective φ := Finite.injective_iff_surjective.2 hφsurj
  let e : Matrix (Fin 2) (Fin 2) (ZMod p) ≃+* Matrix (Fin 2) (Fin 2) (ZMod p) :=
    RingEquiv.ofBijective φ ⟨hφinj, hφsurj⟩
  have he : ∀ r : ZMod p, e (algebraMap (ZMod p) (Matrix (Fin 2) (Fin 2) (ZMod p)) r) =
      algebraMap (ZMod p) (Matrix (Fin 2) (Fin 2) (ZMod p)) r := by
    intro r
    rw [← ZMod.natCast_zmod_val r]
    simp only [map_natCast]
  refine ⟨AlgEquiv.ofRingEquiv he, fun x => ?_⟩
  exact hφ x

include h2 xs ys hxy

/-- the arithmetic/geometric conjugator: any surjective 'σ' killing 'p • O_H' is conjugate to 'red' by a unit -/
theorem conj_of_surj (σ : OH →+* Matrix (Fin 2) (Fin 2) (ZMod p))
    (hs : Function.Surjective σ)
    (hp : ∀ y : OH, σ ⟨(p : ℚ) • y.1, Section78a.QH_smul_nat p y.2⟩ = 0) :
    ∃ u : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ, ∀ x : OH,
      σ x = (u : Matrix (Fin 2) (Fin 2) (ZMod p)) * Section74b.red p xs ys x.1 *
        ((u⁻¹ : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ) : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  obtain ⟨α, hα⟩ := exists_algEquiv p h2 xs ys hxy σ hs hp
  obtain ⟨u, hu⟩ := DeuringSkolemNoether.exists_conj α
  refine ⟨u, fun x => ?_⟩
  rw [← hα x, hu]
  rfl

/-- two such representations are conjugate by a unit (e.g. an arithmetic one and a geometric one) -/
theorem conj_two (σ₁ σ₂ : OH →+* Matrix (Fin 2) (Fin 2) (ZMod p))
    (hs₁ : Function.Surjective σ₁) (hs₂ : Function.Surjective σ₂)
    (hp₁ : ∀ y : OH, σ₁ ⟨(p : ℚ) • y.1, Section78a.QH_smul_nat p y.2⟩ = 0)
    (hp₂ : ∀ y : OH, σ₂ ⟨(p : ℚ) • y.1, Section78a.QH_smul_nat p y.2⟩ = 0) :
    ∃ u : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ, ∀ x : OH,
      σ₁ x = (u : Matrix (Fin 2) (Fin 2) (ZMod p)) * σ₂ x *
        ((u⁻¹ : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ) : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  obtain ⟨u₁, h1⟩ := conj_of_surj p h2 xs ys hxy σ₁ hs₁ hp₁
  obtain ⟨u₂, h2'⟩ := conj_of_surj p h2 xs ys hxy σ₂ hs₂ hp₂
  refine ⟨u₁ * u₂⁻¹, fun x => ?_⟩
  have hR : Section74b.red p xs ys x.1 =
      ((u₂⁻¹ : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ) : Matrix (Fin 2) (Fin 2) (ZMod p)) * σ₂ x *
        (u₂ : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    rw [h2' x]; simp [mul_assoc]
  rw [h1 x, hR]
  simp [Units.val_mul, mul_assoc]

end DeuringHurwitzRho

#print axioms DeuringHurwitzRho.OH
#print axioms DeuringHurwitzRho.redHom
#print axioms DeuringHurwitzRho.redHom_surj
#print axioms DeuringHurwitzRho.redHom_ker
#print axioms DeuringHurwitzRho.redHom_smul_p
#print axioms DeuringHurwitzRho.exists_algEquiv
#print axioms DeuringHurwitzRho.conj_of_surj
#print axioms DeuringHurwitzRho.conj_two
