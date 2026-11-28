import Mathlib
import DeuringAut
import StageA4o

/-!
# DeuringHurwitz.lean   (UNTESTED when written: CI is the only compiler)

Explicit isomorphism between `DeuringAut.AutE` (the 24 admissible `(u,s,t)` over F4, composed by `comp`)
and the Hurwitz unit group `{x : Quaternion ℚ | QH x ∧ normSq x = 1}` of `StageA4o` (the cumulative file whose `Section71d.QH` and `Section73e.units_QH_count` are identical to `Stage73e`'s; imported instead so this module can be imported together with `EDc7`).

## Content
* Targets A/B: `Zel, Iel, Jel, Kel, Cel : AutE`, with `I² = J² = K² = Z`, `IJ = K`, `JK = I`, `KI = J`,
  `Z` central of order 2, `C³ = 1`, `C I C⁻¹ = J`, `C J C⁻¹ = K`, `C K C⁻¹ = I`; the subgroup `{u = 1}`
  (8 elements) is stable under conjugation by `C`; normal form `g = q * C^m` exists and is unique.
* Target C: `toHur : AutE →* Quaternion ℚ` given by an explicit lookup `g ↦ qMap(g C^{-m}) c^m`, `c = (-1-i-j-k)/2`;
  it is multiplicative (kernel check over 24×24 pairs), injective, has image exactly
  `{x | QH x ∧ normSq x = 1}`, and `hurEquiv : AutE ≃* range`.

## NOT proved here
That `AutE` is the full automorphism group of `E` over the algebraic closure, any endomorphism ring, any
connection to RPEigen.  This is a statement about a finite group of 24 explicit triples only.
-/

open DeuringAut

namespace DeuringHurwitz

/-! ## Targets A and B: Q8 ⋊ C3 inside AutE -/

def hw : F4 := ⟨0, 1⟩
def hw2 : F4 := ⟨1, 1⟩

def Zp : Par F4 := ⟨1, 0, 1⟩
def Ip : Par F4 := ⟨1, 1, hw2⟩
def Jp : Par F4 := ⟨1, hw, hw2⟩
def Kp : Par F4 := ⟨1, hw2, hw2⟩
def Cp : Par F4 := ⟨hw, 0, 0⟩

theorem adm_Z : Adm Zp := by decide +kernel
theorem adm_I : Adm Ip := by decide +kernel
theorem adm_J : Adm Jp := by decide +kernel
theorem adm_K : Adm Kp := by decide +kernel
theorem adm_C : Adm Cp := by decide +kernel

def Zel : AutE := ⟨Zp, adm_Z⟩
def Iel : AutE := ⟨Ip, adm_I⟩
def Jel : AutE := ⟨Jp, adm_J⟩
def Kel : AutE := ⟨Kp, adm_K⟩
def Cel : AutE := ⟨Cp, adm_C⟩

theorem q8_squares : Iel * Iel = Zel ∧ Jel * Jel = Zel ∧ Kel * Kel = Zel := by decide +kernel
theorem q8_products : Iel * Jel = Kel ∧ Jel * Kel = Iel ∧ Kel * Iel = Jel := by decide +kernel
theorem q8_anticomm : Jel * Iel = Zel * Kel ∧ Kel * Jel = Zel * Iel ∧ Iel * Kel = Zel * Jel := by
  decide +kernel
theorem Z_central : ∀ g : AutE, Zel * g = g * Zel := by decide +kernel
theorem Z_order : Zel * Zel = 1 ∧ Zel ≠ 1 := by decide +kernel
theorem C_order : Cel * Cel * Cel = 1 ∧ Cel ≠ 1 := by decide +kernel
theorem C_conj :
    Cel * Iel * Cel⁻¹ = Jel ∧ Cel * Jel * Cel⁻¹ = Kel ∧ Cel * Kel * Cel⁻¹ = Iel := by decide +kernel

/-- The normal subgroup `{u = 1}` (Q8). -/
def InQ8 (g : AutE) : Prop := g.1.u = 1

instance : DecidablePred InQ8 := fun g => by unfold InQ8; infer_instance

theorem card_Q8 : (Finset.univ.filter (fun g : AutE => InQ8 g)).card = 8 := by decide +kernel
theorem Q8_conj : ∀ g q : AutE, InQ8 q → InQ8 (g * q * g⁻¹) := by decide +kernel
theorem Q8_mul : ∀ a b : AutE, InQ8 a → InQ8 b → InQ8 (a * b) := by decide +kernel

/-- Existence of the normal form `q * C^m`. -/
theorem normal_form_exists :
    ∀ g : AutE, ∃ q : AutE, InQ8 q ∧ ∃ m : Fin 3, g = q * Cel ^ (m : ℕ) := by decide +kernel

/-- Uniqueness of the normal form. -/
theorem normal_form_unique :
    ∀ q q' : AutE, InQ8 q → InQ8 q' → ∀ m m' : Fin 3,
      q * Cel ^ (m : ℕ) = q' * Cel ^ (m' : ℕ) → q = q' ∧ m = m' := by decide +kernel

/-! ## Target C: the explicit map to Hurwitz quaternions (doubled integer coordinates) -/

abbrev D4 := ℤ × ℤ × ℤ × ℤ

/-- Quaternion product on doubled coordinates, *before* dividing by 2. -/
def qmulZ (x y : D4) : D4 :=
  (x.1 * y.1 - x.2.1 * y.2.1 - x.2.2.1 * y.2.2.1 - x.2.2.2 * y.2.2.2,
   x.1 * y.2.1 + x.2.1 * y.1 + x.2.2.1 * y.2.2.2 - x.2.2.2 * y.2.2.1,
   x.1 * y.2.2.1 - x.2.1 * y.2.2.2 + x.2.2.1 * y.1 + x.2.2.2 * y.2.1,
   x.1 * y.2.2.2 + x.2.1 * y.2.2.1 - x.2.2.1 * y.2.1 + x.2.2.2 * y.1)

/-- Doubled product `2 (xy)` where `x, y` are doubled: `(X*Y)/2` (exact for Hurwitz units). -/
def mulD (x y : D4) : D4 :=
  let r := qmulZ x y
  (r.1 / 2, r.2.1 / 2, r.2.2.1 / 2, r.2.2.2 / 2)

def sc2 (r : D4) : D4 := (2 * r.1, 2 * r.2.1, 2 * r.2.2.1, 2 * r.2.2.2)

/-- Doubled value of the Q8 part (default `0` off Q8, never used). -/
def qMapZ (p : Par F4) : D4 :=
  if p = e then (2, 0, 0, 0)
  else if p = Zp then (-2, 0, 0, 0)
  else if p = Ip then (0, 2, 0, 0)
  else if p = comp Zp Ip then (0, -2, 0, 0)
  else if p = Jp then (0, 0, 2, 0)
  else if p = comp Zp Jp then (0, 0, -2, 0)
  else if p = Kp then (0, 0, 0, 2)
  else if p = comp Zp Kp then (0, 0, 0, -2)
  else (0, 0, 0, 0)

/-- Exponent `m` of `C` in the normal form, read from `u`. -/
def mOf (p : Par F4) : ℕ := if p.u = 1 then 0 else if p.u = hw then 1 else 2

def cinvOf (m : ℕ) : Par F4 := if m = 0 then e else if m = 1 then ⟨hw2, 0, 0⟩ else ⟨hw, 0, 0⟩

/-- Doubled `c^m`, `c = (-1-i-j-k)/2`. -/
def cpowZ (m : ℕ) : D4 := if m = 0 then (2, 0, 0, 0) else if m = 1 then (-1, -1, -1, -1) else (-1, 1, 1, 1)

/-- Doubled coordinates of the image of `g`. -/
def Zc (g : AutE) : D4 :=
  mulD (qMapZ (comp g.1 (cinvOf (mOf g.1)))) (cpowZ (mOf g.1))

/-- The rational quaternion with doubled coordinates `z`. -/
def ofZ (z : D4) : Quaternion ℚ :=
  ⟨(z.1 : ℚ) / 2, (z.2.1 : ℚ) / 2, (z.2.2.1 : ℚ) / 2, (z.2.2.2 : ℚ) / 2⟩

def toHurFun (g : AutE) : Quaternion ℚ := ofZ (Zc g)

theorem Zc_mul : ∀ a b : AutE, qmulZ (Zc a) (Zc b) = sc2 (Zc (a * b)) := by decide +kernel
theorem Zc_one : Zc 1 = (2, 0, 0, 0) := by decide +kernel
theorem Zc_inj : ∀ a b : AutE, Zc a = Zc b → a = b := by decide +kernel
theorem Zc_norm : ∀ a : AutE,
    (Zc a).1 ^ 2 + (Zc a).2.1 ^ 2 + (Zc a).2.2.1 ^ 2 + (Zc a).2.2.2 ^ 2 = 4 := by decide +kernel
theorem Zc_par : ∀ a : AutE,
    ((Zc a).1 % 2 = 0 ∧ (Zc a).2.1 % 2 = 0 ∧ (Zc a).2.2.1 % 2 = 0 ∧ (Zc a).2.2.2 % 2 = 0) ∨
    ((Zc a).1 % 2 = 1 ∧ (Zc a).2.1 % 2 = 1 ∧ (Zc a).2.2.1 % 2 = 1 ∧ (Zc a).2.2.2 % 2 = 1) := by
  decide +kernel

theorem ofZ_mul (x y r : D4) (h : qmulZ x y = sc2 r) : ofZ r = ofZ x * ofZ y := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨y0, y1, y2, y3⟩ := y
  obtain ⟨r0, r1, r2, r3⟩ := r
  simp only [qmulZ, sc2, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have c0 : ((x0 * y0 - x1 * y1 - x2 * y2 - x3 * y3 : ℤ) : ℚ) = ((2 * r0 : ℤ) : ℚ) := by rw [h0]
  have c1 : ((x0 * y1 + x1 * y0 + x2 * y3 - x3 * y2 : ℤ) : ℚ) = ((2 * r1 : ℤ) : ℚ) := by rw [h1]
  have c2 : ((x0 * y2 - x1 * y3 + x2 * y0 + x3 * y1 : ℤ) : ℚ) = ((2 * r2 : ℤ) : ℚ) := by rw [h2]
  have c3 : ((x0 * y3 + x1 * y2 - x2 * y1 + x3 * y0 : ℤ) : ℚ) = ((2 * r3 : ℤ) : ℚ) := by rw [h3]
  push_cast at c0 c1 c2 c3
  ext <;> simp [ofZ] <;> linarith

theorem toHur_mul (a b : AutE) : toHurFun (a * b) = toHurFun a * toHurFun b :=
  ofZ_mul _ _ _ (Zc_mul a b)

theorem one_eq : (1 : Quaternion ℚ) = ⟨1, 0, 0, 0⟩ := by
  first | rfl | (ext <;> simp) | (ext <;> rfl)

theorem toHur_one : toHurFun 1 = 1 := by
  unfold toHurFun; rw [Zc_one, one_eq]
  ext <;> simp [ofZ]

/-- The monoid homomorphism `AutE →* ℍ[ℚ]`. -/
def toHur : AutE →* Quaternion ℚ where
  toFun := toHurFun
  map_one' := toHur_one
  map_mul' := toHur_mul

theorem ofZ_inj (x y : D4) (h : ofZ x = ofZ y) : x = y := by
  obtain ⟨a0, a1, a2, a3⟩ := x
  obtain ⟨b0, b1, b2, b3⟩ := y
  have e0 := congrArg (fun q : Quaternion ℚ => q.re) h
  have e1 := congrArg (fun q : Quaternion ℚ => q.imI) h
  have e2 := congrArg (fun q : Quaternion ℚ => q.imJ) h
  have e3 := congrArg (fun q : Quaternion ℚ => q.imK) h
  simp only [ofZ] at e0 e1 e2 e3
  have f0 : (a0 : ℚ) = b0 := by linarith
  have f1 : (a1 : ℚ) = b1 := by linarith
  have f2 : (a2 : ℚ) = b2 := by linarith
  have f3 : (a3 : ℚ) = b3 := by linarith
  simp only [Prod.mk.injEq]
  exact ⟨by exact_mod_cast f0, by exact_mod_cast f1, by exact_mod_cast f2, by exact_mod_cast f3⟩

theorem toHur_injective : Function.Injective toHur := by
  intro a b h
  exact Zc_inj a b (ofZ_inj _ _ h)

/-- Every image is a Hurwitz point. -/
theorem H_of_par (z0 z1 z2 z3 : ℤ)
    (h : (z0 % 2 = 0 ∧ z1 % 2 = 0 ∧ z2 % 2 = 0 ∧ z3 % 2 = 0) ∨
         (z0 % 2 = 1 ∧ z1 % 2 = 1 ∧ z2 % 2 = 1 ∧ z3 % 2 = 1)) :
    Section71c.H ((z0 : ℚ) / 2) ((z1 : ℚ) / 2) ((z2 : ℚ) / 2) ((z3 : ℚ) / 2) := by
  rcases h with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · left
    refine ⟨z0 / 2, z1 / 2, z2 / 2, z3 / 2, ?_, ?_, ?_, ?_⟩
    · have : z0 = 2 * (z0 / 2) := by omega
      rw [show ((z0 / 2 : ℤ) : ℚ) = (z0 : ℚ) / 2 by
        have := congrArg (fun k : ℤ => (k : ℚ)) this; push_cast at this ⊢; linarith]
    · have : z1 = 2 * (z1 / 2) := by omega
      rw [show ((z1 / 2 : ℤ) : ℚ) = (z1 : ℚ) / 2 by
        have := congrArg (fun k : ℤ => (k : ℚ)) this; push_cast at this ⊢; linarith]
    · have : z2 = 2 * (z2 / 2) := by omega
      rw [show ((z2 / 2 : ℤ) : ℚ) = (z2 : ℚ) / 2 by
        have := congrArg (fun k : ℤ => (k : ℚ)) this; push_cast at this ⊢; linarith]
    · have : z3 = 2 * (z3 / 2) := by omega
      rw [show ((z3 / 2 : ℤ) : ℚ) = (z3 : ℚ) / 2 by
        have := congrArg (fun k : ℤ => (k : ℚ)) this; push_cast at this ⊢; linarith]
  · right
    refine ⟨z0 / 2, z1 / 2, z2 / 2, z3 / 2, ?_, ?_, ?_, ?_⟩
    · have : z0 = 2 * (z0 / 2) + 1 := by omega
      have := congrArg (fun k : ℤ => (k : ℚ)) this; push_cast at this ⊢; linarith
    · have : z1 = 2 * (z1 / 2) + 1 := by omega
      have := congrArg (fun k : ℤ => (k : ℚ)) this; push_cast at this ⊢; linarith
    · have : z2 = 2 * (z2 / 2) + 1 := by omega
      have := congrArg (fun k : ℤ => (k : ℚ)) this; push_cast at this ⊢; linarith
    · have : z3 = 2 * (z3 / 2) + 1 := by omega
      have := congrArg (fun k : ℤ => (k : ℚ)) this; push_cast at this ⊢; linarith

theorem mem_of_Z (z : D4)
    (hp : (z.1 % 2 = 0 ∧ z.2.1 % 2 = 0 ∧ z.2.2.1 % 2 = 0 ∧ z.2.2.2 % 2 = 0) ∨
          (z.1 % 2 = 1 ∧ z.2.1 % 2 = 1 ∧ z.2.2.1 % 2 = 1 ∧ z.2.2.2 % 2 = 1))
    (hn : z.1 ^ 2 + z.2.1 ^ 2 + z.2.2.1 ^ 2 + z.2.2.2 ^ 2 = 4) :
    Section71d.QH (ofZ z) ∧ Quaternion.normSq (ofZ z) = 1 := by
  obtain ⟨z0, z1, z2, z3⟩ := z
  refine ⟨?_, ?_⟩
  · exact H_of_par z0 z1 z2 z3 hp
  · rw [Quaternion.normSq_def']
    have hq : ((z0 : ℚ)) ^ 2 + (z1 : ℚ) ^ 2 + (z2 : ℚ) ^ 2 + (z3 : ℚ) ^ 2 = 4 := by exact_mod_cast hn
    simp only [ofZ]
    linear_combination (1 / 4 : ℚ) * hq

theorem toHur_mem (a : AutE) :
    Section71d.QH (toHur a) ∧ Quaternion.normSq (toHur a) = 1 :=
  mem_of_Z (Zc a) (Zc_par a) (Zc_norm a)

theorem range_toHur :
    Set.range toHur = {x : Quaternion ℚ | Section71d.QH x ∧ Quaternion.normSq x = 1} := by
  have hsub : Set.range toHur ⊆ {x : Quaternion ℚ | Section71d.QH x ∧ Quaternion.normSq x = 1} := by
    rintro _ ⟨a, rfl⟩; exact toHur_mem a
  have hcnt := Section73e.units_QH_count
  have hfin : {x : Quaternion ℚ | Section71d.QH x ∧ Quaternion.normSq x = 1}.Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hcnt]; norm_num)
  have hr : (Set.range toHur).ncard = 24 := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ toHur_injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, card_AutE]
  exact Set.eq_of_subset_of_ncard_le hsub (by rw [hcnt, hr]) hfin

/-- Group homomorphism into the unit group of `ℍ[ℚ]`. -/
def toHurUnits : AutE →* (Quaternion ℚ)ˣ := MonoidHom.toHomUnits toHur

theorem toHurUnits_injective : Function.Injective toHurUnits := by
  intro a b h
  apply toHur_injective
  have := congrArg (fun u : (Quaternion ℚ)ˣ => (u : Quaternion ℚ)) h
  simpa [toHurUnits] using this

/-- **Explicit multiplicative equivalence** `AutE ≃* (image in the unit group of ℍ[ℚ])`. -/
noncomputable def hurEquiv : AutE ≃* toHurUnits.range :=
  MonoidHom.ofInjective toHurUnits_injective

/-- The image consists exactly of the Hurwitz units. -/
theorem hurEquiv_image (x : Quaternion ℚ) :
    (∃ a : AutE, toHur a = x) ↔ (Section71d.QH x ∧ Quaternion.normSq x = 1) := by
  have := range_toHur
  constructor
  · rintro ⟨a, rfl⟩; exact toHur_mem a
  · intro hx; have : x ∈ Set.range toHur := by rw [range_toHur]; exact hx
    exact this

/-! ## The images of the named elements -/

private def qi : Quaternion ℚ := ⟨0, 1, 0, 0⟩
private def qj : Quaternion ℚ := ⟨0, 0, 1, 0⟩
private def qk : Quaternion ℚ := ⟨0, 0, 0, 1⟩
/-- `c = (-1 - i - j - k)/2`. -/
def cHur : Quaternion ℚ := ⟨-1 / 2, -1 / 2, -1 / 2, -1 / 2⟩

theorem Zc_named :
    Zc Zel = (-2, 0, 0, 0) ∧ Zc Iel = (0, 2, 0, 0) ∧ Zc Jel = (0, 0, 2, 0) ∧
    Zc Kel = (0, 0, 0, 2) ∧ Zc Cel = (-1, -1, -1, -1) := by decide +kernel

theorem toHur_named :
    toHur Zel = ⟨-1, 0, 0, 0⟩ ∧ toHur Iel = qi ∧ toHur Jel = qj ∧ toHur Kel = qk ∧ toHur Cel = cHur := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Zc_named
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show ofZ (Zc Zel) = ⟨-1, 0, 0, 0⟩
    rw [h1]; ext <;> simp [ofZ]
  · show ofZ (Zc Iel) = qi
    rw [h2]; ext <;> simp [ofZ, qi]
  · show ofZ (Zc Jel) = qj
    rw [h3]; ext <;> simp [ofZ, qj]
  · show ofZ (Zc Kel) = qk
    rw [h4]; ext <;> simp [ofZ, qk]
  · show ofZ (Zc Cel) = cHur
    rw [h5]; ext <;> simp [ofZ, cHur]

theorem cHur_normSq : Quaternion.normSq cHur = 1 := by
  rw [Quaternion.normSq_def']; simp [cHur]; norm_num

theorem cHur_cube : cHur * cHur * cHur = 1 := by
  rw [one_eq]
  ext <;> simp [cHur] <;> norm_num

theorem cHur_conj :
    cHur * qi = qj * cHur ∧ cHur * qj = qk * cHur ∧ cHur * qk = qi * cHur := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext <;> simp [cHur, qi, qj, qk] <;> norm_num)

theorem cHur_QH : Section71d.QH cHur := by
  show Section71c.H (-1 / 2) (-1 / 2) (-1 / 2) (-1 / 2)
  right
  exact ⟨-1, -1, -1, -1, by norm_num, by norm_num, by norm_num, by norm_num⟩

end DeuringHurwitz

#print axioms DeuringHurwitz.q8_squares
#print axioms DeuringHurwitz.q8_products
#print axioms DeuringHurwitz.q8_anticomm
#print axioms DeuringHurwitz.Z_central
#print axioms DeuringHurwitz.Z_order
#print axioms DeuringHurwitz.C_order
#print axioms DeuringHurwitz.C_conj
#print axioms DeuringHurwitz.card_Q8
#print axioms DeuringHurwitz.Q8_conj
#print axioms DeuringHurwitz.Q8_mul
#print axioms DeuringHurwitz.normal_form_exists
#print axioms DeuringHurwitz.normal_form_unique
#print axioms DeuringHurwitz.Zc_mul
#print axioms DeuringHurwitz.Zc_one
#print axioms DeuringHurwitz.Zc_inj
#print axioms DeuringHurwitz.Zc_norm
#print axioms DeuringHurwitz.Zc_par
#print axioms DeuringHurwitz.ofZ_mul
#print axioms DeuringHurwitz.toHur_mul
#print axioms DeuringHurwitz.toHur_injective
#print axioms DeuringHurwitz.H_of_par
#print axioms DeuringHurwitz.toHur_mem
#print axioms DeuringHurwitz.range_toHur
#print axioms DeuringHurwitz.toHurUnits_injective
#print axioms DeuringHurwitz.hurEquiv
#print axioms DeuringHurwitz.hurEquiv_image
#print axioms DeuringHurwitz.Zc_named
#print axioms DeuringHurwitz.toHur_named
#print axioms DeuringHurwitz.cHur_normSq
#print axioms DeuringHurwitz.cHur_cube
#print axioms DeuringHurwitz.cHur_conj
#print axioms DeuringHurwitz.cHur_QH
