import Stage73d

/-!
# HurwitzClassNumber.lean   (UNTESTED: not compiled anywhere; CI is the only compiler)

Elementary class-number-one statements for the Hurwitz order H, built on the kernel-checked
Stage71/73 chain (`Section71.cover`, `Section71d.hurwitz_euclid`, `Section73a.hurwitz_euclid_right`,
`Section73d.min_gen`).  Finite algebra only.  This file does NOT prove the adelic identification
(3.5) of Howe-Huffman-Kohlmeyer-Kruer (hexagon:2611.00370v1), Jacquet-Langlands, Ramanujan-Petersson,
or `EDc4.RPEigen`.

## What was already in Lean before this file
* Module A (covering, strict form): `Section71.cover`: N(x - q) < 1.
* Module B (division): `Section71d.hurwitz_euclid` (a - q b) and `Section73a.hurwitz_euclid_right` (a - b q).
* Module C, right ideals: `Section73d.min_gen`.

## New here
* `cover_half`        : the sharp covering bound N(x - q) ≤ 1/2 (Module A as stated in Dossier 008).
  Hand proof: with e_i = x_i - round x_i, |e_i| ≤ 1/2, the nearest point of (Z+1/2)^4 is at squared
  distance Σ (1/2 - |e_i|)^2, and e^2 + (1/2 - |e|)^2 ≤ 1/4 coordinatewise, so A + B ≤ 1, min ≤ 1/2.
* `LIdeal`, `left_min_gen` : nonzero integral LEFT ideals are principal, I ⊆ H g.  Proof: star maps a
  left ideal to a right ideal (`star (x y) = star y * star x`), apply `min_gen`, conjugate back.
* `FracRIdeal`, `frac_right_principal` : a nonzero fractional right ideal (closed under subtraction and
  right multiplication by H, with c I ⊆ H for some rational c ≠ 0) equals g H for some g ≠ 0.
  Proof: c I is an integral right ideal; `min_gen` gives a generator c g with g ∈ I; cancel c.

## The class set
`frac_right_principal` says: the set of nonzero fractional right H-ideals in B = (-1,-1)_Q, modulo left
multiplication by B^×, has exactly one element (every such I equals g H = g · H with g ∈ B^×).  This is
the "right class number one" used in the paper's (3.5).  The passage from ideals to the finite adelic
double quotient B^× \ B̂^× / Ĥ^× (local-global correspondence of lattices) is NOT formalized here.

## Mathlib names NOT checked (no toolchain): star_mul, star_sub, star_star, star_eq_zero,
abs_sub_round, Fin.sum_univ_four, Quaternion.coe_mul, mul_left_cancel₀ in a DivisionRing, and the
coercion ℚ → Quaternion ℚ.  Expect to repair against the compiler.
-/

namespace HurwitzClassNumber

open Section71d Section73d

/-! ## Module A: the sharp covering bound -/

/-- one coordinate: the integer and half-integer errors satisfy e² + e'² ≤ 1/4 -/
theorem coord_half (x : ℚ) :
    ∃ h : ℤ, (x - (round x : ℚ)) ^ 2 + (x - ((h : ℚ) + 1 / 2)) ^ 2 ≤ 1 / 4 := by
  have he := abs_le.1 (abs_sub_round x)
  by_cases h0 : 0 ≤ x - (round x : ℚ)
  · refine ⟨round x, ?_⟩
    have hm := mul_nonneg h0 (by linarith [he.2] : (0 : ℚ) ≤ 1 / 2 - (x - (round x : ℚ)))
    nlinarith [he.1, he.2, hm]
  · refine ⟨round x - 1, ?_⟩
    push_cast
    push_neg at h0
    have hm := mul_nonneg (by linarith : (0 : ℚ) ≤ -(x - (round x : ℚ)))
      (by linarith [he.1] : (0 : ℚ) ≤ x - (round x : ℚ) + 1 / 2)
    nlinarith [he.1, he.2, hm]

/-- Module A (sharp form): every rational point of Q^4 is within squared distance 1/2 of the Hurwitz lattice. -/
theorem cover_half (x : Fin 4 → ℚ) :
    ∃ q : Fin 4 → ℚ, Section71.IsHur q ∧ ∑ i, (x i - q i) ^ 2 ≤ 1 / 2 := by
  choose h hh using fun i => coord_half (x i)
  have hsum : (∑ i, (x i - (round (x i) : ℚ)) ^ 2) + (∑ i, (x i - ((h i : ℚ) + 1 / 2)) ^ 2) ≤ 1 := by
    simp only [Fin.sum_univ_four]
    linarith [hh 0, hh 1, hh 2, hh 3]
  by_cases hA : (∑ i, (x i - (round (x i) : ℚ)) ^ 2) ≤ 1 / 2
  · exact ⟨fun i => (round (x i) : ℚ), Or.inl (fun i => ⟨round (x i), rfl⟩), hA⟩
  · refine ⟨fun i => (h i : ℚ) + 1 / 2, Or.inr (fun i => ⟨h i, rfl⟩), ?_⟩
    push_neg at hA
    linarith

/-! ## Module C, left side -/

/-- an integral left ideal of H: Hurwitz elements, closed under subtraction and LEFT multiplication by H -/
structure LIdeal (I : Set (Quaternion ℚ)) : Prop where
  all_H : ∀ x ∈ I, QH x
  sub_mem : ∀ x ∈ I, ∀ y ∈ I, x - y ∈ I
  mul_mem : ∀ x ∈ I, ∀ y, QH y → y * x ∈ I

/-- the conjugate of a left ideal is a right ideal -/
theorem star_RIdeal (I : Set (Quaternion ℚ)) (hI : LIdeal I) :
    RIdeal {z : Quaternion ℚ | star z ∈ I} where
  all_H := fun z hz => by
    have h := Section73a.QH_star (hI.all_H _ hz)
    rwa [star_star] at h
  sub_mem := fun z hz w hw => by
    show star (z - w) ∈ I
    rw [star_sub]
    exact hI.sub_mem _ hz _ hw
  mul_mem := fun z hz y hy => by
    show star (z * y) ∈ I
    rw [star_mul]
    exact hI.mul_mem _ hz _ (Section73a.QH_star hy)

/-- Module C (left): every nonzero integral left ideal is principal, I = H g. -/
theorem left_min_gen (I : Set (Quaternion ℚ)) (hI : LIdeal I) (hne : ∃ x ∈ I, x ≠ 0) :
    ∃ g ∈ I, g ≠ 0 ∧ ∀ x ∈ I, ∃ y, QH y ∧ x = y * g := by
  have hJ := star_RIdeal I hI
  have hneJ : ∃ z ∈ {z : Quaternion ℚ | star z ∈ I}, z ≠ 0 := by
    obtain ⟨x, hx, hx0⟩ := hne
    refine ⟨star x, ?_, ?_⟩
    · show star (star x) ∈ I
      rwa [star_star]
    · intro h
      apply hx0
      have := congrArg star h
      rwa [star_star, star_zero] at this
  obtain ⟨g', hg', hg'0, hgen⟩ := min_gen _ hJ hneJ
  refine ⟨star g', hg', ?_, ?_⟩
  · intro h
    apply hg'0
    have := congrArg star h
    rwa [star_star, star_zero] at this
  · intro x hx
    have hxJ : star x ∈ {z : Quaternion ℚ | star z ∈ I} := by
      show star (star x) ∈ I
      rwa [star_star]
    obtain ⟨y, hy, hxy⟩ := hgen _ hxJ
    refine ⟨star y, Section73a.QH_star hy, ?_⟩
    have := congrArg star hxy
    rwa [star_star, star_mul] at this

/-! ## Module D: fractional right ideals -/

/-- a fractional right ideal of H: closed under subtraction and right multiplication by H, and
`c • I ⊆ H` for some rational `c ≠ 0` (written as left multiplication by the central scalar `(c : ℍ[ℚ])`). -/
structure FracRIdeal (I : Set (Quaternion ℚ)) : Prop where
  sub_mem : ∀ x ∈ I, ∀ y ∈ I, x - y ∈ I
  mul_mem : ∀ x ∈ I, ∀ y, QH y → x * y ∈ I
  denom : ∃ c : ℚ, c ≠ 0 ∧ ∀ x ∈ I, QH ((c : Quaternion ℚ) * x)

/-- Module D: every nonzero fractional right ideal of the Hurwitz order is principal: I = g H. -/
theorem frac_right_principal (I : Set (Quaternion ℚ)) (hI : FracRIdeal I) (hne : ∃ x ∈ I, x ≠ 0) :
    ∃ g ∈ I, g ≠ 0 ∧ I = {x | ∃ y, QH y ∧ x = g * y} := by
  obtain ⟨c, hc, hcI⟩ := hI.denom
  have hc' : (c : Quaternion ℚ) ≠ 0 := by
    intro h
    apply hc
    have h1 := congrArg (fun q : Quaternion ℚ => q.re) h
    first
    | exact h1
    | (simp at h1; exact h1.trans rfl)
    | simpa using h1
    | (simp at h1; exact h1)
  let J : Set (Quaternion ℚ) := {z | ∃ x ∈ I, z = (c : Quaternion ℚ) * x}
  have hJ : RIdeal J :=
    { all_H := fun z hz => by
        obtain ⟨x, hx, rfl⟩ := hz
        exact hcI x hx
      sub_mem := fun z hz w hw => by
        obtain ⟨x, hx, rfl⟩ := hz
        obtain ⟨u, hu, rfl⟩ := hw
        exact ⟨x - u, hI.sub_mem x hx u hu, by rw [mul_sub]⟩
      mul_mem := fun z hz y hy => by
        obtain ⟨x, hx, rfl⟩ := hz
        exact ⟨x * y, hI.mul_mem x hx y hy, by rw [mul_assoc]⟩ }
  have hneJ : ∃ z ∈ J, z ≠ 0 := by
    obtain ⟨x, hx, hx0⟩ := hne
    exact ⟨(c : Quaternion ℚ) * x, ⟨x, hx, rfl⟩, mul_ne_zero hc' hx0⟩
  obtain ⟨g', hg', hg'0, hgen⟩ := min_gen J hJ hneJ
  obtain ⟨g, hg, rfl⟩ := hg'
  have hg0 : g ≠ 0 := by
    intro h
    apply hg'0
    rw [h, mul_zero]
  refine ⟨g, hg, hg0, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := hgen _ ⟨x, hx, rfl⟩
    refine ⟨y, hy, ?_⟩
    apply mul_left_cancel₀ hc'
    rw [hxy, mul_assoc]
  · rintro ⟨y, hy, rfl⟩
    exact hI.mul_mem g hg y hy

end HurwitzClassNumber

#print axioms HurwitzClassNumber.coord_half
#print axioms HurwitzClassNumber.cover_half
#print axioms HurwitzClassNumber.star_RIdeal
#print axioms HurwitzClassNumber.left_min_gen
#print axioms HurwitzClassNumber.frac_right_principal
