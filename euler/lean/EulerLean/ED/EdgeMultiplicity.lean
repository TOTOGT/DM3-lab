import UnitEndpointOrbits

/-!
# EdgeMultiplicity.lean   (UNTESTED: not compiled anywhere; CI is the only compiler)

Finite algebra only.  No use of `RPEigen`; no spectral or geometric input.

## Hand derivation
Fix p, a splitting (xs,ys), l with p ∤ l (so l ≠ 0), and g h : PGL₂(F_p).
(a) By `EdgeUnitOrbits.residual_iff` and `rho_eq_one_iff` (ker ρ = {1, negOne}), for exact endpoints a b :
      residualSetoid.r a b  ↔  b = a ∨ b = -a          (qv negOne = -1).
(b) a ↦ -a preserves NEnd: `leftAct` with u = negOne gives -a ∈ Hn l and rhoT(-a) = ρ(negOne)·rhoT a = rhoT a.
(c) -a ≠ a, since normSq a = l ≠ 0 forces a ≠ 0 (and char 0).
(d) So every residual class has exactly the two elements {a, -a};  Nat.card NEnd = 2 · #classes.
(e) `orbitEquiv`: #classes (exact, residual) = #classes (coset endpoints, all 24 units).
Hence   #(NCos / HurU) * 2 = #NEnd = Nmat,   i.e.  #(NCos / HurU) = Tmat i j  (the matrix coefficient of T_l).
The geometric reading "edge multiplicity = unit orbit of coset endpoints" then equals the Hecke coefficient as a number.
(No freeness of the full 24-element unit action is needed: it is carried by orbitEquiv and ker ρ = {±1}.)

## Not established
No identification of Y_p with supersingular curves, nothing about eigenvalues / RPEigen / Ramanujan bounds.

## Mathlib names NOT checked (no toolchain)
Nat.card_eq_two_iff, Nat.card_sigma, Equiv.sigmaFiberEquiv, Set.Finite.subtype, Fintype.ofFinite,
Quotient.exact/Quotient.sound usage, `Nat.card_congr`.  Expect to repair against the compiler.
-/

namespace EdgeMultiplicity

open SectionA3a2 SectionA3a3 EdgeCount EdgeUnitOrbits

variable (p : ℕ) [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
  (xs ys : ZMod p) (hxy : xs ^ 2 + ys ^ 2 = -1)
  (l : ℕ) (hpl : ¬ p ∣ l) (g h : SectionA2.PGL2 p)

theorem qv_negOne : qv negOne = (-1 : Quaternion ℚ) := by
  simp [qv, negOne]

include hpl in
/-- negation on exact endpoints -/
def negEnd (a : NEnd p xs ys l g h) : NEnd p xs ys l g h :=
  ⟨qv negOne * a.val, by
    have hact := leftAct p h2 xs ys hxy negOne l hpl a.property.1
    refine ⟨hact.1, ?_⟩
    rw [hact.2, (rho_eq_one_iff p h2 xs ys hxy negOne).mpr (Or.inr rfl), one_mul]
    exact a.property.2⟩

include hpl in
theorem negEnd_val (a : NEnd p xs ys l g h) :
    (negEnd p h2 xs ys hxy l hpl g h a).val = -a.val := by
  simp [negEnd, qv_negOne]

include hpl in
theorem negEnd_ne (a : NEnd p xs ys l g h) : negEnd p h2 xs ys hxy l hpl g h a ≠ a := by
  intro heq
  have hv := congrArg Subtype.val heq
  rw [negEnd_val] at hv
  have h0 : a.val = 0 := by
    have e0 := congrArg Quaternion.re hv
    have e1 := congrArg Quaternion.imI hv
    have e2 := congrArg Quaternion.imJ hv
    have e3 := congrArg Quaternion.imK hv
    simp only [Quaternion.neg_re, Quaternion.neg_imI, Quaternion.neg_imJ, Quaternion.neg_imK] at e0 e1 e2 e3
    ext <;> simp <;> linarith
  have hn := a.property.1.2
  rw [h0, map_zero] at hn
  have hl : (l : ℚ) ≠ 0 := by
    have : l ≠ 0 := fun h0' => hpl (h0' ▸ dvd_zero p)
    exact_mod_cast this
  exact hl hn.symm

include hpl in
theorem residual_iff_neg (a b : NEnd p xs ys l g h) :
    (residualSetoid p xs ys l g h).r a b ↔ b = a ∨ b = negEnd p h2 xs ys hxy l hpl g h a := by
  rw [residual_iff p h2 xs ys hxy l hpl g h a b]
  constructor
  · rintro ⟨u, hu, hb⟩
    rcases (rho_eq_one_iff p h2 xs ys hxy u).mp hu with rfl | rfl
    · left; apply Subtype.ext; simpa [qv] using hb.symm
    · right; apply Subtype.ext; rw [negEnd_val, ← hb, qv_negOne]; simp
  · rintro (rfl | rfl)
    · exact ⟨1, map_one _, by simp [qv]⟩
    · exact ⟨negOne, (rho_eq_one_iff p h2 xs ys hxy negOne).mpr (Or.inr rfl),
        by rw [negEnd_val, qv_negOne]; simp⟩

instance finite_NEnd : Finite (NEnd p xs ys l g h) := by
  haveI : Finite (Section75a.Hn l) := (Section77a.Hn_finite l).to_subtype
  exact Finite.of_injective
    (fun a : NEnd p xs ys l g h => (⟨a.val, a.property.1⟩ : Section75a.Hn l))
    (fun a b e => Subtype.ext (congrArg Subtype.val e))

include hpl in
/-- Each residual class has exactly two elements, so #NEnd = 2 · #classes. -/
theorem card_end_eq_two_mul_classes :
    Nat.card (NEnd p xs ys l g h) =
      2 * Nat.card (Quotient (residualSetoid p xs ys l g h)) := by
  classical
  haveI : Fintype (Quotient (residualSetoid p xs ys l g h)) := Fintype.ofFinite _
  have hfib : ∀ q : Quotient (residualSetoid p xs ys l g h),
      Nat.card {a : NEnd p xs ys l g h // Quotient.mk _ a = q} = 2 := by
    intro q
    induction q using Quotient.inductionOn with
    | h a =>
      rw [Nat.card_eq_two_iff]
      refine ⟨⟨a, rfl⟩, ⟨negEnd p h2 xs ys hxy l hpl g h a, ?_⟩, ?_, ?_⟩
      · exact Quotient.sound ((residual_iff_neg p h2 xs ys hxy l hpl g h a _).mpr (Or.inr rfl)) |>.symm
      · intro e; exact negEnd_ne p h2 xs ys hxy l hpl g h a (congrArg Subtype.val e).symm
      · ext ⟨b, hb⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        have hr := (residual_iff_neg p h2 xs ys hxy l hpl g h a b).mp (Quotient.exact hb).symm
        rcases hr with rfl | rfl
        · left; rfl
        · right; rfl
  calc Nat.card (NEnd p xs ys l g h)
      = Nat.card (Σ q : Quotient (residualSetoid p xs ys l g h),
          {a : NEnd p xs ys l g h // Quotient.mk _ a = q}) :=
        Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (residualSetoid p xs ys l g h))).symm
    _ = ∑ q : Quotient (residualSetoid p xs ys l g h),
          Nat.card {a : NEnd p xs ys l g h // Quotient.mk _ a = q} := Nat.card_sigma
    _ = 2 * Nat.card (Quotient (residualSetoid p xs ys l g h)) := by
        simp [hfib, Finset.sum_const, Nat.card_eq_fintype_card, mul_comm]

include hpl in
/-- EDGE MULTIPLICITY: (number of Hurwitz-unit orbits of coset endpoints) * 2 = #NEnd. -/
theorem card_cosetOrbits_mul_two :
    Nat.card (Quotient (cosetSetoid p h2 xs ys hxy l g h)) * 2 =
      Nat.card (NEnd p xs ys l g h) := by
  rw [card_end_eq_two_mul_classes p h2 xs ys hxy l hpl g h,
    ← Nat.card_congr (orbitEquiv p h2 xs ys hxy l hpl g h)]
  ring

end EdgeMultiplicity

namespace EdgeCount
variable (p : ℕ) [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (xs ys : ZMod p) (hxy : xs ^ 2 + ys ^ 2 = -1)

/-- The matrix coefficient Tmat i j equals the number of unit orbits of coset endpoints. -/
theorem Tmat_eq_cosetOrbits (l : ℕ) (hpl : ¬ p ∣ l) (i j : Y p h2 xs ys hxy) :
    Tmat p h2 xs ys hxy l i j =
      (Nat.card (Quotient (EdgeUnitOrbits.cosetSetoid p h2 xs ys hxy l
        (rep p h2 xs ys hxy i) (rep p h2 xs ys hxy j))) : ℚ) := by
  have h := EdgeMultiplicity.card_cosetOrbits_mul_two p h2 xs ys hxy l hpl
    (rep p h2 xs ys hxy i) (rep p h2 xs ys hxy j)
  unfold Tmat Nmat
  rw [← h]
  push_cast
  ring
end EdgeCount

#print axioms EdgeMultiplicity.negEnd_ne
#print axioms EdgeMultiplicity.residual_iff_neg
#print axioms EdgeMultiplicity.card_end_eq_two_mul_classes
#print axioms EdgeMultiplicity.card_cosetOrbits_mul_two
#print axioms EdgeCount.Tmat_eq_cosetOrbits
