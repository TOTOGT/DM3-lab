import Mathlib
import HurwitzDisc
open Finset

noncomputable section

section
variable (p : ℕ) [NeZero p]

/-- modulus `N = 2p²` -/
abbrev Nmod : ℕ := 2 * p ^ 2

instance : NeZero (Nmod p) := ⟨by simp [Nmod]; exact NeZero.ne p⟩

/-- reduction `ℤ⁴ → (ℤ/N)⁴` -/
def redN : (Fin 4 → ℤ) →+ (Fin 4 → ZMod (Nmod p)) :=
  (Int.castAddHom (ZMod (Nmod p))).compLeft (Fin 4)

lemma redN_surj : Function.Surjective (redN p) := by
  intro y
  choose x hx using fun i => ZMod.intCast_surjective (y i)
  exact ⟨x, funext fun i => by simp [redN, hx i]⟩

lemma redN_ker_index : (redN p).ker.index = (Nmod p) ^ 4 := by
  rw [AddSubgroup.index_ker]
  have : (redN p).range = ⊤ := AddMonoidHom.range_eq_top.mpr (redN_surj p)
  rw [this, Nat.card_congr (AddSubgroup.topEquiv.toEquiv)]
  simp [Nat.card_eq_fintype_card, ZMod.card]


omit [NeZero p] in
/-- parity of the coordinate sum, as a homomorphism to `ℤ/2` -/
def parHom : (Fin 4 → ℤ) →+ ZMod 2 where
  toFun m := ((∑ i, m i : ℤ) : ZMod 2)
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

omit [NeZero p] in
lemma Sh_eq_ker : Sh = parHom.ker := by
  ext m
  simp only [AddMonoidHom.mem_ker, parHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  show Even (∑ i, m i) ↔ _
  rw [even_iff_two_dvd]; simp

omit [NeZero p] in
lemma Sh_index : Sh.index = 2 := by
  rw [Sh_eq_ker, AddSubgroup.index_ker]
  have hs : Function.Surjective parHom := by
    intro y
    refine ⟨fun i => if i = 0 then (y.val : ℤ) else 0, ?_⟩
    simp [parHom, Fin.sum_univ_four]
  have : parHom.range = ⊤ := AddMonoidHom.range_eq_top.mpr hs
  rw [this, Nat.card_congr (AddSubgroup.topEquiv.toEquiv)]
  simp [Nat.card_eq_fintype_card]


/-- the order-two element `(p²,p²,p²,p²) ∈ (ℤ/2p²)⁴` -/
def hbar : Fin 4 → ZMod (Nmod p) := fun _ => ((p ^ 2 : ℕ) : ZMod (Nmod p))

lemma hbar_ne : hbar p ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp only [hbar, Pi.zero_apply] at h0
  rw [ZMod.natCast_eq_zero_iff] at h0
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have h3 : 2 * p ^ 2 ≤ p ^ 2 := Nat.le_of_dvd (by positivity) h0
  have : 0 < p ^ 2 := by positivity
  omega

lemma hbar_two : (2 : ℕ) • hbar p = 0 := by
  funext i
  simp only [hbar, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
  have h := ZMod.natCast_self (Nmod p)
  push_cast [Nmod] at h ⊢
  exact h

lemma hbar_order : addOrderOf (hbar p) = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact addOrderOf_eq_prime (hbar_two p) (hbar_ne p)

lemma Lam_eq_comap : Lam p = (AddSubgroup.zmultiples (hbar p)).comap (redN p) := by
  ext k
  simp only [AddSubgroup.mem_comap, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, e, h⟩
    refine ⟨e, funext fun i => ?_⟩
    simp only [hbar, redN, AddMonoidHom.compLeft_apply, Function.comp, Int.coe_castAddHom,
      Pi.smul_apply, zsmul_eq_mul, h i]
    have : (((p : ℤ) ^ 2 * (2 * n i + e) : ℤ) : ZMod (Nmod p)) =
        ((Nmod p : ℕ) : ZMod (Nmod p)) * (n i : ZMod (Nmod p)) + (e : ZMod (Nmod p)) * ((p ^ 2 : ℕ) : ZMod (Nmod p)) := by
      push_cast [Nmod]; ring
    rw [this, ZMod.natCast_self, zero_mul, zero_add]
  · rintro ⟨z, hz⟩
    have hi : ∀ i, ∃ t : ℤ, k i = (p : ℤ) ^ 2 * (2 * t + z) := by
      intro i
      have h1 := congrFun hz i
      simp only [hbar, redN, AddMonoidHom.compLeft_apply, Function.comp, Int.coe_castAddHom,
        Pi.smul_apply, zsmul_eq_mul] at h1
      have h2 : ((k i - z * (p : ℤ) ^ 2 : ℤ) : ZMod (Nmod p)) = 0 := by
        push_cast; push_cast at h1; rw [← h1]; ring
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
      obtain ⟨t, ht⟩ := h2
      exact ⟨t, by simp [Nmod] at ht; linarith⟩
    choose t ht using hi
    exact ⟨t, z, ht⟩

lemma Lam_index : (Lam p).index = (Nmod p) ^ 4 / 2 := by
  rw [Lam_eq_comap, AddSubgroup.index_comap_of_surjective _ (redN_surj p)]
  have h1 := AddSubgroup.card_mul_index (AddSubgroup.zmultiples (hbar p))
  rw [Nat.card_zmultiples, hbar_order, Nat.card_eq_fintype_card] at h1
  simp [ZMod.card] at h1
  omega


/-- **Cardinality: `|Sh / Lam p| = |O#/p²O| = 4p⁸`.** -/
theorem card_D : Nat.card (Sh ⧸ (Lam p).addSubgroupOf Sh) = 4 * p ^ 8 := by
  have h := AddSubgroup.relIndex_mul_index (Lam_le_Sh p)
  rw [Lam_index, Sh_index] at h
  have hN : (Nmod p) ^ 4 = 16 * p ^ 8 := by simp [Nmod]; ring
  rw [hN] at h
  have : (Lam p).relIndex Sh = 4 * p ^ 8 := by omega
  rw [← this]; rfl

end
#print axioms card_D
#print axioms Lam_index
#print axioms Sh_index
