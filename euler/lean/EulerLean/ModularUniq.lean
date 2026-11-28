/-
  ModularUniq.lean  --  Worker 3 draft.  *** UNTESTED: no Lean toolchain in this session. ***
  Written against Mathlib v4.32.0 sources read (not compiled):
    Mathlib/NumberTheory/ModularForms/LevelOne/Basic.lean
      lemma levelOne_weight_zero_const [ModularFormClass F 𝒮ℒ 0] (f : F) :
            ∃ c, ⇑f = Function.const _ c
    Mathlib/NumberTheory/ModularForms/Basic.lean  (ModularForm = SlashInvariantForm + MDiff + bounded at cusps)

  WHAT THIS FILE PROVES (if it compiles): two level-1 weight-0 *holomorphic, cusp-bounded* modular
  forms differ by a constant, and equal principal part at ∞ (value at ∞) forces equality.
  This is only the algebraic uniqueness step.

  WHAT IT DOES NOT PROVE (missing infrastructure, not defined here on purpose):
    (a) Klein's j / E₄³/Δ as a Mathlib object -- not found in v4.32.0 (E₄, E₆, η present; no j).
    (b) Weakly holomorphic level-1 forms (poles at the cusp). Mathlib's `ModularForm` requires
        boundedness at cusps, so f = q⁻¹ + O(q) is NOT a `ModularForm`.  The standard reduction
        (f − (j−744) is bounded at ∞, hence constant) needs j·Δ = E₄³ and a pole-order calculus
        for q-expansions of meromorphic-at-∞ functions: absent.
    (c) THE RESEARCH OBLIGATION: deriving modularity of the replicable function from the
        replication identities (Borcherds denominator identity).  OPEN.  Nothing here assumes
        c(1) = 196884, and nothing here derives it.
-/
import Mathlib

open UpperHalfPlane ModularGroup SlashInvariantForm ModularForm Complex
  CongruenceSubgroup Real Function SlashInvariantFormClass ModularFormClass Periodic MatrixGroups

namespace ModularUniq

/-- Difference of two level-1 weight-0 modular forms is constant. -/
theorem sub_const {F : Type*} [FunLike F UpperHalfPlane ℂ] [ModularFormClass F 𝒮ℒ 0]
    (f g : F) : ∃ c : ℂ, ∀ z, f z - g z = c := by
  obtain ⟨a, ha⟩ := ModularFormClass.levelOne_weight_zero_const f
  obtain ⟨b, hb⟩ := ModularFormClass.levelOne_weight_zero_const g
  refine ⟨a - b, fun z => ?_⟩
  have h1 : f z = a := by simpa using congrFun ha z
  have h2 : g z = b := by simpa using congrFun hb z
  rw [h1, h2]

/-- If two such forms agree at a single point they are equal.
    (Hypothesis-level stand-in for "same principal part ⇒ equal": the constant is pinned by one value.) -/
theorem eq_of_eq_at {F : Type*} [FunLike F UpperHalfPlane ℂ] [ModularFormClass F 𝒮ℒ 0]
    (f g : F) (z₀ : UpperHalfPlane) (h : f z₀ = g z₀) : ∀ z, f z = g z := by
  obtain ⟨c, hc⟩ := sub_const f g
  have : c = 0 := by have := hc z₀; rw [h] at this; simpa using this.symm
  intro z; have := hc z; rw [‹c = 0›] at this; exact sub_eq_zero.mp this

/-
  OPEN (statement shape only, not provable with current Mathlib; deliberately not stated as a
  definition-trivialised theorem):

    -- needs: j : UpperHalfPlane → ℂ (level-1, weakly holomorphic), j = q⁻¹ + 744 + 196884 q + …
    -- theorem replicable_is_j (f : ℍ → ℂ) (hrep : <Borcherds replication identities for f's coefficients>)
    --     : f = j - 744
    -- Step 1 (OPEN, research): hrep ⇒ f is SL₂(ℤ)-invariant.
    -- Step 2 (needs (b) above): invariant + principal part q⁻¹ ⇒ f − (j−744) ∈ ModularForm 𝒮ℒ 0 ⇒ const (= `sub_const`) ⇒ 0.
-/

end ModularUniq

#print axioms ModularUniq.sub_const
#print axioms ModularUniq.eq_of_eq_at
