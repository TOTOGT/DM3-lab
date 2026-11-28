import RPAlgebra
import EDc4

/-!
# RPBridge.lean   (UNTESTED: never compiled; CI is the only compiler)

CONDITIONAL Frobenius-to-Hecke bridge.  This file does NOT prove `EDc4.RPEigen`, the Frobenius-Hecke
correspondence (Eichler-Shimura / Jacquet-Langlands / Igusa) or purity (Weil RH).  Those stay explicit
HYPOTHESES (`HypOn QFrob`, `HypOn QOne`, `HypOn QRoot`).  What is proved is finite algebra: each such hypothesis is
EQUIVALENT to `EDc4.RPEigen`, so the open content is exactly the one `RPEigen` already isolates.

## What `EDc4.RPEigen` says (read from EDc4.lean)
For all p prime, p%4=3, 3<p, (2:ZMod p)≠0, splittings (xs,ys), prime l with l%4=3 and `Adm p l`
(odd, p∤l), every REAL μ and every f≠0 in EY p with ⟨1,f⟩=0, ⟨χ,f⟩=0 and `Tl l f = μ f`:  |μ| ≤ 2√l.
Operator: the UNNORMALISED Hecke operator Tl (eigenvalue σ(l)=l+1 on constants), ℓ = l the prime itself
(a natural number cast to ℝ), no extra level parameter beyond p.  It is eigenvalue-wise, so no operator-norm
or subspace-restriction algebra is needed for the lift; `EDc4.hprime204_of_rpeigen` already does that part.

## Hand derivation
Let l prime (so l>0), μ real.
(A) Frobenius data ⇒ bound.  μ=α+β, αβ=l, ‖α‖=√l.  Then α²−μα+l = α²−(α+β)α+αβ = 0, so α is a root of
    z²−μz+l with ‖α‖=√l; `RPAlgebra.abs_le_of_char_root` gives |μ|≤2√l.  (‖β‖=√l is then automatic.)
(B) bound ⇒ Frobenius data (so the Frobenius hypothesis is not stronger than RPEigen).  |μ|≤2√l ⇒ d:=l−μ²/4≥0.
    s:=√d.  α=μ/2+i s, β=μ/2−i s.  α+β=μ; αβ=μ²/4+s²=l; ‖α‖²=μ²/4+s²=l=‖β‖².
(C) bound ⇔ every root of z²−μz+l has norm √l: `RPAlgebra.rp_iff` (casts ((l:ℝ):ℂ)=(l:ℂ)).
(D) Why the complement of span{1,χ} is needed: on constants μ=l+1, (l+1)²−4l=(l−1)²>0, so for l>1 the bound
    |μ|≤2√l FAILS; `not_rp_trivial`.

## Mathlib names NOT checked (no toolchain)
Complex.ofReal_natCast, Complex.ext, Complex.sq_norm, Complex.normSq_apply, Real.sqrt_sq, Real.sq_sqrt,
Real.sqrt_nonneg, Real.sqrt_pos, Nat.cast_pos, abs_of_pos, Nat.Prime.pos.  (Complex.sq_norm / normSq_apply /
Real.sqrt_sq / norm_real patterns are copied from RPAlgebra, which compiled.)  Tactics used: linear_combination,
nlinarith, simp.  Expect repairs against the compiler.
-/

namespace RPBridge
open SectionA4l SectionA4m SectionA4m2 SectionA4n SectionA4o

/-- Quantification pattern of `EDc4.RPEigen`, with the conclusion abstracted to `Q l μ`.  A definition, not an
assumption. -/
open Classical in
def HypOn (Q : ℕ → ℝ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_hp3 : p % 4 = 3) (_hp4 : 3 < p) (h2 : (2 : ZMod p) ≠ 0) (xs ys : ZMod p)
    (hxy : xs ^ 2 + ys ^ 2 = -1) (l : ℕ), l.Prime → l % 4 = 3 → Adm p l →
    ∀ (μ : ℝ) (f : EY p h2 xs ys hxy), f ≠ 0 →
      inner ℂ (oneY p h2 xs ys hxy) f = 0 → inner ℂ (chiE p h2 xs ys hxy) f = 0 →
      Tl p h2 xs ys hxy l f = (μ : ℂ) • f → Q l μ

/-- Ramanujan bound for the eigenvalue. -/
def QRP (l : ℕ) (μ : ℝ) : Prop := |μ| ≤ 2 * Real.sqrt l
/-- Frobenius data: μ = α+β, αβ = l, both of absolute value √l (Weil purity, as data). -/
def QFrob (l : ℕ) (μ : ℝ) : Prop :=
  ∃ α β : ℂ, (μ : ℂ) = α + β ∧ α * β = (l : ℂ) ∧ ‖α‖ = Real.sqrt l ∧ ‖β‖ = Real.sqrt l
/-- One Frobenius root: some root α of z²−μz+l has norm √l (the shape Eichler-Shimura + Weil supplies). -/
def QOne (l : ℕ) (μ : ℝ) : Prop :=
  ∃ α : ℂ, α ^ 2 - (μ : ℂ) * α + (l : ℂ) = 0 ∧ ‖α‖ = Real.sqrt l
/-- Every root of the Hecke/Frobenius quadratic has norm √l. -/
def QRoot (l : ℕ) (μ : ℝ) : Prop :=
  ∀ z : ℂ, z ^ 2 - (μ : ℂ) * z + (l : ℂ) = 0 → ‖z‖ = Real.sqrt l

/-! ### pointwise algebra (fully discharged, untested) -/

theorem qone_to_qrp {l : ℕ} (hl : 0 < l) {μ : ℝ} (h : QOne l μ) : QRP l μ := by
  obtain ⟨α, hr, hn⟩ := h
  have hl' : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  exact RPAlgebra.abs_le_of_char_root (l : ℝ) μ hl' α hn
    (by rw [Complex.ofReal_natCast]; exact hr)

theorem qfrob_to_qone {l : ℕ} {μ : ℝ} (h : QFrob l μ) : QOne l μ := by
  obtain ⟨α, β, hs, hp, hα, _⟩ := h
  exact ⟨α, by linear_combination (-α) * hs - hp, hα⟩

theorem qfrob_to_qrp {l : ℕ} (hl : 0 < l) {μ : ℝ} (h : QFrob l μ) : QRP l μ :=
  qone_to_qrp hl (qfrob_to_qone h)

theorem qrp_to_qfrob {l : ℕ} (hl : 0 < l) {μ : ℝ} (h : QRP l μ) : QFrob l μ := by
  have hl' : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hs := Real.sq_sqrt hl'.le
  have hs0 := Real.sqrt_nonneg (l : ℝ)
  have hμ2 : μ ^ 2 ≤ 4 * (l : ℝ) := by
    have h0 : 0 ≤ (2 * Real.sqrt l - |μ|) * (2 * Real.sqrt l + |μ|) :=
      mul_nonneg (sub_nonneg.2 h) (by have := abs_nonneg μ; linarith)
    nlinarith [sq_abs μ]
  obtain ⟨s, hs0', hs2⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = (l : ℝ) - μ ^ 2 / 4 :=
    ⟨Real.sqrt ((l : ℝ) - μ ^ 2 / 4), Real.sqrt_nonneg _, Real.sq_sqrt (by linarith)⟩
  refine ⟨⟨μ / 2, s⟩, ⟨μ / 2, -s⟩, ?_, ?_, ?_, ?_⟩
  · apply Complex.ext <;> simp <;> ring
  · apply Complex.ext <;> simp <;> nlinarith [hs2]
  · have hn : ‖(⟨μ / 2, s⟩ : ℂ)‖ ^ 2 = (l : ℝ) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      show μ / 2 * (μ / 2) + s * s = (l : ℝ)
      nlinarith [hs2]
    rw [← hn, Real.sqrt_sq (norm_nonneg _)]
  · have hn : ‖(⟨μ / 2, -s⟩ : ℂ)‖ ^ 2 = (l : ℝ) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      show μ / 2 * (μ / 2) + (-s) * (-s) = (l : ℝ)
      nlinarith [hs2]
    rw [← hn, Real.sqrt_sq (norm_nonneg _)]

theorem qrp_to_qroot {l : ℕ} (hl : 0 < l) {μ : ℝ} (h : QRP l μ) : QRoot l μ := by
  have hl' : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  intro z hz
  exact RPAlgebra.rp_quadratic_roots_norm (l : ℝ) μ hl' h z
    (by rw [Complex.ofReal_natCast]; exact hz)

theorem qroot_to_qrp {l : ℕ} (hl : 0 < l) {μ : ℝ} (h : QRoot l μ) : QRP l μ := by
  have hl' : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  refine RPAlgebra.rp_abs_le_of_roots (l : ℝ) μ hl' (fun z hz => h z ?_)
  rw [Complex.ofReal_natCast] at hz
  exact hz

theorem qrp_to_qone {l : ℕ} (hl : 0 < l) {μ : ℝ} (h : QRP l μ) : QOne l μ :=
  qfrob_to_qone (qrp_to_qfrob hl h)

/-- (D) the trivial eigenvalue l+1 violates the Ramanujan bound for l>1: the complement of span{1,χ} is essential. -/
theorem not_rp_trivial (l : ℝ) (hl : 1 < l) : ¬ (|l + 1| ≤ 2 * Real.sqrt l) := by
  intro h
  have hl0 : 0 < l := by linarith
  have hs := Real.sq_sqrt hl0.le
  have hs0 := Real.sqrt_nonneg l
  rw [abs_of_pos (by linarith)] at h
  have h1 : 1 < Real.sqrt l := by
    by_contra hc
    push_neg at hc
    nlinarith
  nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h1)]

/-! ### lifting through the quantifier pattern -/

theorem hypOn_mono {Q Q' : ℕ → ℝ → Prop}
    (hQ : ∀ l : ℕ, l.Prime → ∀ μ : ℝ, Q l μ → Q' l μ) (h : HypOn Q) : HypOn Q' := by
  intro p _ hp3 hp4 h2 xs ys hxy l hl hl4 hAdm μ f hf h1 hchi hT
  exact hQ l hl μ (h p hp3 hp4 h2 xs ys hxy l hl hl4 hAdm μ f hf h1 hchi hT)

/-- `EDc4.RPEigen` is `HypOn QRP`, by unfolding only. -/
theorem rpeigen_iff_hypOn : EDc4.RPEigen ↔ HypOn QRP := by
  constructor
  · intro h p _ hp3 hp4 h2 xs ys hxy l hl hl4 hAdm μ f hf h1 hchi hT
    exact h p hp3 hp4 h2 xs ys hxy l hl hl4 hAdm μ f hf h1 hchi hT
  · intro h p _ hp3 hp4 h2 xs ys hxy l hl hl4 hAdm μ f hf h1 hchi hT
    exact h p hp3 hp4 h2 xs ys hxy l hl hl4 hAdm μ f hf h1 hchi hT

/-- CONDITIONAL.  Frobenius data on every relevant eigenpair implies `RPEigen`. -/
theorem rpeigen_of_frob (h : HypOn QFrob) : EDc4.RPEigen :=
  rpeigen_iff_hypOn.2 (hypOn_mono (fun l hl μ hQ => qfrob_to_qrp hl.pos hQ) h)

/-- CONDITIONAL.  One Frobenius root of norm √l on every relevant eigenpair implies `RPEigen`. -/
theorem rpeigen_of_one (h : HypOn QOne) : EDc4.RPEigen :=
  rpeigen_iff_hypOn.2 (hypOn_mono (fun l hl μ hQ => qone_to_qrp hl.pos hQ) h)

/-- CONDITIONAL.  Every root of the Hecke quadratic having norm √l implies `RPEigen`. -/
theorem rpeigen_of_root (h : HypOn QRoot) : EDc4.RPEigen :=
  rpeigen_iff_hypOn.2 (hypOn_mono (fun l hl μ hQ => qroot_to_qrp hl.pos hQ) h)

/-- Converse: `RPEigen` yields Frobenius data (so `HypOn QFrob` is no stronger than `RPEigen`). -/
theorem frob_of_rpeigen (h : EDc4.RPEigen) : HypOn QFrob :=
  hypOn_mono (fun l hl μ hQ => qrp_to_qfrob hl.pos hQ) (rpeigen_iff_hypOn.1 h)

theorem root_of_rpeigen (h : EDc4.RPEigen) : HypOn QRoot :=
  hypOn_mono (fun l hl μ hQ => qrp_to_qroot hl.pos hQ) (rpeigen_iff_hypOn.1 h)

theorem rpeigen_iff_frob : EDc4.RPEigen ↔ HypOn QFrob := ⟨frob_of_rpeigen, rpeigen_of_frob⟩

theorem rpeigen_iff_root : EDc4.RPEigen ↔ HypOn QRoot := ⟨root_of_rpeigen, rpeigen_of_root⟩

/-- CONDITIONAL.  Frobenius data ⇒ the operator-norm hypothesis `HPrime204Restricted` (via `EDc4`). -/
theorem hprime204_of_frob (h : HypOn QFrob) : EDcDefs.HPrime204Restricted :=
  EDc4.hprime204_of_rpeigen (rpeigen_of_frob h)

end RPBridge

#print axioms RPBridge.qone_to_qrp
#print axioms RPBridge.qfrob_to_qone
#print axioms RPBridge.qfrob_to_qrp
#print axioms RPBridge.qrp_to_qfrob
#print axioms RPBridge.qrp_to_qroot
#print axioms RPBridge.qroot_to_qrp
#print axioms RPBridge.qrp_to_qone
#print axioms RPBridge.not_rp_trivial
#print axioms RPBridge.hypOn_mono
#print axioms RPBridge.rpeigen_iff_hypOn
#print axioms RPBridge.rpeigen_of_frob
#print axioms RPBridge.rpeigen_of_one
#print axioms RPBridge.rpeigen_of_root
#print axioms RPBridge.frob_of_rpeigen
#print axioms RPBridge.root_of_rpeigen
#print axioms RPBridge.rpeigen_iff_frob
#print axioms RPBridge.rpeigen_iff_root
#print axioms RPBridge.hprime204_of_frob
