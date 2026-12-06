import EDc4
import EDb9k

/-!
# EDd6.lean

Composition link used by the classical Route B.  `EDc4.RPEigen` is restricted to primes `l ≡ 3 mod 4`, and its
consequence `EDc5.H31gt3A_of_rpeigen` is the A-shaped statement, for which the repository has no theorem reaching
`Euler1747`.  The Euler endgame that IS proved is `EDb9k.euler_1747_of_hprime_k` from `EDb8.HPrime` (operator-norm
bound `2 √l` for ALL admissible primes `l`).  This file proves the missing linear-algebra step:

* `RPEigenAll` : the eigenvalue statement of `EDc4.RPEigen` for every prime `l` with `Adm p l` (no `l % 4 = 3`).
* `hprime_of_rpeigenAll` : `RPEigenAll → EDb8.HPrime`  (same proof as `EDc4.hprime204_of_rpeigen`, constant `2`).
* `euler_1747_of_rpeigenAll` : `RPEigenAll →` Euler 1747 for `n % 4 = 2`, via `EDb9k.euler_1747_of_hprime_k`.

It does NOT prove `RPEigenAll`; that is the (classical, external) Codogni-Lido input and remains a hypothesis here.
-/

namespace EDd6
open SectionA4l SectionA4m SectionA4m2 SectionA4n SectionA4o

open Classical in
def RPEigenAll : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_hp3 : p % 4 = 3) (_hp4 : 3 < p) (h2 : (2 : ZMod p) ≠ 0) (xs ys : ZMod p)
    (hxy : xs ^ 2 + ys ^ 2 = -1) (l : ℕ), l.Prime → Adm p l →
    ∀ (μ : ℝ) (f : EY p h2 xs ys hxy), f ≠ 0 →
      inner ℂ (oneY p h2 xs ys hxy) f = 0 → inner ℂ (chiE p h2 xs ys hxy) f = 0 →
      Tl p h2 xs ys hxy l f = (μ : ℂ) • f → |μ| ≤ 2 * Real.sqrt l

open Classical in
theorem hprime_of_rpeigenAll (hR : RPEigenAll) : EDb8.HPrime := by
  intro p _ hp3 hp4 h2 xs ys hxy l hl hAdm f h1 hchi
  have hsymm : (Tl p h2 xs ys hxy l).IsSymmetric := Tl_symm p h2 xs ys hxy l hAdm
  obtain ⟨a, ha⟩ := Tl_one_eig p h2 xs ys hxy l hAdm
  obtain ⟨b, hb⟩ := Tl_chi_eig p h2 xs ys hxy l hAdm
  let W : Submodule ℂ (EY p h2 xs ys hxy) :=
    (Submodule.span ℂ {oneY p h2 xs ys hxy})ᗮ ⊓ (Submodule.span ℂ {chiE p h2 xs ys hxy})ᗮ
  have hmem : ∀ v, v ∈ W ↔
      (inner ℂ (oneY p h2 xs ys hxy) v = 0 ∧ inner ℂ (chiE p h2 xs ys hxy) v = 0) := by
    intro v
    simp only [W, Submodule.mem_inf, Submodule.mem_orthogonal_singleton_iff_inner_right]
  have hinv : ∀ v ∈ W, Tl p h2 xs ys hxy l v ∈ W := by
    intro v hv
    rw [hmem] at hv ⊢
    obtain ⟨hv1, hv2⟩ := hv
    constructor
    · have e := hsymm (oneY p h2 xs ys hxy) v
      rw [ha, inner_smul_left, hv1, mul_zero] at e
      exact e.symm
    · have e := hsymm (chiE p h2 xs ys hxy) v
      rw [hb, inner_smul_left, hv2, mul_zero] at e
      exact e.symm
  have hT' := hsymm.restrict_invariant hinv
  have hfW : f ∈ W := (hmem f).2 ⟨h1, hchi⟩
  have hB : (0 : ℝ) ≤ 2 * Real.sqrt l := by positivity
  have hev : ∀ (μ : ℝ) (v : W), v ≠ 0 →
      (Tl p h2 xs ys hxy l).restrict hinv v = (μ : ℂ) • v → |μ| ≤ 2 * Real.sqrt l := by
    intro μ v hv0 hv
    refine hR p hp3 hp4 h2 xs ys hxy l hl hAdm μ (v : EY p h2 xs ys hxy) ?_ ?_ ?_ ?_
    · intro h
      exact hv0 (Subtype.ext h)
    · exact ((hmem v).1 v.2).1
    · exact ((hmem v).1 v.2).2
    · have h' := congrArg Subtype.val hv
      simpa using h'
  have key := EDc4.norm_le_of_eigen_bound (E := W) ((Tl p h2 xs ys hxy l).restrict hinv) hT' (2 * Real.sqrt l) hB hev
    (⟨f, hfW⟩ : W)
  have e1 : ‖(Tl p h2 xs ys hxy l).restrict hinv ⟨f, hfW⟩‖ = ‖Tl p h2 xs ys hxy l f‖ := by
    first
    | (rw [← Submodule.coe_norm]; rfl)
    | simp [Submodule.coe_norm]
  have e2 : ‖(⟨f, hfW⟩ : W)‖ = ‖f‖ := by
    first
    | rfl
    | simp
  rw [e1, e2] at key
  exact key

theorem euler_1747_of_rpeigenAll (hR : RPEigenAll) (n : ℕ) (hn4 : n % 4 = 2) :
    ∃ a b : ℕ, Euler1747.EulerGood a ∧ Euler1747.EulerGood b ∧ a + b = n :=
  EDb9k.euler_1747_of_hprime_k (hprime_of_rpeigenAll hR) n hn4

end EDd6

#print axioms EDd6.hprime_of_rpeigenAll
#print axioms EDd6.euler_1747_of_rpeigenAll
