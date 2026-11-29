import EDd2
import EDc6

/-!
# EDd3.lean : strict bound `|mu| < sg n` on the orthogonal complement of `oneY`, `chiE`,
# CONDITIONAL on one explicit graph-connectivity hypothesis `EvenConn`.

STATUS: new in branch `euler-spectral-proof`.

## What is proved (every theorem has a `#print axioms`)
* `eq_case_nb` : the equality case of the trivial bound with only a LOCAL maximality hypothesis (the neighbours of `[g]`
  have `‖f‖ <= ‖f [g]‖`).  Then every neighbour carries the value `(mu / sg n) * f [g]`.
* `step_prop`, `step2_prop`, `reach_prop` : along Hecke edges from a vertex of maximal modulus the modulus stays maximal
  and the value is multiplied by `mu / sg n`; for real `mu` two steps multiply by `1`; so `f` is constant along
  `Step2`-reachable vertices.
* `strict_bound_of_evenConn` : IF `EvenConn n` holds (any two vertices with the same value of `chi` are joined by a chain
  of two-step Hecke moves), THEN every eigenfunction `Tl n f = mu f`, `f != 0`, `f ⟂ oneY`, `f ⟂ chiE`, real `mu`,
  satisfies `|mu| < sg n`.

## What is NOT proved
`EvenConn n` itself.  It is a statement of strong approximation for the norm-one group of the quaternion algebra at
`n`, reduced mod `p`: the even-length Hecke moves together with `Gam` fill out `ker chi`.  It is NOT assumed anywhere as an
axiom; it appears only as the explicit hypothesis `hE` of `strict_bound_of_evenConn`, and no theorem in this file or the
repository discharges it.  This file does NOT prove `RPEigenAt` (which needs `|mu| <= 2 * sqrt l`).
-/

namespace EDd3
open SectionA4l SectionA4m SectionA4m2 SectionA4n SectionA4o

variable (p : ℕ) [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (xs ys : ZMod p) (hxy : xs ^ 2 + ys ^ 2 = -1)

/-- the vertex of `Y_p` of a group element -/
noncomputable abbrev vtx (g : SectionA2.PGL2 p) : SectionA3b.Yp p h2 xs ys hxy :=
  Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2 xs ys hxy)) g

/-- one Hecke edge of norm `n` -/
def Step (n : ℕ) (y y' : SectionA3b.Yp p h2 xs ys hxy) : Prop :=
  ∃ (g : SectionA2.PGL2 p) (x : Quaternion ℚ), vtx p h2 xs ys hxy g = y ∧ x ∈ Section75a.Hn n ∧
    vtx p h2 xs ys hxy (SectionA4e.rhoT p xs ys x * g) = y'

/-- two Hecke edges -/
def Step2 (n : ℕ) (y y'' : SectionA3b.Yp p h2 xs ys hxy) : Prop :=
  ∃ y', Step p h2 xs ys hxy n y y' ∧ Step p h2 xs ys hxy n y' y''

/-- THE connectivity hypothesis (not proved): vertices with equal `chi` are joined by two-step Hecke chains. -/
def EvenConn (n : ℕ) : Prop :=
  ∀ g g' : SectionA2.PGL2 p,
    SectionA4k.chiY p h2 xs ys hxy (vtx p h2 xs ys hxy g) = SectionA4k.chiY p h2 xs ys hxy (vtx p h2 xs ys hxy g') →
    Relation.ReflTransGen (Step2 p h2 xs ys hxy n) (vtx p h2 xs ys hxy g) (vtx p h2 xs ys hxy g')

theorem sg_pos (n : ℕ) (hn : n % 2 = 1) : (0 : ℝ) < (Section79a.sg n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have : 0 < Section79a.sg n := by
    unfold Section79a.sg
    rw [ArithmeticFunction.sigma_one_apply]
    exact Finset.sum_pos (fun d hd => Nat.pos_of_mem_divisors hd) ⟨n, Nat.mem_divisors_self n hn0⟩
  exact_mod_cast this

open Classical in
theorem eq_case_nb (n : ℕ) (hA : Adm p n) (μ : ℂ) (f : EY p h2 xs ys hxy)
    (hT : Tl p h2 xs ys hxy n f = μ • f) (hμ : ‖μ‖ = (Section79a.sg n : ℝ))
    (g : SectionA2.PGL2 p)
    (hnb : ∀ x ∈ Section75a.Hn n, ‖f.ofLp (vtx p h2 xs ys hxy (SectionA4e.rhoT p xs ys x * g))‖
        ≤ ‖f.ofLp (vtx p h2 xs ys hxy g)‖) :
    ∀ x ∈ Section75a.Hn n, f.ofLp (vtx p h2 xs ys hxy (SectionA4e.rhoT p xs ys x * g))
      = (μ / (Section79a.sg n : ℝ)) * f.ofLp (vtx p h2 xs ys hxy g) := by
  have hn1 : n % 2 = 1 := Nat.odd_iff.1 hA.1
  have hσR := sg_pos n hn1
  have hcard : (((Section77a.Hn_finite n).toFinset.card : ℕ) : ℂ) = 24 * (Section79a.sg n : ℂ) := by
    have h := Section79b.h_eq n hn1
    rw [Set.ncard_eq_toFinset_card _ (Section77a.Hn_finite n)] at h
    exact_mod_cast h
  have hsumU : ∑ x ∈ (Section77a.Hn_finite n).toFinset,
      f.ofLp (vtx p h2 xs ys hxy (SectionA4e.rhoT p xs ys x * g))
      = 24 * (μ * f.ofLp (vtx p h2 xs ys hxy g)) := by
    have h1 : (Tl p h2 xs ys hxy n f).ofLp (vtx p h2 xs ys hxy g) = μ * f.ofLp (vtx p h2 xs ys hxy g) := by
      rw [hT]; simp
    rw [Tl_apply p h2 xs ys hxy n hA f _] at h1
    simp only [SectionA4g.Tn, vtx] at h1 ⊢
    rw [SectionA4e.U_mk] at h1
    field_simp at h1
    linear_combination h1
  have hM : ∀ x ∈ (Section77a.Hn_finite n).toFinset,
      ‖f.ofLp (vtx p h2 xs ys hxy (SectionA4e.rhoT p xs ys x * g))‖
        ≤ ‖f.ofLp (vtx p h2 xs ys hxy g)‖ :=
    fun x hx => hnb x ((Set.Finite.mem_toFinset _).1 hx)
  have ha : ‖(μ / (Section79a.sg n : ℝ)) * f.ofLp (vtx p h2 xs ys hxy g)‖
      = ‖f.ofLp (vtx p h2 xs ys hxy g)‖ := by
    rw [norm_mul, norm_div, hμ]
    simp [hσR.ne']
  have hsum' : ∑ x ∈ (Section77a.Hn_finite n).toFinset,
      f.ofLp (vtx p h2 xs ys hxy (SectionA4e.rhoT p xs ys x * g))
      = (((Section77a.Hn_finite n).toFinset.card : ℕ) : ℂ)
        * ((μ / (Section79a.sg n : ℝ)) * f.ofLp (vtx p h2 xs ys hxy g)) := by
    rw [hsumU, hcard]
    have : (Section79a.sg n : ℂ) ≠ 0 := by exact_mod_cast hσR.ne'
    push_cast
    field_simp
  intro x hx
  exact EDd2.eq_case_aux _ _ _ _ hM hsum' ha x ((Set.Finite.mem_toFinset _).2 hx)

open Classical in
theorem step_prop (n : ℕ) (hA : Adm p n) (μ : ℝ) (f : EY p h2 xs ys hxy)
    (hT : Tl p h2 xs ys hxy n f = (μ : ℂ) • f) (hμ : |μ| = (Section79a.sg n : ℝ)) (M0 : ℝ)
    (hmax : ∀ y, ‖f.ofLp y‖ ≤ M0) (y y' : SectionA3b.Yp p h2 xs ys hxy) (hy : ‖f.ofLp y‖ = M0)
    (hs : Step p h2 xs ys hxy n y y') :
    ‖f.ofLp y'‖ = M0 ∧ f.ofLp y' = ((μ : ℂ) / (Section79a.sg n : ℝ)) * f.ofLp y := by
  obtain ⟨g, x, rfl, hx, rfl⟩ := hs
  have hσR := sg_pos n (Nat.odd_iff.1 hA.1)
  have hμc : ‖(μ : ℂ)‖ = (Section79a.sg n : ℝ) := by rw [Complex.norm_real, Real.norm_eq_abs, hμ]
  have hnb : ∀ x' ∈ Section75a.Hn n,
      ‖f.ofLp (vtx p h2 xs ys hxy (SectionA4e.rhoT p xs ys x' * g))‖ ≤ ‖f.ofLp (vtx p h2 xs ys hxy g)‖ := by
    intro x' _
    rw [hy]; exact hmax _
  have h := eq_case_nb p h2 xs ys hxy n hA (μ : ℂ) f hT hμc g hnb x hx
  refine ⟨?_, h⟩
  rw [h, norm_mul, norm_div, hμc, hy]
  simp [hσR.ne']

open Classical in
theorem step2_prop (n : ℕ) (hA : Adm p n) (μ : ℝ) (f : EY p h2 xs ys hxy)
    (hT : Tl p h2 xs ys hxy n f = (μ : ℂ) • f) (hμ : |μ| = (Section79a.sg n : ℝ)) (M0 : ℝ)
    (hmax : ∀ y, ‖f.ofLp y‖ ≤ M0) (y y'' : SectionA3b.Yp p h2 xs ys hxy) (hy : ‖f.ofLp y‖ = M0)
    (hs : Step2 p h2 xs ys hxy n y y'') : ‖f.ofLp y''‖ = M0 ∧ f.ofLp y'' = f.ofLp y := by
  obtain ⟨y', s1, s2⟩ := hs
  obtain ⟨a1, b1⟩ := step_prop p h2 xs ys hxy n hA μ f hT hμ M0 hmax y y' hy s1
  obtain ⟨a2, b2⟩ := step_prop p h2 xs ys hxy n hA μ f hT hμ M0 hmax y' y'' a1 s2
  refine ⟨a2, ?_⟩
  have hσR := sg_pos n (Nat.odd_iff.1 hA.1)
  have hμμ : μ * μ = (Section79a.sg n : ℝ) * (Section79a.sg n : ℝ) := by
    rw [← hμ, abs_mul_abs_self]
  have hμc : (μ : ℂ) * (μ : ℂ) = (Section79a.sg n : ℂ) * (Section79a.sg n : ℂ) := by
    exact_mod_cast hμμ
  have hσc : (Section79a.sg n : ℂ) ≠ 0 := by exact_mod_cast hσR.ne'
  rw [b2, b1]
  push_cast
  field_simp
  have hμsq : (μ : ℂ) ^ 2 = (Section79a.sg n : ℂ) ^ 2 := by rw [sq, sq]; exact hμc
  rw [hμsq]

open Classical in
theorem reach_prop (n : ℕ) (hA : Adm p n) (μ : ℝ) (f : EY p h2 xs ys hxy)
    (hT : Tl p h2 xs ys hxy n f = (μ : ℂ) • f) (hμ : |μ| = (Section79a.sg n : ℝ)) (M0 : ℝ)
    (hmax : ∀ y, ‖f.ofLp y‖ ≤ M0) (y0 y : SectionA3b.Yp p h2 xs ys hxy) (h0 : ‖f.ofLp y0‖ = M0)
    (hr : Relation.ReflTransGen (Step2 p h2 xs ys hxy n) y0 y) :
    ‖f.ofLp y‖ = M0 ∧ f.ofLp y = f.ofLp y0 := by
  induction hr with
  | refl => exact ⟨h0, rfl⟩
  | tail _ hs ih =>
    obtain ⟨a, b⟩ := step2_prop p h2 xs ys hxy n hA μ f hT hμ M0 hmax _ _ ih.1 hs
    exact ⟨a, b.trans ih.2⟩

open Classical in
theorem strict_bound_of_evenConn (n : ℕ) (hA : Adm p n)
    (hE : EvenConn p h2 xs ys hxy n) (μ : ℝ) (f : EY p h2 xs ys hxy) (hf : f ≠ 0)
    (h1 : inner ℂ (oneY p h2 xs ys hxy) f = 0) (hc : inner ℂ (chiE p h2 xs ys hxy) f = 0)
    (hT : Tl p h2 xs ys hxy n f = (μ : ℂ) • f) : |μ| < (Section79a.sg n : ℝ) := by
  by_contra hge
  have hle : |μ| ≤ (Section79a.sg n : ℝ) := by
    have h := EDd1.Tl_eig_norm_le p h2 xs ys hxy n hA (μ : ℂ) f hf hT
    simpa [Complex.norm_real] using h
  have heq : |μ| = (Section79a.sg n : ℝ) := le_antisymm hle (not_lt.1 hge)
  have hex : ∃ y, f.ofLp y ≠ 0 := by
    by_contra hcon
    apply hf
    ext y
    by_contra hy
    exact hcon ⟨y, by simpa using hy⟩
  obtain ⟨y1, hy1⟩ := hex
  haveI : Nonempty (SectionA3b.Yp p h2 xs ys hxy) := ⟨y1⟩
  obtain ⟨y0, hy0⟩ := Finite.exists_max (fun y => ‖f.ofLp y‖)
  have hpos : 0 < ‖f.ofLp y0‖ := lt_of_lt_of_le (norm_pos_iff.2 hy1) (hy0 y1)
  obtain ⟨g0, hg0⟩ := Quotient.exists_rep y0
  have hconst : ∀ y, SectionA4k.chiY p h2 xs ys hxy y = SectionA4k.chiY p h2 xs ys hxy y0 →
      f.ofLp y = f.ofLp y0 := by
    intro y hy
    obtain ⟨g, hg⟩ := Quotient.exists_rep y
    have hr := hE g0 g (by
      have e0 : vtx p h2 xs ys hxy g0 = y0 := hg0
      have e1 : vtx p h2 xs ys hxy g = y := hg
      rw [e0, e1]; exact hy.symm)
    have := (reach_prop p h2 xs ys hxy n hA μ f hT heq ‖f.ofLp y0‖ hy0 _ _ (by
      have e0 : vtx p h2 xs ys hxy g0 = y0 := hg0
      rw [e0]) hr).2
    have e0 : vtx p h2 xs ys hxy g0 = y0 := hg0
    have e1 : vtx p h2 xs ys hxy g = y := hg
    rw [e0, e1] at this
    exact this
  obtain ⟨hA0, hB0⟩ := (EDc6.orth_iff_fibre_sums p h2 xs ys hxy f).1 ⟨h1, hc⟩
  rcases EDc6.chiY_eq_one_or_neg_one p h2 xs ys hxy y0 with hc0 | hc0
  · rw [Finset.sum_congr rfl (fun y hy => hconst y (by rw [hc0]; exact (Finset.mem_filter.1 hy).2))] at hA0
    rw [Finset.sum_const, nsmul_eq_mul] at hA0
    have hcard : (Finset.univ.filter (fun y => SectionA4k.chiY p h2 xs ys hxy y = 1)).card ≠ 0 :=
      (Finset.card_pos.2 ⟨y0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc0⟩⟩).ne'
    have hz : f.ofLp y0 = 0 := by
      rcases mul_eq_zero.1 hA0 with h | h
      · exact absurd (by exact_mod_cast h) hcard
      · exact h
    rw [hz, norm_zero] at hpos
    exact lt_irrefl _ hpos
  · rw [Finset.sum_congr rfl (fun y hy => hconst y (by rw [hc0]; exact (Finset.mem_filter.1 hy).2))] at hB0
    rw [Finset.sum_const, nsmul_eq_mul] at hB0
    have hcard : (Finset.univ.filter (fun y => SectionA4k.chiY p h2 xs ys hxy y = -1)).card ≠ 0 :=
      (Finset.card_pos.2 ⟨y0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc0⟩⟩).ne'
    have hz : f.ofLp y0 = 0 := by
      rcases mul_eq_zero.1 hB0 with h | h
      · exact absurd (by exact_mod_cast h) hcard
      · exact h
    rw [hz, norm_zero] at hpos
    exact lt_irrefl _ hpos

end EDd3

#print axioms EDd3.eq_case_nb
#print axioms EDd3.step_prop
#print axioms EDd3.step2_prop
#print axioms EDd3.reach_prop
#print axioms EDd3.strict_bound_of_evenConn
