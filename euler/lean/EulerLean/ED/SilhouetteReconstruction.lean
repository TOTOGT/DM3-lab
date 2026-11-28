import Mathlib

/-!
# SilhouetteReconstruction.lean   (UNTESTED when written: CI is the only compiler)

Research module for the Silhouette Principle (journal entry 001, `research/dream-journal/`).
INDEPENDENT of the Euler-Deuring development; it sits in this directory only because the CI runner compiles
bare modules from here.

## Proved here (if CI is green)
* `boundary G S` : the edge boundary of a vertex set `S` in a graph `G`, as a set of edges (`Sym2 V`).
* `mem_boundary` : `s(u,v) ∈ boundary G S ↔ G.Adj u v ∧ (u ∈ S ∧ v ∉ S ∨ v ∈ S ∧ u ∉ S)`.
* `boundary_compl` : `boundary G Sᶜ = boundary G S`.
* `reconstruction` (Silhouette Reconstruction Lemma): for a CONNECTED graph, `boundary G S = boundary G T`
  implies `S = T ∨ S = Tᶜ`.
* `reconstruction_unique` : one membership bit `v0 ∈ S ↔ v0 ∈ T` then forces `S = T`.
* `boundary_eq_iff` : the converse, so the silhouette determines the set exactly up to complement.

## NOT proved here (do not cite this file as establishing any of these)
Anything about SAT, polynomial-time construction, compressed representations, or efficient witness recovery.
The explicit boundary may be exponentially large; this module says nothing about its compressed complexity.
-/

namespace SilhouetteReconstruction

variable {V : Type*}

/-- Edge boundary of `S` in `G`. -/
def boundary (G : SimpleGraph V) (S : Set V) : Set (Sym2 V) :=
  {e | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ u ∈ S ∧ v ∉ S}

lemma mem_boundary {G : SimpleGraph V} {S : Set V} {u v : V} :
    s(u, v) ∈ boundary G S ↔ G.Adj u v ∧ (u ∈ S ∧ v ∉ S ∨ v ∈ S ∧ u ∉ S) := by
  constructor
  · rintro ⟨a, b, hab, hadj, ha, hb⟩
    rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; subst h2
      exact ⟨hadj, Or.inl ⟨ha, hb⟩⟩
    · subst h1; subst h2
      exact ⟨hadj.symm, Or.inr ⟨ha, hb⟩⟩
  · rintro ⟨hadj, h | h⟩
    · exact ⟨u, v, rfl, hadj, h.1, h.2⟩
    · exact ⟨v, u, Sym2.eq_swap, hadj.symm, h.1, h.2⟩

lemma boundary_compl (G : SimpleGraph V) (S : Set V) : boundary G Sᶜ = boundary G S := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_boundary, mem_boundary]
    simp only [Set.mem_compl_iff, not_not]
    tauto

lemma walk_invariant {G : SimpleGraph V} (P : V → Prop) (hP : ∀ u v, G.Adj u v → (P u ↔ P v)) :
    ∀ {u v : V}, G.Walk u v → (P u ↔ P v) := by
  intro u v p
  induction p with
  | nil => exact Iff.rfl
  | cons h _ ih => exact (hP _ _ h).trans ih

/-- Silhouette Reconstruction Lemma. -/
theorem reconstruction {G : SimpleGraph V} (hG : G.Connected) {S T : Set V}
    (h : boundary G S = boundary G T) : S = T ∨ S = Tᶜ := by
  have hadj : ∀ u v, G.Adj u v → ((u ∈ S ↔ u ∈ T) ↔ (v ∈ S ↔ v ∈ T)) := by
    intro u v huv
    have h1 : s(u, v) ∈ boundary G S ↔ s(u, v) ∈ boundary G T := by rw [h]
    rw [mem_boundary, mem_boundary] at h1
    have h2 := h1
    simp only [huv, true_and] at h2
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> by_cases hu' : u ∈ T <;> by_cases hv' : v ∈ T <;>
      simp_all
  have hall : ∀ u v : V, ((u ∈ S ↔ u ∈ T) ↔ (v ∈ S ↔ v ∈ T)) := by
    intro u v
    obtain ⟨p⟩ := hG.preconnected u v
    exact walk_invariant (fun w => (w ∈ S ↔ w ∈ T)) hadj p
  obtain ⟨v0⟩ := hG.nonempty
  by_cases h0 : v0 ∈ S ↔ v0 ∈ T
  · left
    ext v
    exact (hall v0 v).mp h0
  · right
    ext v
    have hv : ¬ (v ∈ S ↔ v ∈ T) := fun hh => h0 ((hall v0 v).mpr hh)
    simp only [Set.mem_compl_iff]
    tauto

theorem reconstruction_unique {G : SimpleGraph V} (hG : G.Connected) {S T : Set V}
    (h : boundary G S = boundary G T) (v0 : V) (hv : v0 ∈ S ↔ v0 ∈ T) : S = T := by
  rcases reconstruction hG h with h1 | h1
  · exact h1
  · exfalso
    have : v0 ∈ S ↔ v0 ∈ Tᶜ := by rw [h1]
    simp only [Set.mem_compl_iff] at this
    tauto

theorem boundary_eq_iff {G : SimpleGraph V} (hG : G.Connected) {S T : Set V} :
    boundary G S = boundary G T ↔ (S = T ∨ S = Tᶜ) := by
  constructor
  · exact reconstruction hG
  · rintro (h | h)
    · rw [h]
    · rw [h, boundary_compl]

end SilhouetteReconstruction

#print axioms SilhouetteReconstruction.mem_boundary
#print axioms SilhouetteReconstruction.boundary_compl
#print axioms SilhouetteReconstruction.reconstruction
#print axioms SilhouetteReconstruction.reconstruction_unique
#print axioms SilhouetteReconstruction.boundary_eq_iff
