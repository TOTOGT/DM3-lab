import Mathlib

/-!
# Silhouette example: hypercube parity

Q_n has vertex set `Fin n → Bool`; two vertices are adjacent iff they differ in exactly one coordinate
(`y = flipAt x i`). The parity set `S = {x | parity x = 1}` has the property that EVERY edge crosses
the partition (S, Sᶜ), so the boundary is all of E(Q_n), of size n * 2^(n-1), yet membership in S is
an O(n) bit computation.

What this file proves: (1) every edge changes parity; (2) the number of ordered adjacent pairs is
n * 2^n; (3) the number of undirected edges E satisfies 2 * E = n * 2^n, i.e. E = n * 2^(n-1) for n ≥ 1.
What it does NOT prove: anything about SAT, P vs NP, or reconstruction cost for arbitrary instances.
The O(n) membership / constant-size-rule remarks are descriptive, not formalized complexity claims.
-/

namespace SilhouetteHypercube

abbrev Cube (n : ℕ) := Fin n → Bool

def flipAt {n : ℕ} (x : Cube n) (i : Fin n) : Cube n := Function.update x i (!x i)

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

def parity {n : ℕ} (x : Cube n) : ZMod 2 := ∑ j, bit (x j)

theorem flipAt_self {n : ℕ} (x : Cube n) (i : Fin n) : flipAt x i i = !x i := by
  simp [flipAt]

theorem flipAt_ne {n : ℕ} (x : Cube n) {i j : Fin n} (h : j ≠ i) : flipAt x i j = x j := by
  simp [flipAt, Function.update_apply, h]

theorem flipAt_invol {n : ℕ} (x : Cube n) (i : Fin n) : flipAt (flipAt x i) i = x := by
  funext j
  by_cases h : j = i
  · subst h
    simp [flipAt_self]
  · rw [flipAt_ne _ h, flipAt_ne _ h]

theorem flipAt_inj {n : ℕ} (x : Cube n) {i j : Fin n} (h : flipAt x i = flipAt x j) : i = j := by
  by_contra hne
  have h1 := congrFun h i
  rw [flipAt_self, flipAt_ne x hne] at h1
  cases hx : x i <;> simp [hx] at h1

private theorem hb : ∀ (b : Bool) (s : ZMod 2), bit (!b) + s = (bit b + s) + 1 := by
  decide

/-- Flipping one coordinate changes the parity. -/
theorem parity_flip {n : ℕ} (x : Cube n) (i : Fin n) : parity (flipAt x i) = parity x + 1 := by
  unfold parity
  rw [← Finset.add_sum_erase Finset.univ (fun j => bit (flipAt x i j)) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j => bit (x j)) (Finset.mem_univ i)]
  have hs : ∑ j ∈ Finset.univ.erase i, bit (flipAt x i j)
      = ∑ j ∈ Finset.univ.erase i, bit (x j) :=
    Finset.sum_congr rfl (fun j hj => by rw [flipAt_ne x (Finset.ne_of_mem_erase hj)])
  rw [hs, flipAt_self]
  exact hb _ _

/-- Every edge crosses the parity partition. -/
theorem edge_crosses {n : ℕ} (x : Cube n) (i : Fin n) : parity (flipAt x i) ≠ parity x := by
  rw [parity_flip]
  generalize parity x = s
  revert s
  decide

/-- Ordered adjacent pairs. -/
def adjPairs (n : ℕ) : Finset (Cube n × Cube n) :=
  Finset.univ.image (fun p : Cube n × Fin n => (p.1, flipAt p.1 p.2))

theorem mem_adjPairs {n : ℕ} (x y : Cube n) : (x, y) ∈ adjPairs n ↔ ∃ i, flipAt x i = y := by
  unfold adjPairs
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a, i, rfl, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨x, i, rfl, rfl⟩

/-- Every adjacent pair has different parity: the boundary of the parity set is the whole edge set. -/
theorem boundary_is_all_edges {n : ℕ} (x y : Cube n) (h : (x, y) ∈ adjPairs n) :
    parity x ≠ parity y := by
  obtain ⟨i, rfl⟩ := (mem_adjPairs x y).1 h
  exact fun e => edge_crosses x i e.symm

theorem card_adjPairs (n : ℕ) : (adjPairs n).card = n * 2 ^ n := by
  unfold adjPairs
  rw [Finset.card_image_of_injective]
  · simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, mul_comm]
  · intro p q h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨a, i⟩ := p
    obtain ⟨b, j⟩ := q
    simp only at h1 h2
    subst h1
    rw [flipAt_inj a h2]

/-- Edges oriented from the endpoint with `x i = false`. -/
def lowEnds (n : ℕ) : Finset (Cube n × Fin n) := Finset.univ.filter (fun p => p.1 p.2 = false)
def highEnds (n : ℕ) : Finset (Cube n × Fin n) := Finset.univ.filter (fun p => p.1 p.2 = true)

theorem card_low_eq_high (n : ℕ) : (lowEnds n).card = (highEnds n).card := by
  refine Finset.card_nbij' (fun p => (flipAt p.1 p.2, p.2)) (fun p => (flipAt p.1 p.2, p.2))
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, lowEnds, highEnds, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [flipAt_self, hp]; rfl
  · intro p hp
    simp only [Finset.mem_coe, lowEnds, highEnds, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [flipAt_self, hp]; rfl
  · intro p _
    simp [flipAt_invol]
  · intro p _
    simp [flipAt_invol]

theorem card_low_add_high (n : ℕ) : (lowEnds n).card + (highEnds n).card = n * 2 ^ n := by
  have h := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset (Cube n × Fin n))) (fun p => p.1 p.2 = false)
  have h2 : (highEnds n) = Finset.univ.filter (fun p : Cube n × Fin n => ¬ (p.1 p.2 = false)) := by
    unfold highEnds
    apply Finset.filter_congr
    intro p _
    cases p.1 p.2 <;> simp
  rw [h2]
  unfold lowEnds
  rw [h]
  simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, mul_comm]

/-- Number of undirected edges: 2 * E = n * 2^n. -/
theorem two_mul_edges (n : ℕ) : 2 * (lowEnds n).card = n * 2 ^ n := by
  have h1 := card_low_eq_high n
  have h2 := card_low_add_high n
  omega

/-- E = n * 2^(n-1) for n ≥ 1. -/
theorem edges_eq (m : ℕ) : (lowEnds (m + 1)).card = (m + 1) * 2 ^ m := by
  have h := two_mul_edges (m + 1)
  rw [pow_succ] at h
  nlinarith

end SilhouetteHypercube

#print axioms SilhouetteHypercube.parity_flip
#print axioms SilhouetteHypercube.edge_crosses
#print axioms SilhouetteHypercube.boundary_is_all_edges
#print axioms SilhouetteHypercube.card_adjPairs
#print axioms SilhouetteHypercube.two_mul_edges
#print axioms SilhouetteHypercube.edges_eq
