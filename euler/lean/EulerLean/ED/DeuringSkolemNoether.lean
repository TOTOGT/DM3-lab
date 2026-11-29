import Mathlib

/-!
# DeuringSkolemNoether.lean   (UNTESTED when written: CI is the only compiler)

Worker A, task A2.  Elementary Skolem-Noether for `M_2(K)`, `K` an arbitrary field
(no `p = 7`, no geometric input): every `K`-algebra automorphism of `M_2(K)` is inner,
and any two `K`-algebra isomorphisms `A ≃ₐ[K] M_2(K)` differ by conjugation by a unit.

Proof by matrix units (no Skolem-Noether in Mathlib): with `f i j = α (e i j)` put
`B V = ∑ k, f k 0 * V * e 0 k`; then `B V * e i j = f i j * B V` for every `V`;
some `B V ≠ 0`; a nonzero intertwiner of a simple algebra is injective, hence a unit.
No assumption on determinants and no geometry is used.
-/

namespace DeuringSkolemNoether

open Matrix

variable {K : Type*} [Field K]

abbrev M2 (K : Type*) [Field K] := Matrix (Fin 2) (Fin 2) K

theorem e_mul (i j k l : Fin 2) :
    (single i j (1 : K)) * single k l 1 = if j = k then single i l 1 else 0 := by
  by_cases h : j = k
  · subst h; simp
  · simp [h]

/-- images of the matrix units -/
noncomputable def f (α : M2 K ≃ₐ[K] M2 K) (i j : Fin 2) : M2 K := α (single i j 1)

theorem f_mul (α : M2 K ≃ₐ[K] M2 K) (i j k l : Fin 2) :
    f α i j * f α k l = if j = k then f α i l else 0 := by
  unfold f
  rw [← map_mul, e_mul]
  split_ifs <;> simp

/-- the candidate intertwiner attached to a seed matrix `V` -/
noncomputable def B (α : M2 K ≃ₐ[K] M2 K) (V : M2 K) : M2 K :=
  ∑ k : Fin 2, f α k 0 * V * single 0 k 1

theorem B_mul_single (α : M2 K ≃ₐ[K] M2 K) (V : M2 K) (i j : Fin 2) :
    B α V * single i j 1 = f α i 0 * V * single 0 j 1 := by
  unfold B
  rw [Finset.sum_mul]
  have hL : ∀ k : Fin 2, f α k 0 * V * single 0 k 1 * single i j 1 =
      if k = i then f α i 0 * V * single 0 j 1 else 0 := by
    intro k
    rw [mul_assoc, e_mul]
    by_cases h : k = i
    · subst h; simp
    · simp [h]
  simp only [hL]
  simp [Finset.sum_ite_eq']

theorem B_intertwine_single (α : M2 K ≃ₐ[K] M2 K) (V : M2 K) (i j : Fin 2) :
    B α V * single i j 1 = f α i j * B α V := by
  rw [B_mul_single]
  unfold B
  rw [Finset.mul_sum]
  have hR : ∀ k : Fin 2, f α i j * (f α k 0 * V * single 0 k 1) =
      if j = k then f α i 0 * V * single 0 k 1 else 0 := by
    intro k
    rw [← mul_assoc, ← mul_assoc, f_mul]
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  simp only [hR]
  simp [Finset.sum_ite_eq]

theorem B_intertwine (α : M2 K ≃ₐ[K] M2 K) (V : M2 K) (M : M2 K) :
    B α V * M = α M * B α V := by
  induction M using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq => rw [mul_add, map_add, add_mul, hp, hq]
  | h_std_basis i j x =>
    have hx : single i j x = x • single i j (1 : K) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hx, Matrix.mul_smul, map_smul, Matrix.smul_mul]
    congr 1
    exact B_intertwine_single α V i j

theorem exists_V (α : M2 K ≃ₐ[K] M2 K) : ∃ V : M2 K, B α V ≠ 0 := by
  by_contra h
  push_neg at h
  have hf : f α 0 0 ≠ 0 := by
    intro h0
    have h1 : (single (0 : Fin 2) (0 : Fin 2) (1 : K)) = 0 :=
      (map_eq_zero_iff α α.injective).1 h0
    have h3 := congrFun (congrFun h1 0) 0
    simp at h3
  obtain ⟨a, b, hab⟩ : ∃ a b, f α 0 0 a b ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hf
    ext a b
    simpa using hc a b
  have h4 := B_mul_single α (single b 0 1) 0 0
  rw [h (single b 0 1), zero_mul] at h4
  have h5 := congrFun (congrFun h4 a) 0
  apply hab
  simpa [mul_assoc] using h5.symm

theorem kernel_zero (α : M2 K ≃ₐ[K] M2 K) (Bm : M2 K) (hB : Bm ≠ 0)
    (hint : ∀ M : M2 K, Bm * M = α M * Bm) (x : Fin 2 → K) (hx : Bm *ᵥ x = 0) :
    x = 0 := by
  by_contra hne
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hne (funext hc)
  apply hB
  ext a b
  have hM : (single b j (x j)⁻¹ : M2 K) *ᵥ x = Pi.single b 1 := by
    ext i
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · by_cases hi : i = b
      · subst hi; simp [hj]
      · simp [Matrix.single_apply_of_row_ne (Ne.symm hi), Pi.single_apply, hi]
    · intro k _ hk
      simp [Matrix.single_apply_of_col_ne _ _ (Ne.symm hk)]
    · simp
  have h1 : Bm *ᵥ (Pi.single b 1 : Fin 2 → K) = 0 := by
    rw [← hM, Matrix.mulVec_mulVec, hint, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  have h2 := congrFun h1 a
  rw [Matrix.mulVec_single_one] at h2
  simpa using h2

theorem isUnit_B (α : M2 K ≃ₐ[K] M2 K) : ∃ V : M2 K, IsUnit (B α V) := by
  obtain ⟨V, hV⟩ := exists_V α
  refine ⟨V, Matrix.mulVec_injective_iff_isUnit.1 ?_⟩
  intro x y hxy
  have h : B α V *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  exact sub_eq_zero.1 (kernel_zero α (B α V) hV (B_intertwine α V) _ h)

/-- Skolem-Noether for `M_2(K)`: every `K`-algebra automorphism is inner. -/
theorem exists_conj (α : M2 K ≃ₐ[K] M2 K) :
    ∃ u : (M2 K)ˣ, ∀ M : M2 K, α M = (u : M2 K) * M * ((u⁻¹ : (M2 K)ˣ) : M2 K) := by
  obtain ⟨V, hu⟩ := isUnit_B α
  obtain ⟨u, hu'⟩ := hu
  refine ⟨u, fun M => ?_⟩
  have h := B_intertwine α V M
  rw [← hu'] at h
  calc α M = α M * (u : M2 K) * ((u⁻¹ : (M2 K)ˣ) : M2 K) := by
        rw [mul_assoc, Units.mul_inv, mul_one]
    _ = (u : M2 K) * M * ((u⁻¹ : (M2 K)ˣ) : M2 K) := by rw [← h]

/-- Uniform conjugacy: two `K`-algebra isomorphisms onto `M_2(K)` differ by a unit. -/
theorem exists_conj_two {A : Type*} [Ring A] [Algebra K A]
    (φ ψ : A ≃ₐ[K] M2 K) :
    ∃ u : (M2 K)ˣ, ∀ a : A,
      ψ a = (u : M2 K) * φ a * ((u⁻¹ : (M2 K)ˣ) : M2 K) := by
  obtain ⟨u, hu⟩ := exists_conj (φ.symm.trans ψ)
  refine ⟨u, fun a => ?_⟩
  have := hu (φ a)
  simpa using this

end DeuringSkolemNoether

#print axioms DeuringSkolemNoether.e_mul
#print axioms DeuringSkolemNoether.f_mul
#print axioms DeuringSkolemNoether.B_mul_single
#print axioms DeuringSkolemNoether.B_intertwine_single
#print axioms DeuringSkolemNoether.B_intertwine
#print axioms DeuringSkolemNoether.exists_V
#print axioms DeuringSkolemNoether.kernel_zero
#print axioms DeuringSkolemNoether.isUnit_B
#print axioms DeuringSkolemNoether.exists_conj
#print axioms DeuringSkolemNoether.exists_conj_two
