import StageA4l

set_option linter.unusedSectionVars false
namespace SectionA4m
open SectionA4l

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem Adm_mul (p : ℕ) (hp : p.Prime) {m n : ℕ} (hm : Adm p m) (hn : Adm p n) : Adm p (m * n) :=
  ⟨Odd.mul hm.1 hn.1, fun h => ((Nat.Prime.dvd_mul hp).1 h).elim hm.2 hn.2⟩

theorem Adm_pow (p : ℕ) (hp : p.Prime) {l : ℕ} (hl : Adm p l) (k : ℕ) : Adm p (l ^ k) :=
  ⟨Odd.pow hl.1, fun h => hl.2 (hp.dvd_of_dvd_pow h)⟩

/-- membership in the orthogonal complement of span{u, v} -/
theorem mem_W (u v f : E) :
    f ∈ (Submodule.span ℂ ({u, v} : Set E))ᗮ ↔ inner ℂ u f = 0 ∧ inner ℂ v f = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    exact ⟨h u (Submodule.subset_span (by simp)), h v (Submodule.subset_span (by simp))⟩
  · rintro ⟨h1, h2⟩ w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact h1
      · simpa using h2
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]


/-- STAGE A4m (generic part).  Lemma 3.2 on the orthogonal complement of two special vectors u, v (here 1 and chi),
given the Hecke family on the whole space.  Hypotheses: T_1 = 1, coprime multiplicativity, the prime-power recurrence,
each admissible T_n self-adjoint, u and v real-eigenvectors of every admissible T_n, and the prime case on the complement. -/
theorem lemma32_of_prime_case (p : ℕ) (hp : p.Prime) (u v : E) (T : ℕ → E →ₗ[ℂ] E)
    (h1 : T 1 = LinearMap.id)
    (hmul : ∀ m n, Adm p m → Adm p n → Nat.Coprime m n → T (m * n) = T m ∘ₗ T n)
    (hrec : ∀ l, l.Prime → Adm p l → ∀ k : ℕ,
      T (l ^ (k + 2)) = T l ∘ₗ T (l ^ (k + 1)) - (l : ℂ) • T (l ^ k))
    (hsymm : ∀ n, Adm p n → (T n).IsSymmetric)
    (hu : ∀ n, Adm p n → ∃ a : ℝ, T n u = (a : ℂ) • u)
    (hv : ∀ n, Adm p n → ∃ a : ℝ, T n v = (a : ℂ) • v)
    (hprime : ∀ l, l.Prime → Adm p l → ∀ f : E, inner ℂ u f = 0 → inner ℂ v f = 0 →
      ‖T l f‖ ≤ 2 * Real.sqrt l * ‖f‖) :
    ∀ n, Adm p n → ∀ f : E, inner ℂ u f = 0 → inner ℂ v f = 0 →
      ‖T n f‖ ≤ ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) * Real.sqrt n * ‖f‖ := by
  classical
  set W : Submodule ℂ E := (Submodule.span ℂ ({u, v} : Set E))ᗮ with hW
  have hinv : ∀ n, Adm p n → ∀ f ∈ W, T n f ∈ W := by
    intro n hn f hf
    rw [hW, mem_W] at hf ⊢
    obtain ⟨a, ha⟩ := hu n hn
    obtain ⟨b, hb⟩ := hv n hn
    constructor
    · have := hsymm n hn u f
      rw [ha, inner_smul_left, hf.1, mul_zero] at this
      exact this.symm
    · have := hsymm n hn v f
      rw [hb, inner_smul_left, hf.2, mul_zero] at this
      exact this.symm
  let T' : ℕ → W →ₗ[ℂ] W := fun n =>
    if h : Adm p n then (T n).restrict (hinv n h) else 0
  have hT' : ∀ n (h : Adm p n) (f : W), ((T' n f : W) : E) = T n (f : E) := by
    intro n h f
    simp only [T', dif_pos h, LinearMap.coe_restrict_apply]
  have hone : Adm p 1 := ⟨odd_one, fun h => hp.one_lt.ne' (Nat.dvd_one.1 h)⟩
  have key := reduction p T'
    (by
      apply LinearMap.ext; intro f; apply Subtype.ext
      rw [hT' 1 hone, h1]; rfl)
    (by
      intro m n hm hn hmn
      apply LinearMap.ext; intro f; apply Subtype.ext
      rw [hT' _ (Adm_mul p hp hm hn), hmul m n hm hn hmn]
      simp only [LinearMap.comp_apply]
      rw [hT' m hm, hT' n hn])
    (by
      intro l hl hAl k
      have hA2 := Adm_pow p hp hAl (k + 2)
      have hA1 := Adm_pow p hp hAl (k + 1)
      have hA0 := Adm_pow p hp hAl k
      apply LinearMap.ext; intro f; apply Subtype.ext
      rw [hT' _ hA2]
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, Submodule.coe_sub,
        Submodule.coe_smul]
      rw [hT' l hAl, hT' _ hA1, hT' _ hA0, hrec l hl hAl k]
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply])
    (by
      intro l hl hAl f g
      have := hsymm l hAl f g
      simpa [Submodule.coe_inner, hT' l hAl] using this)
    (by
      intro l hl hAl f
      have := hprime l hl hAl f ((mem_W u v f).1 f.2).1 ((mem_W u v f).1 f.2).2
      simpa [Submodule.coe_norm, hT' l hAl] using this)
  intro n hn f hfu hfv
  have hf : f ∈ W := (mem_W u v f).2 ⟨hfu, hfv⟩
  have := key n hn ⟨f, hf⟩
  simpa [Submodule.coe_norm, hT' n hn] using this

end

end SectionA4m

#print axioms SectionA4m.lemma32_of_prime_case
