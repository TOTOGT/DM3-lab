import Mathlib

namespace SectionA4l

/-- Chebyshev-type recurrence w_0 = 1, w_1 = 2c, w_{k+2} = 2c w_{k+1} - w_k. -/
def w (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2 * c
  | (k + 2) => 2 * c * w c (k + 1) - w c k

theorem w_sin (θ : ℝ) (k : ℕ) :
    w (Real.cos θ) k * Real.sin θ = Real.sin ((k + 1) * θ) ∧
    w (Real.cos θ) (k + 1) * Real.sin θ = Real.sin ((k + 2) * θ) := by
  induction k with
  | zero =>
    refine ⟨by simp [w], ?_⟩
    simp only [w]; push_cast
    rw [show ((0:ℝ) + 2) * θ = θ + θ by ring, Real.sin_add]; ring
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by push_cast; rw [h2]; ring_nf, ?_⟩
    have e : w (Real.cos θ) (k + 2) * Real.sin θ = Real.sin (((k + 1 : ℕ) + 2 : ℝ) * θ) := by
      show (2 * Real.cos θ * w (Real.cos θ) (k + 1) - w (Real.cos θ) k) * Real.sin θ = _
      have a1 : Real.sin (((k : ℝ) + 3) * θ) = Real.sin (((k : ℝ) + 2) * θ) * Real.cos θ
          + Real.cos (((k : ℝ) + 2) * θ) * Real.sin θ := by
        rw [← Real.sin_add]; ring_nf
      have a2 : Real.sin (((k : ℝ) + 1) * θ) = Real.sin (((k : ℝ) + 2) * θ) * Real.cos θ
          - Real.cos (((k : ℝ) + 2) * θ) * Real.sin θ := by
        rw [← Real.sin_sub]; ring_nf
      have : (2 * Real.cos θ * w (Real.cos θ) (k + 1) - w (Real.cos θ) k) * Real.sin θ
          = 2 * Real.cos θ * (w (Real.cos θ) (k + 1) * Real.sin θ) - w (Real.cos θ) k * Real.sin θ := by ring
      rw [this, h1, h2]
      push_cast
      rw [show (((k : ℝ) + 1 + 2) * θ) = ((k : ℝ) + 3) * θ by ring, a1]
      nlinarith [a2]
    exact e

theorem abs_sin_nat_mul_le (θ : ℝ) (n : ℕ) : |Real.sin ((n : ℝ) * θ)| ≤ n * |Real.sin θ| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : Real.sin (((n + 1 : ℕ) : ℝ) * θ) = Real.sin ((n : ℝ) * θ) * Real.cos θ
        + Real.cos ((n : ℝ) * θ) * Real.sin θ := by
      rw [← Real.sin_add]; push_cast; ring_nf
    rw [this]
    calc _ ≤ |Real.sin ((n : ℝ) * θ) * Real.cos θ| + |Real.cos ((n : ℝ) * θ) * Real.sin θ| := abs_add_le _ _
      _ ≤ |Real.sin ((n : ℝ) * θ)| * 1 + 1 * |Real.sin θ| := by
        rw [abs_mul, abs_mul]
        gcongr
        · exact Real.abs_cos_le_one _
        · exact Real.abs_cos_le_one _
      _ ≤ n * |Real.sin θ| + 1 * |Real.sin θ| := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * |Real.sin θ| := by push_cast; ring

theorem w_abs_le_interior (c : ℝ) (hc : |c| < 1) (k : ℕ) : |w c k| ≤ k + 1 := by
  have h1 : -1 ≤ c := by linarith [abs_lt.1 hc |>.1]
  have h2 : c ≤ 1 := by linarith [abs_lt.1 hc |>.2]
  set θ := Real.arccos c with hθ
  have hcos : Real.cos θ = c := Real.cos_arccos h1 h2
  have hsin : 0 < Real.sin θ := by
    rw [hθ, Real.sin_arccos]
    apply Real.sqrt_pos.2
    nlinarith [abs_lt.1 hc, sq_abs c, abs_nonneg c]
  have := (w_sin θ k).1
  rw [hcos] at this
  have hb := abs_sin_nat_mul_le θ (k + 1)
  push_cast at hb
  rw [← this, abs_mul, abs_of_pos hsin] at hb
  have : |w c k| * Real.sin θ ≤ ((k : ℝ) + 1) * Real.sin θ := by
    simpa [abs_of_pos hsin] using hb
  exact le_of_mul_le_mul_right this hsin

theorem w_pm (c : ℝ) (hc : c ^ 2 = 1) (k : ℕ) : w c k = c ^ k * (k + 1) ∧ w c (k + 1) = c ^ (k + 1) * (k + 2) := by
  induction k with
  | zero => refine ⟨by simp [w], by simp [w]; ring⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by push_cast; rw [h2]; ring, ?_⟩
    show 2 * c * w c (k + 1) - w c k = _
    rw [h1, h2]
    have : c ^ (k + 2) = c ^ k * c ^ 2 := by ring
    have h3 : c ^ (k + 1 + 1) * (((k + 1 : ℕ) : ℝ) + 2) = c ^ k * c ^ 2 * ((k : ℝ) + 3) := by
      push_cast; rw [← this]; ring
    rw [h3, hc]
    have h4 : c ^ (k + 1) = c ^ k * c := by ring
    rw [h4]
    have h5 : 2 * c * (c ^ k * c * ((k : ℝ) + 2)) = 2 * c ^ k * (c ^ 2) * ((k : ℝ) + 2) := by ring
    rw [h5, hc]; ring

theorem w_abs_le (c : ℝ) (hc : |c| ≤ 1) (k : ℕ) : |w c k| ≤ k + 1 := by
  rcases lt_or_eq_of_le hc with h | h
  · exact w_abs_le_interior c h k
  · have hc2 : c ^ 2 = 1 := by rw [← sq_abs, h]; norm_num
    rw [(w_pm c hc2 k).1, abs_mul, abs_pow, h]
    simp [abs_of_nonneg (by positivity : (0:ℝ) ≤ (k:ℝ) + 1)]


/-! ## Operator part: a self-adjoint T with ‖T‖ ≤ 2√l gives ‖S_k‖ ≤ (k+1) √l^k -/

/-- scalar form of the prime-power recurrence: u_0 = 1, u_1 = x, u_{k+2} = x u_{k+1} - l u_k -/
def u (l x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | (k + 2) => x * u l x (k + 1) - l * u l x k

theorem u_eq (l : ℝ) (hl : 0 < l) (x : ℝ) (k : ℕ) :
    u l x k = Real.sqrt l ^ k * w (x / (2 * Real.sqrt l)) k ∧
    u l x (k + 1) = Real.sqrt l ^ (k + 1) * w (x / (2 * Real.sqrt l)) (k + 1) := by
  have hs : 0 < Real.sqrt l := Real.sqrt_pos.2 hl
  have hs2 : Real.sqrt l ^ 2 = l := Real.sq_sqrt hl.le
  have hx : x = 2 * Real.sqrt l * (x / (2 * Real.sqrt l)) := by field_simp
  induction k with
  | zero => refine ⟨by simp [u, w], ?_⟩; simp only [u, w]; rw [pow_one]; field_simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h2, ?_⟩
    show x * u l x (k + 1) - l * u l x k = _
    rw [h1, h2]
    show _ = Real.sqrt l ^ (k + 1 + 1) * (2 * (x / (2 * Real.sqrt l)) * w (x / (2 * Real.sqrt l)) (k + 1)
        - w (x / (2 * Real.sqrt l)) k)
    set c := x / (2 * Real.sqrt l)
    linear_combination (Real.sqrt l ^ (k + 1) * w c (k + 1)) * hx - (Real.sqrt l ^ k * w c k) * hs2.symm

theorem u_abs_le (l : ℝ) (hl : 0 < l) (x : ℝ) (hx : |x| ≤ 2 * Real.sqrt l) (k : ℕ) :
    |u l x k| ≤ (k + 1) * Real.sqrt l ^ k := by
  have hs : 0 < Real.sqrt l := Real.sqrt_pos.2 hl
  have hc : |x / (2 * Real.sqrt l)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt l), div_le_one (by positivity)]; exact hx
  rw [(u_eq l hl x k).1, abs_mul, abs_pow, abs_of_pos hs]
  calc Real.sqrt l ^ k * |w (x / (2 * Real.sqrt l)) k| ≤ Real.sqrt l ^ k * ((k : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (w_abs_le _ hc k) (by positivity)
    _ = _ := by ring

open Module in
/-- the operator recurrence S_0 = 1, S_1 = T, S_{k+2} = T S_{k+1} - l S_k -/
noncomputable def S {E : Type*} [AddCommGroup E] [Module ℂ E] (l : ℝ) (T : E →ₗ[ℂ] E) : ℕ → (E →ₗ[ℂ] E)
  | 0 => LinearMap.id
  | 1 => T
  | (k + 2) => T ∘ₗ S l T (k + 1) - (l : ℂ) • S l T k

section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem S_eigen (l : ℝ) (T : E →ₗ[ℂ] E) (v : E) (μ : ℝ) (hv : T v = (μ : ℂ) • v) (k : ℕ) :
    S l T k v = (u l μ k : ℂ) • v ∧ S l T (k + 1) v = (u l μ (k + 1) : ℂ) • v := by
  induction k with
  | zero => exact ⟨by simp [S, u], by simpa [S, u] using hv⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h2, ?_⟩
    show (T ∘ₗ S l T (k + 1) - (l : ℂ) • S l T k) v = _
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, h1, h2, map_smul, hv]
    simp only [u]; push_cast
    rw [smul_smul, smul_smul, ← sub_smul]; congr 1; ring

theorem S_norm_le (l : ℝ) (hl : 0 < l) (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric)
    (hb : ∀ f : E, ‖T f‖ ≤ 2 * Real.sqrt l * ‖f‖) (k : ℕ) (f : E) :
    ‖S l T k f‖ ≤ ((k : ℝ) + 1) * Real.sqrt l ^ k * ‖f‖ := by
  set n := Module.finrank ℂ E with hn
  set b := hT.eigenvectorBasis (n := n) rfl with hbdef
  have hmu : ∀ i, |hT.eigenvalues (n := n) rfl i| ≤ 2 * Real.sqrt l := by
    intro i
    have h := hb (b i)
    rw [hbdef, hT.apply_eigenvectorBasis, norm_smul, b.orthonormal.1 i] at h
    simpa [Complex.norm_real] using h
  set B : ℝ := ((k : ℝ) + 1) * Real.sqrt l ^ k with hB
  have hB0 : 0 ≤ B := by positivity
  have hdiag : ∀ i, S l T k (b i) = (u l (hT.eigenvalues (n := n) rfl i) k : ℂ) • b i := fun i =>
    (S_eigen l T (b i) _ (hT.apply_eigenvectorBasis rfl i) k).1
  -- coefficients
  set c : Fin n → ℂ := fun i => (b.repr f).ofLp i with hc
  have hf : f = ∑ i, c i • b i := (b.sum_repr f).symm
  have hSf : S l T k f = ∑ i, (c i * (u l (hT.eigenvalues (n := n) rfl i) k : ℂ)) • b i := by
    conv_lhs => rw [hf]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, hdiag, smul_smul]
  have hinner : ∀ (a : Fin n → ℂ) (i : Fin n), inner ℂ (b i) (∑ j, a j • b j) = a i := by
    intro a i
    rw [inner_sum]
    simp only [inner_smul_right, orthonormal_iff_ite.1 b.orthonormal]
    simp
  have hnormsq : ∀ (a : Fin n → ℂ), ‖∑ j, a j • b j‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
    intro a
    rw [← b.sum_sq_norm_inner_right]
    exact (Finset.sum_congr rfl (fun i _ => by rw [hinner])).symm
  have h1 : ‖S l T k f‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 * |u l (hT.eigenvalues (n := n) rfl i) k| ^ 2 := by
    rw [hSf, hnormsq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖f‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
    have := hnormsq c
    rwa [← hf] at this
  have h3 : ‖S l T k f‖ ^ 2 ≤ (B * ‖f‖) ^ 2 := by
    rw [h1, mul_pow, h2, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have := u_abs_le l hl _ (hmu i) k
    have h4 : |u l (hT.eigenvalues (n := n) rfl i) k| ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) this 2
    nlinarith [sq_nonneg ‖c i‖]
  exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq h3 (by positivity)) |>.trans (by rw [hB])

/-- admissible indices: odd and prime to p -/
def Adm (p n : ℕ) : Prop := Odd n ∧ ¬ p ∣ n

theorem Adm_mul_left {p m n : ℕ} (h : Adm p (m * n)) : Adm p m :=
  ⟨Odd.of_dvd_nat h.1 (dvd_mul_right m n), fun hd => h.2 (dvd_mul_of_dvd_left hd n)⟩

theorem Adm_mul_right {p m n : ℕ} (h : Adm p (m * n)) : Adm p n :=
  ⟨Odd.of_dvd_nat h.1 (dvd_mul_left n m), fun hd => h.2 (dvd_mul_of_dvd_right hd m)⟩

theorem Adm_of_pow {p l k : ℕ} (hk : 0 < k) (h : Adm p (l ^ k)) : Adm p l :=
  ⟨Odd.of_dvd_nat h.1 (dvd_pow_self l hk.ne'), fun hd => h.2 (dvd_pow hd hk.ne')⟩

/-- T (l^k) is the operator recurrence S_k, given the Hecke relations -/
theorem T_pow_eq_S (T : ℕ → E →ₗ[ℂ] E) (l : ℕ)
    (h1 : T 1 = LinearMap.id)
    (hrec : ∀ k : ℕ, T (l ^ (k + 2)) = T l ∘ₗ T (l ^ (k + 1)) - (l : ℂ) • T (l ^ k)) (k : ℕ) :
    T (l ^ k) = S (l : ℝ) (T l) k ∧ T (l ^ (k + 1)) = S (l : ℝ) (T l) (k + 1) := by
  induction k with
  | zero => exact ⟨by simpa [S] using h1, by simp [S]⟩
  | succ k ih =>
    obtain ⟨a, b⟩ := ih
    refine ⟨b, ?_⟩
    show _ = T l ∘ₗ S (l : ℝ) (T l) (k + 1) - (((l : ℝ) : ℂ)) • S (l : ℝ) (T l) k
    rw [← a, ← b]; push_cast; exact hrec k

/-- STAGE A4l. Reduction of Lemma 3.2 to the prime case (abstract form).
Hypotheses on a family T_n of operators on a finite-dimensional complex inner product space E:
T_1 = 1; T_{mn} = T_m T_n for coprime admissible m, n; the prime-power recurrence
T_{l^{k+2}} = T_l T_{l^{k+1}} - l T_{l^k}; T_l self-adjoint for admissible primes l; and the prime case
‖T_l f‖ ≤ 2 √l ‖f‖ (the Ramanujan-graph bound).  Conclusion: ‖T_n f‖ ≤ τ(n) √n ‖f‖ for admissible n. -/
theorem reduction (p : ℕ) (T : ℕ → E →ₗ[ℂ] E)
    (h1 : T 1 = LinearMap.id)
    (hmul : ∀ m n, Adm p m → Adm p n → Nat.Coprime m n → T (m * n) = T m ∘ₗ T n)
    (hrec : ∀ l, l.Prime → Adm p l → ∀ k : ℕ,
      T (l ^ (k + 2)) = T l ∘ₗ T (l ^ (k + 1)) - (l : ℂ) • T (l ^ k))
    (hsymm : ∀ l, l.Prime → Adm p l → (T l).IsSymmetric)
    (hprime : ∀ l, l.Prime → Adm p l → ∀ f : E, ‖T l f‖ ≤ 2 * Real.sqrt l * ‖f‖) :
    ∀ n, Adm p n → ∀ f : E,
      ‖T n f‖ ≤ ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) * Real.sqrt n * ‖f‖ := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => intro h; exact absurd h.1 (by simp)
  | one =>
    intro _ f
    rw [h1]
    simp
  | prime_pow l k hlp hk =>
    intro hA f
    have hl := Adm_of_pow hk hA
    have hS := (T_pow_eq_S T l h1 (hrec l hlp hl) k).1
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hlp.pos
    have := S_norm_le (l : ℝ) hl0 (T l) (hsymm l hlp hl) (hprime l hlp hl) k f
    rw [hS, ArithmeticFunction.sigma_zero_apply_prime_pow hlp]
    have e : Real.sqrt ((l ^ k : ℕ) : ℝ) = Real.sqrt l ^ k := by
      push_cast; rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      rw [← mul_pow, Real.mul_self_sqrt hl0.le]
    rw [e]; push_cast
    exact this
  | coprime a b ha hb hab iha ihb =>
    intro hA f
    have hAa := Adm_mul_left hA
    have hAb := Adm_mul_right hA
    rw [hmul a b hAa hAb hab]
    simp only [LinearMap.comp_apply]
    have e1 := iha hAa (T b f)
    have e2 := ihb hAb f
    have hm : ((ArithmeticFunction.sigma 0 (a * b) : ℕ) : ℝ)
        = ((ArithmeticFunction.sigma 0 a : ℕ) : ℝ) * ((ArithmeticFunction.sigma 0 b : ℕ) : ℝ) := by
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab]; push_cast; rfl
    have hsq : Real.sqrt ((a * b : ℕ) : ℝ) = Real.sqrt a * Real.sqrt b := by
      push_cast; exact Real.sqrt_mul (by positivity) _
    rw [hm, hsq]
    have ha0 : (0 : ℝ) ≤ ((ArithmeticFunction.sigma 0 a : ℕ) : ℝ) * Real.sqrt a := by positivity
    calc ‖T a (T b f)‖ ≤ ((ArithmeticFunction.sigma 0 a : ℕ) : ℝ) * Real.sqrt a * ‖T b f‖ := e1
      _ ≤ ((ArithmeticFunction.sigma 0 a : ℕ) : ℝ) * Real.sqrt a *
            (((ArithmeticFunction.sigma 0 b : ℕ) : ℝ) * Real.sqrt b * ‖f‖) :=
          mul_le_mul_of_nonneg_left e2 ha0
      _ = _ := by ring
end

end SectionA4l

#print axioms SectionA4l.reduction
#print axioms SectionA4l.S_norm_le
