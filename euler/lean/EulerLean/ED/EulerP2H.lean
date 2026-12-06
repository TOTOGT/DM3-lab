import EulerP2G

/-!
# EulerP2H.lean : F6 completion -- composition conventions, the 2-primary component, and the combination
(UNREVIEWED, cloud-compiled only; scratch.  Imports EulerP2G.)

Part A  pullback convention: arbitrary words in S,T.  The generator identities are Φ T = (Φ ∘ colT), Φ S = (Φ ∘ colS)
        with colT = act N(T), colS = act N(S) where  N [[a,b],[c,d]] = [[a,-c],[-b,d]]  (= ε γᵀ ε, ε = diag(1,-1)).
        N is an ANTI-homomorphism and pullback is a right action, so  ρ(γ) ↔ pullback by N(γ)  IS a homomorphism.
        The naive law "pullback by γ^{-T}" is false for words (proved below for γ = S T).
Part B  p-part relations  S⁴ = 1,  S² = (f ↦ f(-·)),  (S T)³ = S²,  T fixes δ₀,  S² fixes δ₀.
Part C  D₂ = (Z/2)²,  q = 0 at 0 and 1/2 elsewhere:  bilinear form, Gauss sum -1, S₂,T₂, relations.
Part D  combination  D = D₂ ⊥ D_p.
-/

namespace EulerP2G
variable (P : ℕ) [NeZero P]

/-! ## Part A : words -/

def Nmat (g : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![g 0 0, -g 1 0; -g 0 1, g 1 1]

theorem Nmat_mul (g h : Matrix (Fin 2) (Fin 2) ℤ) : Nmat (g * h) = Nmat h * Nmat g := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Nmat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem Nmat_one : Nmat 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Nmat]

theorem Nmat_T : Nmat gT = !![1, 0; -1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Nmat, gT]

theorem Nmat_S : Nmat gS = !![0, -1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Nmat, gS]

theorem act_one (xz : A P × A P) : act P 1 xz = xz := by
  simp [act]

theorem act_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) (xz : A P × A P) :
    act P (M * N) xz = act P M (act P N xz) := by
  simp only [act, Matrix.mul_apply, Fin.sum_univ_two, add_smul, mul_smul, smul_add, Prod.mk.injEq]
  constructor <;> abel

theorem Phi_T' (f : A P × A P → ℂ) : Phi P (Tact P f) = Phi P f ∘ act P (Nmat gT) := by
  rw [Phi_T, Nmat_T]; funext xz; simp [colT_eq_act]

theorem Phi_S' (f : A P × A P → ℂ) : Phi P (Sact P f) = Phi P f ∘ act P (Nmat gS) := by
  rw [Phi_S, Nmat_S]; funext xz; simp [colS_eq_act]

/-- evaluate a word (head = leftmost = applied last); `true` = S, `false` = T -/
noncomputable def opOf : List Bool → (A P × A P → ℂ) → (A P × A P → ℂ)
  | [] => id
  | b :: l => (if b then Sact P else Tact P) ∘ opOf l

def matOf : List Bool → Matrix (Fin 2) (Fin 2) ℤ
  | [] => 1
  | b :: l => (if b then gS else gT) * matOf l

/-- word law: for every word, Φ ∘ (operator) = Φ ∘ pullback by `N(product)` -/
theorem word_law (l : List Bool) (f : A P × A P → ℂ) :
    Phi P (opOf P l f) = Phi P f ∘ act P (Nmat (matOf l)) := by
  induction l with
  | nil => funext xz; simp [opOf, matOf, Nmat_one, act_one]
  | cons b l ih =>
    cases b
    · simp only [opOf, matOf, Function.comp_apply, Bool.false_eq_true, if_false]
      rw [Phi_T', ih]
      funext xz
      simp [Nmat_mul, act_mul]
    · simp only [opOf, matOf, Function.comp_apply, if_true]
      rw [Phi_S', ih]
      funext xz
      simp [Nmat_mul, act_mul]

theorem Phi_inj {f g : A P × A P → ℂ} (h : Phi P f = Phi P g) : f = g := by
  rw [← Psi_Phi P f, ← Psi_Phi P g, h]

/-- explicit comparison: Φ(S(T f)) = Φ f ∘ colT ∘ colS, and Φ(T(S f)) = Φ f ∘ colS ∘ colT -/
theorem Phi_ST (f : A P × A P → ℂ) :
    Phi P (Sact P (Tact P f)) = Phi P f ∘ colT P ∘ colS P := by
  rw [Phi_S, Phi_T]; rfl

theorem Phi_TS (f : A P × A P → ℂ) :
    Phi P (Tact P (Sact P f)) = Phi P f ∘ colS P ∘ colT P := by
  rw [Phi_T, Phi_S]; rfl

theorem colT_colS (xz : A P × A P) : colT P (colS P xz) = (-xz.2, xz.1 + xz.2) := by
  simp [colT, colS]

theorem colS_colT (xz : A P × A P) : colS P (colT P xz) = (xz.1 - xz.2, xz.1) := by
  simp [colT, colS]

/-- the naive law fails for words: `γ^{-T}` for γ = S T is `[[1,-1],[1,0]]`, characterised by γᵀ M = 1,
but Φ(S(T f)) is the pullback by `[[0,-1],[1,1]] = N(S T)` -/
theorem inv_transpose_ST : (gS * gT).transpose * !![1, -1; 1, 0] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gS, gT, Matrix.mul_apply, Fin.sum_univ_two]

theorem naive_law_fails (hP : 1 < P) :
    ∃ xz : A P × A P, act P (Nmat (gS * gT)) xz ≠ act P !![1, -1; 1, 0] xz := by
  haveI : Fact (1 < P) := ⟨hP⟩
  refine ⟨(fun _ => 0, fun _ => 1), ?_⟩
  intro h
  have := congrArg (fun q => q.2 0) h
  simp [act, Nmat, gS, gT] at this

/-! ## Part A' : the positive-sign transform Ψ and the genuine pullback representation -/

theorem Psi_T (f : A P × A P → ℂ) :
    Psi P (Tact P f) = Psi P f ∘ (fun xz => (xz.1, xz.2 + xz.1)) := by
  funext ⟨x, z⟩
  simp only [Psi, Tact, Function.comp]
  apply congrArg; apply Finset.sum_congr rfl; intro v _
  rw [add_dotProduct, e_add]; ring

theorem Psi_S (f : A P × A P → ℂ) :
    Psi P (Sact P f) = Psi P f ∘ (fun xz => (xz.2, -xz.1)) := by
  funext ⟨x, z⟩
  have hP : (P : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne P
  simp only [Psi, Sact, Function.comp]
  have step : ∀ v : A P,
      e P (z ⬝ᵥ v) * (((P : ℂ) ^ 2)⁻¹ * ∑ w : A P × A P, e P (-(x ⬝ᵥ w.2 + w.1 ⬝ᵥ v)) * f w)
      = ((P : ℂ) ^ 2)⁻¹ * ∑ w : A P × A P,
          (e P (-(w.1 ⬝ᵥ v)) * e P (z ⬝ᵥ v)) * (e P (-(x ⬝ᵥ w.2)) * f w) := by
    intro v
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w _
    rw [show e P (-(x ⬝ᵥ w.2 + w.1 ⬝ᵥ v)) = e P (-(x ⬝ᵥ w.2)) * e P (-(w.1 ⬝ᵥ v)) by
      rw [← e_add]; congr 1; ring]
    ring
  simp_rw [step, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have step2 : ∀ w : A P × A P, ∑ v : A P,
      (e P (-(w.1 ⬝ᵥ v)) * e P (z ⬝ᵥ v)) * (e P (-(x ⬝ᵥ w.2)) * f w)
      = (∑ v : A P, e P (v ⬝ᵥ (z - w.1))) * (e P (-(x ⬝ᵥ w.2)) * f w) := by
    intro w
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← e_add, dotProduct_sub, dotProduct_comm v z, dotProduct_comm v w.1]
    congr 2; ring
  simp_rw [step2, char_orth]
  have hsurv : ∀ w : A P × A P, (if z - w.1 = 0 then ((P : ℂ) ^ 2) else 0) =
      if w.1 = z then ((P : ℂ) ^ 2) else 0 := by
    intro w
    have : z - w.1 = 0 ↔ w.1 = z := by rw [sub_eq_zero, eq_comm]
    simp only [this]
  simp_rw [hsurv, ite_mul, zero_mul]
  rw [Fintype.sum_prod_type]
  have hite : ∀ x1 : A P, ∑ x2 : A P, (if x1 = z then ((P : ℂ) ^ 2) * (e P (-(x ⬝ᵥ x2)) * f (x1, x2)) else 0)
      = if x1 = z then ∑ x2 : A P, ((P : ℂ) ^ 2) * (e P (-(x ⬝ᵥ x2)) * f (x1, x2)) else 0 := by
    intro x1; split_ifs <;> simp
  simp_rw [hite]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hP2 : ((P : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 hP
  rw [← Finset.mul_sum, ← mul_assoc ((P : ℂ) ^ 2)⁻¹]
  rw [inv_mul_cancel₀ hP2, one_mul]
  apply congrArg; apply Finset.sum_congr rfl; intro v' _
  rw [neg_dotProduct]

theorem Psi_T' (f : A P × A P → ℂ) :
    Psi P (Tact P f) = Psi P f ∘ act P (gT).transpose := by
  rw [Psi_T]; funext xz; simp [act, gT, add_comm]

theorem Psi_S' (f : A P × A P → ℂ) :
    Psi P (Sact P f) = Psi P f ∘ act P (gS).transpose := by
  rw [Psi_S]; funext xz; simp [act, gS, sub_eq_add_neg]

/-- the genuine word law: Ψ ∘ (word) = Ψ ∘ pullback by the TRANSPOSE of the product, for every word -/
theorem word_law_Psi (l : List Bool) (f : A P × A P → ℂ) :
    Psi P (opOf P l f) = Psi P f ∘ act P (matOf l).transpose := by
  induction l with
  | nil => funext xz; simp [opOf, matOf, act_one]
  | cons b l ih =>
    cases b
    · simp only [opOf, matOf, Function.comp_apply, Bool.false_eq_true, if_false]
      rw [Psi_T', ih]
      funext xz
      simp [Matrix.transpose_mul, act_mul]
    · simp only [opOf, matOf, Function.comp_apply, if_true]
      rw [Psi_S', ih]
      funext xz
      simp [Matrix.transpose_mul, act_mul]

/-- pullback by a matrix is a right action: `U_M (U_N g) = U_{N M}`; hence `γ ↦ U_{γᵀ}` is a homomorphism -/
def pullM (M : Matrix (Fin 2) (Fin 2) ℤ) (g : A P × A P → ℂ) : A P × A P → ℂ := g ∘ act P M

theorem pullM_mul (γ δ : Matrix (Fin 2) (Fin 2) ℤ) (g : A P × A P → ℂ) :
    pullM P (γ * δ).transpose g = pullM P γ.transpose (pullM P δ.transpose g) := by
  funext xz
  simp [pullM, Matrix.transpose_mul, act_mul]

theorem pullM_one (g : A P × A P → ℂ) : pullM P (1 : Matrix (Fin 2) (Fin 2) ℤ).transpose g = g := by
  funext xz; simp [pullM, act_one]

/-- on delta basis functions the pullback by `M` is the pushforward by a left inverse `M'`:
for `γ ∈ SL₂`, `M = γᵀ` and `M' = (γ⁻¹)ᵀ = γ^{-T}`. -/
theorem pullM_delta (M M' : Matrix (Fin 2) (Fin 2) ℤ) (hM : M' * M = 1) (hM' : M * M' = 1)
    (c : A P × A P) :
    pullM P M (fun w => if w = c then (1 : ℂ) else 0) = fun w => if w = act P M' c then (1 : ℂ) else 0 := by
  funext w
  simp only [pullM, Function.comp]
  have h1 : act P M' (act P M w) = w := by rw [← act_mul, hM, act_one]
  have h2 : act P M (act P M' c) = c := by rw [← act_mul, hM', act_one]
  by_cases h : act P M w = c
  · have : w = act P M' c := by rw [← h, h1]
    rw [if_pos h, if_pos this]
  · have : w ≠ act P M' c := fun hw => h (by rw [hw, h2])
    rw [if_neg h, if_neg this]

/-! ## Part B : p-part relations -/

def negw (w : A P × A P) : A P × A P := (-w.1, -w.2)

theorem colS_colS (xz : A P × A P) : colS P (colS P xz) = negw P xz := by
  simp [colS, negw]

theorem Phi_neg (f : A P × A P → ℂ) : Phi P (f ∘ negw P) = Phi P f ∘ negw P := by
  funext ⟨x, z⟩
  simp only [Phi, Function.comp, negw]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (A P)) _ _ (fun v => ?_)
  simp [dotProduct_neg, neg_dotProduct]

/-- S² is the pullback by `-1`. -/
theorem Sact_sq (f : A P × A P → ℂ) : Sact P (Sact P f) = f ∘ negw P := by
  apply Phi_inj
  rw [Phi_S, Phi_S, Phi_neg]
  funext xz
  simp [Function.comp, colS_colS]

theorem Sact_four (f : A P × A P → ℂ) : Sact P (Sact P (Sact P (Sact P f))) = f := by
  rw [Sact_sq, Sact_sq]; funext w; simp [Function.comp, negw]

/-- (S T)³ = S² on the p-part (phase +1), via the word law and the matrix identity (ST)³ = S² = -1 -/
theorem ST_cubed (f : A P × A P → ℂ) :
    opOf P [true, false, true, false, true, false] f = opOf P [true, true] f := by
  apply Phi_inj
  rw [word_law, word_law]
  have : matOf [true, false, true, false, true, false] = matOf [true, true] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matOf, gS, gT, Matrix.mul_apply, Fin.sum_univ_two]
  rw [this]

/-- the delta function at the origin -/
noncomputable def delta0 (w : A P × A P) : ℂ := if w = 0 then 1 else 0

theorem Tact_delta0 : Tact P (delta0 P) = delta0 P := by
  funext w
  by_cases h : w = 0
  · subst h; simp [Tact, delta0]
  · simp [Tact, delta0, h]

theorem Sact_sq_delta0 : Sact P (Sact P (delta0 P)) = delta0 P := by
  rw [Sact_sq]; funext w
  by_cases h : w = 0
  · subst h; simp [delta0, negw]
  · have : negw P w ≠ 0 := by
      intro h'
      apply h
      simp only [negw, Prod.mk_eq_zero, neg_eq_zero] at h'
      exact Prod.ext h'.1 h'.2
    simp [Function.comp, delta0, h, this]

end EulerP2G

namespace EulerP2G

/-! ## Part C : the 2-primary component D₂ = (Z/2)², q(0) = 0, q(v) = 1/2 (v ≠ 0) -/

abbrev D2 := Fin 2 × Fin 2

/-- numerator of q over 2:  q(v) = q2(v)/2 mod 1 -/
def q2 (v : D2) : Fin 2 := if v = 0 then 0 else 1

/-- numerator of the polar form over 2 -/
def b2 (u v : D2) : Fin 2 := q2 (u + v) - q2 u - q2 v

/-- e(n/2) = (-1)^n -/
def sg (n : Fin 2) : ℂ := if n = 0 then 1 else -1

theorem b2_symm : ∀ u v : D2, b2 u v = b2 v u := by decide
theorem b2_self : ∀ v : D2, b2 v v = 0 := by decide
theorem b2_add_left : ∀ u u' v : D2, b2 (u + u') v = b2 u v + b2 u' v := by decide
theorem b2_nondeg : ∀ u : D2, (∀ v : D2, b2 u v = 0) → u = 0 := by decide
theorem q2_neg : ∀ v : D2, q2 (-v) = q2 v := by decide
/-- q(2v) = 4 q(v): here 2v = 0 and q(0) = 0 -/
theorem q2_twice : ∀ v : D2, q2 (v + v) = 0 := by decide

theorem q2_val : ∀ v : D2, q2 v = if v = 0 then 0 else 1 := by decide
theorem b2_val : ∀ u v : D2, b2 u v = if (u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v) then 1 else 0 := by decide

theorem sg_b2 (u v : D2) : sg (b2 u v) = if (u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v) then -1 else 1 := by
  rw [b2_val]; split_ifs <;> simp [sg]

theorem sg_q2 (v : D2) : sg (q2 v) = if v = 0 then 1 else -1 := by
  rw [q2_val]; split_ifs <;> simp [sg]

theorem sg_add (a b : Fin 2) : sg (a + b) = sg a * sg b := by
  fin_cases a <;> fin_cases b <;> simp [sg]

/-- the Gauss sum of D₂ is -2 = -|D₂|^{1/2}·1 ; normalised by √|D₂| = 2 it is -1 -/
theorem gauss2 : ∑ v : D2, sg (q2 v) = -2 := by
  simp only [sg_q2, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp (config := {decide := true})
  norm_num

theorem card_D2 : Fintype.card D2 = 4 := by simp

theorem gauss2_norm : (∑ v : D2, sg (q2 v)) / 2 = -1 := by
  rw [gauss2]; norm_num

/-- T₂ = diag(e(q(v))) -/
noncomputable def T2 : Matrix D2 D2 ℂ := Matrix.diagonal (fun v => if v = 0 then (1 : ℂ) else -1)

/-- S₂ = (Gauss-sum phase)/√|D| · (e(-b(u,v))), phase = conj(-1) = -1, √|D₂| = 2 -/
noncomputable def S2 : Matrix D2 D2 ℂ := Matrix.of fun u v => -(1 / 2 : ℂ) * (if (u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v) then -1 else 1)

set_option maxHeartbeats 2000000 in
theorem T2_sq : T2 * T2 = 1 := by
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp (config := {decide := true}) [T2, Matrix.mul_apply, Matrix.diagonal, Fintype.sum_prod_type, Fin.sum_univ_two]

set_option maxHeartbeats 2000000 in
theorem S2_sq : S2 * S2 = 1 := by
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp (config := {decide := true}) [S2, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem ST2_cubed : (S2 * T2) * (S2 * T2) * (S2 * T2) = 1 := by
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp (config := {decide := true}) [S2, T2, Matrix.mul_apply, Matrix.diagonal, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num

/-- the zero basis vector -/
noncomputable def e0 : D2 → ℂ := fun v => if v = 0 then 1 else 0

theorem T2_fix_e0 : T2.mulVec e0 = e0 := by
  funext u
  fin_cases u <;>
    simp (config := {decide := true}) [T2, e0, Matrix.mulVec, dotProduct, Matrix.diagonal, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem S2sq_fix_e0 : (S2 * S2).mulVec e0 = e0 := by
  rw [S2_sq, Matrix.one_mulVec]

/-- the three standard generators of Γ(2) act trivially: T², S T² S⁻¹ (S⁻¹ = S here), and -I = S² -/
theorem gamma2_gens_trivial :
    T2 * T2 = 1 ∧ S2 * (T2 * T2) * S2 = 1 ∧ S2 * S2 = 1 := by
  refine ⟨T2_sq, ?_, S2_sq⟩
  rw [T2_sq, mul_one, S2_sq]

end EulerP2G

#print axioms EulerP2G.Nmat_mul
#print axioms EulerP2G.act_mul
#print axioms EulerP2G.word_law
#print axioms EulerP2G.Phi_ST
#print axioms EulerP2G.Phi_TS
#print axioms EulerP2G.colT_colS
#print axioms EulerP2G.colS_colT
#print axioms EulerP2G.inv_transpose_ST
#print axioms EulerP2G.naive_law_fails
#print axioms EulerP2G.Psi_T
#print axioms EulerP2G.Psi_S
#print axioms EulerP2G.Psi_T'
#print axioms EulerP2G.Psi_S'
#print axioms EulerP2G.word_law_Psi
#print axioms EulerP2G.pullM_mul
#print axioms EulerP2G.pullM_one
#print axioms EulerP2G.pullM_delta
#print axioms EulerP2G.Phi_neg
#print axioms EulerP2G.Sact_sq
#print axioms EulerP2G.Sact_four
#print axioms EulerP2G.ST_cubed
#print axioms EulerP2G.Tact_delta0
#print axioms EulerP2G.Sact_sq_delta0
#print axioms EulerP2G.b2_symm
#print axioms EulerP2G.b2_self
#print axioms EulerP2G.b2_add_left
#print axioms EulerP2G.b2_nondeg
#print axioms EulerP2G.gauss2
#print axioms EulerP2G.gauss2_norm
#print axioms EulerP2G.T2_sq
#print axioms EulerP2G.S2_sq
#print axioms EulerP2G.ST2_cubed
#print axioms EulerP2G.T2_fix_e0
#print axioms EulerP2G.S2sq_fix_e0
#print axioms EulerP2G.gamma2_gens_trivial
