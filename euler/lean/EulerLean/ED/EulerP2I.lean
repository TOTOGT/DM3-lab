import EulerP2H

/-!
# EulerP2I.lean : the combined representation on C[D₂ ⊥ D_p]   (UNREVIEWED, scratch; imports EulerP2H)

Functions F : D₂ → (A × A → ℂ), i.e. coefficient functions on D₂ × D_p, D_p = A ⊕ A^∨ (u,v).
  T_tot F (d) = e(q₂(d)) · T F(d)               [T = e(u⬝v) multiplication]
  S_tot F (d) = Σ_{d'} S₂(d,d') · S F(d')        [S₂ carries the phase -1 and 1/2; S carries phase +1 and 1/P²]
So the total phase is (-1)·(+1) = -1 = Gauss sum phase of D, total normalisation 1/(2P²) = 1/√|D|.
-/

namespace EulerP2G
variable (P : ℕ) [NeZero P]

abbrev W := A P × A P → ℂ
abbrev WD := D2 → W P

noncomputable def SL : W P →ₗ[ℂ] W P where
  toFun := Sact P
  map_add' f g := by
    funext w; simp [Sact, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext w
    simp only [Sact, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w' _; ring

noncomputable def TL : W P →ₗ[ℂ] W P where
  toFun := Tact P
  map_add' f g := by funext w; simp [Tact, mul_add]
  map_smul' c f := by funext w; simp [Tact]; ring

noncomputable def mact (M : Matrix D2 D2 ℂ) (F : WD P) : WD P :=
  fun d => ∑ d', M d d' • F d'

def pw (L : W P →ₗ[ℂ] W P) (F : WD P) : WD P := fun d => L (F d)

noncomputable def tens (M : Matrix D2 D2 ℂ) (L : W P →ₗ[ℂ] W P) (F : WD P) : WD P :=
  mact P M (pw P L F)

theorem mact_mul (M N : Matrix D2 D2 ℂ) (F : WD P) : mact P (M * N) F = mact P M (mact P N F) := by
  funext d
  simp only [mact, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]

theorem pw_mact (L : W P →ₗ[ℂ] W P) (M : Matrix D2 D2 ℂ) (F : WD P) :
    pw P L (mact P M F) = mact P M (pw P L F) := by
  funext d
  simp [pw, mact, map_sum, map_smul]

theorem tens_comp (M N : Matrix D2 D2 ℂ) (L K : W P →ₗ[ℂ] W P) (F : WD P) :
    tens P M L (tens P N K F) = tens P (M * N) (L ∘ₗ K) F := by
  unfold tens
  rw [pw_mact, ← mact_mul]
  rfl

theorem mact_one (F : WD P) : mact P 1 F = F := by
  funext d; simp [mact, Matrix.one_apply]

theorem tens_one (L : W P →ₗ[ℂ] W P) (F : WD P) : tens P 1 L F = pw P L F := by
  unfold tens; rw [mact_one]

/-- total operators -/
noncomputable def Stot (F : WD P) : WD P := tens P S2 (SL P) F
noncomputable def Ttot (F : WD P) : WD P := tens P T2 (TL P) F

/-- S_tot² = (1 ⊗ S²) : the pullback by -1 in the p-part, identity on D₂ -/
theorem Stot_sq (F : WD P) : Stot P (Stot P F) = fun d => (F d) ∘ negw P := by
  unfold Stot
  rw [tens_comp, S2_sq, tens_one]
  funext d
  simp [pw, SL, Sact_sq]

/-- the braid/Coxeter relation (S T)³ = S²  holds in the combined representation -/
theorem STtot_cubed (F : WD P) :
    Stot P (Ttot P (Stot P (Ttot P (Stot P (Ttot P F))))) = Stot P (Stot P F) := by
  unfold Stot Ttot
  simp only [tens_comp]
  have hM : S2 * (T2 * (S2 * (T2 * (S2 * T2)))) = S2 * S2 := by
    have := ST2_cubed
    rw [S2_sq]
    simpa [mul_assoc] using this
  have hL : SL P ∘ₗ (TL P ∘ₗ (SL P ∘ₗ (TL P ∘ₗ (SL P ∘ₗ TL P)))) = SL P ∘ₗ SL P := by
    apply LinearMap.ext; intro f
    have := ST_cubed P f
    simpa [opOf, SL, TL] using this
  rw [hM, hL]

theorem Ttot_sq (F : WD P) : Ttot P (Ttot P F) = fun d => (Tact P (Tact P (F d))) := by
  unfold Ttot
  rw [tens_comp, T2_sq, tens_one]
  funext d; simp [pw, TL]

theorem Tact_zero : Tact P (0 : W P) = 0 := by funext w; simp [Tact]

/-- zero basis vector e₀ ⊗ δ₀ -/
noncomputable def F0 : WD P := fun d => e0 d • delta0 P

theorem Ttot_F0 : Ttot P (F0 P) = F0 P := by
  funext d
  fin_cases d <;>
    simp (config := {decide := true}) [Ttot, tens, mact, pw, TL, F0, T2, e0, Matrix.diagonal,
      Fintype.sum_prod_type, Fin.sum_univ_two, Tact_delta0, Tact_zero]

theorem Stot_sq_F0 : Stot P (Stot P (F0 P)) = F0 P := by
  rw [Stot_sq]
  funext d
  have : (e0 d • delta0 P) ∘ negw P = e0 d • delta0 P := by
    have h := Sact_sq_delta0 P
    rw [Sact_sq] at h
    funext w; simpa [Function.comp] using congrArg (fun g => e0 d * g w) h
  simpa [F0] using this

/-- phases: Gauss sum of D = D₂ ⊥ D_p, normalised by √|D| = 2 P², equals (-1)(+1) = -1 -/
theorem gauss_total :
    ((∑ d : D2, sg (q2 d)) * (∑ w : A P × A P, e P (w.1 ⬝ᵥ w.2))) / (2 * (P : ℂ) ^ 2) = -1 := by
  rw [gauss2, gauss_hyp]
  have hP : (P : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast NeZero.ne P)
  have hP' : (P : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne P
  field_simp

end EulerP2G

#print axioms EulerP2G.mact_mul
#print axioms EulerP2G.pw_mact
#print axioms EulerP2G.tens_comp
#print axioms EulerP2G.Stot_sq
#print axioms EulerP2G.STtot_cubed
#print axioms EulerP2G.Ttot_sq
#print axioms EulerP2G.Ttot_F0
#print axioms EulerP2G.Stot_sq_F0
#print axioms EulerP2G.gauss_total
