import EulerP2I

/-!
# EulerP2J.lean : F7 (scratch, UNREVIEWED, cloud-compiled only; imports EulerP2I)
Obligations O1-O7 of the F7 scaffold, with the nine scaffold statements unchanged and each one proved (no placeholders).
  rhoP  γ := Φ ∘ (pullback by γᵀ) ∘ Ψ         (one transpose; no word / generation theorem needed)
  rho2  : SL₂(𝔽₂) → M₄(ℂ)  by the explicit six-element table
  rhoTot: the combined action on D₂ ⊗ D_p-functions, scalarisation (trivial character) on F0 = e₀ ⊗ δ₀.
NOT proved here (kept OPEN): the identification of the actual lattice discriminant form with D₂ ⊥ D_p,
the analytic theta transformation, and word coverage / generation of SL₂(ℤ) by S, T.
-/

namespace EulerP2G
variable (P : ℕ) [NeZero P]

noncomputable def rhoP (γ : Matrix (Fin 2) (Fin 2) ℤ) (f : W P) : W P :=
  Phi P (pullM P γ.transpose (Psi P f))

def deltaAt (w0 : A P × A P) : W P := fun w => if w = w0 then (1 : ℂ) else 0

theorem rhoP_mul (γ δ : Matrix (Fin 2) (Fin 2) ℤ) (f : W P) :
    rhoP P (γ * δ) f = rhoP P γ (rhoP P δ f) := by
  unfold rhoP
  rw [Psi_Phi, ← pullM_mul]

theorem rhoP_T : rhoP P gT = Tact P := by
  funext f
  have h := Psi_T' P f
  unfold rhoP
  have h2 : pullM P gT.transpose (Psi P f) = Psi P (Tact P f) := by rw [h]; rfl
  rw [h2, Phi_Psi]

theorem rhoP_S : rhoP P gS = Sact P := by
  funext f
  have h := Psi_S' P f
  unfold rhoP
  have h2 : pullM P gS.transpose (Psi P f) = Psi P (Sact P f) := by rw [h]; rfl
  rw [h2, Phi_Psi]

theorem phase_trivial (p : ℕ) (hP : P = p ^ 2) (x0 y0 : A P) (t : ZMod P) :
    e P (t * (((p : ZMod P) • x0) ⬝ᵥ ((p : ZMod P) • y0))) = 1 := by
  have h0 : ((p : ZMod P) * (p : ZMod P)) = 0 := by
    have : ((p : ZMod P) * (p : ZMod P)) = ((P : ℕ) : ZMod P) := by
      rw [hP]; push_cast; ring
    rw [this]; exact ZMod.natCast_self P
  have : ((p : ZMod P) • x0) ⬝ᵥ ((p : ZMod P) • y0) = 0 := by
    rw [smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, h0, zero_mul]
  rw [this, mul_zero, e_zero]


omit [NeZero P] in
/-- the integer scalar action on `A P` is the action of the cast scalar -/
theorem zsmul_A (n : ℤ) (x : A P) : n • x = (n : ZMod P) • x := by
  rw [← Int.cast_smul_eq_zsmul (ZMod P) n x]

theorem psi_delta (u0 v0 : A P) (X V : A P) :
    Psi P (deltaAt P (u0, v0)) (X, V) = (P : ℂ)⁻¹ * (if X = u0 then e P (V ⬝ᵥ v0) else 0) := by
  simp only [Psi, deltaAt, Prod.mk.injEq]
  congr 1
  by_cases hX : X = u0
  · simp only [hX, true_and, if_true]
    rw [Finset.sum_eq_single v0]
    · simp
    · intro z _ hz; simp [hz]
    · simp
  · simp [hX]

theorem rhoP_upper (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = 1) (hc : ((γ 1 0 : ℤ) : ZMod P) = 0)
    (u0 v0 : A P) :
    rhoP P γ (deltaAt P (u0, v0)) =
      e P (((γ 0 1 : ℤ) : ZMod P) * ((γ 1 1 : ℤ) : ZMod P) * (u0 ⬝ᵥ v0)) •
        deltaAt P (((γ 1 1 : ℤ) : ZMod P) • u0, ((γ 1 1 : ℤ) : ZMod P) • v0) := by
  have hP : (P : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne P
  set a : ZMod P := ((γ 0 0 : ℤ) : ZMod P) with ha
  set b : ZMod P := ((γ 0 1 : ℤ) : ZMod P) with hb
  set d : ZMod P := ((γ 1 1 : ℤ) : ZMod P) with hd
  have had : a * d = 1 := by
    have h := congrArg (Int.cast : ℤ → ZMod P) hdet
    rw [Matrix.det_fin_two] at h
    push_cast at h
    rw [hc] at h
    simpa using h
  have hda : d * a = 1 := by rw [mul_comm]; exact had
  funext ⟨x, w⟩
  simp only [rhoP, Phi, pullM, Function.comp, act, Matrix.transpose_apply, zsmul_A, hc, zero_smul, add_zero,
    psi_delta, Pi.smul_apply, smul_eq_mul]
  simp only [← ha, ← hb, ← hd]
  have hdel : deltaAt P (d • u0, d • v0) (x, w) = if x = d • u0 ∧ w = d • v0 then (1 : ℂ) else 0 := by
    simp [deltaAt, Prod.mk.injEq]
  rw [hdel]
  by_cases hx : x = d • u0
  · have hcond : a • x = u0 := by rw [hx, smul_smul, had, one_smul]
    subst hx
    simp only [if_pos hcond]
    have hterm : ∀ v : A P, e P (-(v ⬝ᵥ w)) * ((P : ℂ)⁻¹ * e P ((b • d • u0 + d • v) ⬝ᵥ v0))
        = (P : ℂ)⁻¹ * e P (b * d * (u0 ⬝ᵥ v0)) * e P (v ⬝ᵥ (d • v0 - w)) := by
      intro v
      have : -(v ⬝ᵥ w) + (b • d • u0 + d • v) ⬝ᵥ v0 = b * d * (u0 ⬝ᵥ v0) + v ⬝ᵥ (d • v0 - w) := by
        rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_sub,
          dotProduct_smul]
        simp only [smul_eq_mul]
        ring
      calc e P (-(v ⬝ᵥ w)) * ((P : ℂ)⁻¹ * e P ((b • d • u0 + d • v) ⬝ᵥ v0))
          = (P : ℂ)⁻¹ * (e P (-(v ⬝ᵥ w)) * e P ((b • d • u0 + d • v) ⬝ᵥ v0)) := by ring
        _ = (P : ℂ)⁻¹ * e P (-(v ⬝ᵥ w) + (b • d • u0 + d • v) ⬝ᵥ v0) := by rw [e_add]
        _ = _ := by rw [this, e_add]; ring
    rw [Finset.sum_congr rfl (fun v _ => hterm v), ← Finset.mul_sum, char_orth]
    by_cases hw : w = d • v0
    · simp only [hw, sub_self, if_true, true_and]
      field_simp
    · have : d • v0 - w ≠ 0 := fun h => hw (by rw [sub_eq_zero] at h; exact h.symm)
      simp [this, hw]
  · have hcond : ¬ (a • x = u0) := by
      intro h; apply hx
      rw [← h, smul_smul, hda, one_smul]
    simp [hcond, hx]


end EulerP2G

namespace EulerP2G
/-! ### relations of S₂, T₂ in cancellation form -/
theorem S2_S2' (x : Matrix D2 D2 ℂ) : S2 * (S2 * x) = x := by rw [← mul_assoc, S2_sq, one_mul]
theorem T2_T2' (x : Matrix D2 D2 ℂ) : T2 * (T2 * x) = x := by rw [← mul_assoc, T2_sq, one_mul]

theorem STST : S2 * (T2 * (S2 * T2)) = T2 * S2 := by
  have h := ST2_cubed
  have h2 : (S2 * T2) * (S2 * T2) * (S2 * T2) * (T2 * S2) = T2 * S2 := by rw [h, one_mul]
  simp only [mul_assoc, S2_sq, T2_T2', mul_one] at h2
  exact h2

theorem braid_TST : T2 * (S2 * T2) = S2 * (T2 * S2) := by
  have h := STST
  have : S2 * (S2 * (T2 * (S2 * T2))) = S2 * (T2 * S2) := by rw [h]
  rwa [S2_S2'] at this

theorem braid_TST' (x : Matrix D2 D2 ℂ) : T2 * (S2 * (T2 * x)) = S2 * (T2 * (S2 * x)) := by
  have h := congrArg (· * x) braid_TST
  simpa [mul_assoc] using h

abbrev SLF2 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)

def sI : SLF2 := 1
def sT : SLF2 := ⟨!![1, 1; 0, 1], by decide⟩
def sS : SLF2 := ⟨!![0, 1; 1, 0], by decide⟩
def sST : SLF2 := ⟨!![0, 1; 1, 1], by decide⟩
def sTS : SLF2 := ⟨!![1, 1; 1, 0], by decide⟩
def sSTS : SLF2 := ⟨!![1, 0; 1, 1], by decide⟩

def idx (g : SLF2) : Fin 6 :=
  if g = sI then 0 else if g = sT then 1 else if g = sS then 2 else
  if g = sST then 3 else if g = sTS then 4 else 5

/-- multiplication table of the six elements (row = left factor), indices as in `idx` -/
def mt : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![1, 0, 4, 5, 2, 3], ![2, 3, 0, 1, 5, 4],
    ![3, 2, 5, 4, 0, 1], ![4, 5, 1, 0, 3, 2], ![5, 4, 3, 2, 1, 0]]

theorem idx_mul : ∀ g h : SLF2, idx (g * h) = mt (idx g) (idx h) := by decide

noncomputable def tbl : Fin 6 → Matrix D2 D2 ℂ :=
  ![1, T2, S2, S2 * T2, T2 * S2, S2 * (T2 * S2)]

theorem tbl_mul : ∀ i j : Fin 6, tbl (mt i j) = tbl i * tbl j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [tbl, mt, mul_assoc, S2_sq, T2_sq, S2_S2', T2_T2', braid_TST, braid_TST']


noncomputable def rho2 (g : SLF2) : Matrix D2 D2 ℂ := tbl (idx g)

/-- (O5) multiplicativity on the six elements -/
theorem rho2_mul (g h : SLF2) : rho2 (g * h) = rho2 g * rho2 h := by
  unfold rho2; rw [idx_mul, tbl_mul]

/-- (O6) agreement with S₂,T₂ on the images of S,T (S ↦ [[0,1],[1,0]], T ↦ [[1,1],[0,1]]) -/
theorem rho2_T : rho2 ⟨!![1, 1; 0, 1], by decide⟩ = T2 := by
  have : idx ⟨!![1, 1; 0, 1], by decide⟩ = 1 := by decide
  unfold rho2; rw [this]; simp [tbl]
theorem rho2_S : rho2 ⟨!![0, 1; 1, 0], by decide⟩ = S2 := by
  have : idx ⟨!![0, 1; 1, 0], by decide⟩ = 2 := by decide
  unfold rho2; rw [this]; simp [tbl]

theorem upper_cases : ∀ g : SLF2, (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = 0 → idx g = 0 ∨ idx g = 1 := by
  decide

/-- (O7) the mod-2 upper-triangular subgroup {I, T} fixes e₀ -/
theorem rho2_upper_fix_e0 (g : SLF2) (hg : (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = 0) :
    (rho2 g).mulVec e0 = e0 := by
  unfold rho2
  rcases upper_cases g hg with h | h <;> rw [h]
  · simp [tbl]
  · simpa [tbl] using T2_fix_e0


/-! ## the combined action on  D₂ ⊗ D_p  and scalarisation with trivial character -/
variable (P : ℕ) [NeZero P]

noncomputable def rhoPL (γ : Matrix (Fin 2) (Fin 2) ℤ) : W P →ₗ[ℂ] W P :=
  (PhiEquiv P).toLinearMap ∘ₗ LinearMap.funLeft ℂ ℂ (act P γ.transpose) ∘ₗ (PhiEquiv P).symm.toLinearMap

theorem rhoPL_apply (γ : Matrix (Fin 2) (Fin 2) ℤ) (f : W P) : rhoPL P γ f = rhoP P γ f := rfl

theorem rhoPL_mul (γ δ : Matrix (Fin 2) (Fin 2) ℤ) : rhoPL P (γ * δ) = rhoPL P γ ∘ₗ rhoPL P δ := by
  apply LinearMap.ext; intro f
  simp only [LinearMap.comp_apply, rhoPL_apply]
  exact rhoP_mul P γ δ f

theorem rhoP_one (f : W P) : rhoP P 1 f = f := by
  unfold rhoP; rw [pullM_one, Phi_Psi]

abbrev SL2Z := Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- reduction mod 2 -/
def red2 : SL2Z →* SLF2 := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2))

/-- the combined action:  ρ(γ) = ρ₂(γ mod 2) ⊗ ρ_p(γ) on  F : D₂ → (A × A → ℂ) -/
noncomputable def rhoTot (γ : SL2Z) (F : WD P) : WD P := tens P (rho2 (red2 γ)) (rhoPL P γ.1) F

theorem rhoTot_mul (γ δ : SL2Z) (F : WD P) : rhoTot P (γ * δ) F = rhoTot P γ (rhoTot P δ F) := by
  unfold rhoTot
  rw [tens_comp, ← rho2_mul, ← rhoPL_mul, map_mul, Matrix.SpecialLinearGroup.coe_mul]

def sl2T : SL2Z := ⟨gT, by simp [gT, Matrix.det_fin_two_of]⟩
def sl2S : SL2Z := ⟨gS, by simp [gS, Matrix.det_fin_two_of]⟩

theorem red2_T : red2 sl2T = sT := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [red2, sl2T, gT, sT] <;> first | rfl | decide

theorem red2_S : red2 sl2S = sS := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [red2, sl2S, gS, sS] <;> first | rfl | decide

theorem rhoPL_T : rhoPL P gT = TL P := by
  apply LinearMap.ext; intro f
  rw [rhoPL_apply, rhoP_T]; rfl

theorem rhoPL_S : rhoPL P gS = SL P := by
  apply LinearMap.ext; intro f
  rw [rhoPL_apply, rhoP_S]; rfl

/-- generator agreement of the combined action with the audited `T_tot`, `S_tot` -/
theorem rhoTot_T (F : WD P) : rhoTot P sl2T F = Ttot P F := by
  unfold rhoTot Ttot
  have h : rho2 sT = T2 := rho2_T
  rw [red2_T, h]
  show tens P T2 (rhoPL P gT) F = tens P T2 (TL P) F
  rw [rhoPL_T]

theorem rhoTot_S (F : WD P) : rhoTot P sl2S F = Stot P F := by
  unfold rhoTot Stot
  have h : rho2 sS = S2 := rho2_S
  rw [red2_S, h]
  show tens P S2 (rhoPL P gS) F = tens P S2 (SL P) F
  rw [rhoPL_S]

/-- δ₀ is fixed by every ρ_p(γ) with c ≡ 0 (mod P), det = 1; the phase is e(bd · 0) = 1, derived from `rhoP_upper` -/
theorem rhoP_delta0 (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = 1) (hc : ((γ 1 0 : ℤ) : ZMod P) = 0) :
    rhoP P γ (delta0 P) = delta0 P := by
  have h := rhoP_upper P γ hdet hc 0 0
  have h0 : deltaAt P (0, 0) = delta0 P := by
    funext w; simp [deltaAt, delta0, Prod.ext_iff]
  simpa [h0, e_zero] using h

/-- SCALARISATION with trivial character, proved (not assumed): for every γ ∈ SL₂(ℤ) with c ≡ 0 mod 2 and mod P,
the combined action fixes `F0 = e₀ ⊗ δ₀`.  The two inputs are `rhoP_upper` (p-part, phase e(bd·0) = 1)
and `rho2_upper_fix_e0` (2-part, {I,T} fixes e₀). -/
theorem rhoTot_F0 (γ : SL2Z) (h2 : ((γ.1 1 0 : ℤ) : ZMod 2) = 0) (hP : ((γ.1 1 0 : ℤ) : ZMod P) = 0) :
    rhoTot P γ (F0 P) = F0 P := by
  have hdet : γ.1.det = 1 := γ.2
  have hg : ((red2 γ : SLF2) : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = 0 := by
    simpa [red2] using h2
  have hδ : rhoPL P γ.1 (delta0 P) = delta0 P := (rhoPL_apply P _ _).trans (rhoP_delta0 P γ.1 hdet hP)
  funext d
  have hfix := congrFun (rho2_upper_fix_e0 (red2 γ) hg) d
  simp only [Matrix.mulVec, dotProduct] at hfix
  simp only [rhoTot, tens, mact, pw, F0, map_smul, hδ, smul_smul]
  rw [← Finset.sum_smul, hfix]


theorem rho2_one : rho2 1 = 1 := by
  have : idx (1 : SLF2) = 0 := by decide
  unfold rho2; rw [this]; simp [tbl]

theorem rhoTot_one (F : WD P) : rhoTot P 1 F = F := by
  funext d
  have h1 : red2 (1 : SL2Z) = 1 := map_one red2
  simp only [rhoTot, tens, mact, pw, h1, rho2_one, Matrix.SpecialLinearGroup.coe_one, rhoPL_apply, rhoP_one,
    Matrix.one_apply]
  simp

/-- the line spanned by `F0` is pointwise fixed: the action on it is the scalar 1 -/
theorem rhoTot_F0_line (γ : SL2Z) (h2 : ((γ.1 1 0 : ℤ) : ZMod 2) = 0) (hP : ((γ.1 1 0 : ℤ) : ZMod P) = 0)
    (c : ℂ) : rhoTot P γ (c • F0 P) = c • F0 P := by
  have hdet : γ.1.det = 1 := γ.2
  have hg : ((red2 γ : SLF2) : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = 0 := by
    simpa [red2] using h2
  have hδ : rhoPL P γ.1 (delta0 P) = delta0 P := (rhoPL_apply P _ _).trans (rhoP_delta0 P γ.1 hdet hP)
  funext d
  have hfix := congrFun (rho2_upper_fix_e0 (red2 γ) hg) d
  simp only [Matrix.mulVec, dotProduct] at hfix
  simp only [rhoTot, tens, mact, pw, F0, Pi.smul_apply, map_smul, hδ, smul_smul]
  have : ∀ d' : D2, rho2 (red2 γ) d d' * (c * e0 d') = c * (rho2 (red2 γ) d d' * e0 d') := fun d' => by ring
  rw [← Finset.sum_smul]
  congr 1
  rw [Finset.sum_congr rfl (fun d' _ => this d'), ← Finset.mul_sum, hfix]

/-- non-vacuity / consistency: the hypotheses of `rhoTot_F0` hold for T, and the result agrees with the
independently audited `Ttot_F0` of EulerP2I -/
theorem rhoTot_T_F0 : rhoTot P sl2T (F0 P) = F0 P :=
  rhoTot_F0 P sl2T (by simp [sl2T, gT]) (by simp [sl2T, gT])

/-- the audited `Ttot_F0` of EulerP2I is re-derived independently from `rhoP_upper` and `rho2_upper_fix_e0` -/
theorem Ttot_F0_rederived : Ttot P (F0 P) = F0 P := by
  rw [← rhoTot_T]; exact rhoTot_T_F0 P

/-- consistency of (O2) and (O3): T acts on a delta function by the phase e(u⬝v), which is `rhoP_upper` for γ = T -/
theorem Tact_deltaAt (u0 v0 : A P) :
    Tact P (deltaAt P (u0, v0)) = e P (u0 ⬝ᵥ v0) • deltaAt P (u0, v0) := by
  have h := rhoP_upper P gT (by simp [gT, Matrix.det_fin_two_of]) (by simp [gT]) u0 v0
  rw [rhoP_T] at h
  simpa [gT] using h

end EulerP2G

#print axioms EulerP2G.rhoP
#print axioms EulerP2G.deltaAt
#print axioms EulerP2G.rhoP_mul
#print axioms EulerP2G.rhoP_T
#print axioms EulerP2G.rhoP_S
#print axioms EulerP2G.phase_trivial
#print axioms EulerP2G.zsmul_A
#print axioms EulerP2G.psi_delta
#print axioms EulerP2G.rhoP_upper
#print axioms EulerP2G.S2_S2'
#print axioms EulerP2G.T2_T2'
#print axioms EulerP2G.STST
#print axioms EulerP2G.braid_TST
#print axioms EulerP2G.braid_TST'
#print axioms EulerP2G.sI
#print axioms EulerP2G.sT
#print axioms EulerP2G.sS
#print axioms EulerP2G.sST
#print axioms EulerP2G.sTS
#print axioms EulerP2G.sSTS
#print axioms EulerP2G.idx
#print axioms EulerP2G.mt
#print axioms EulerP2G.idx_mul
#print axioms EulerP2G.tbl
#print axioms EulerP2G.tbl_mul
#print axioms EulerP2G.rho2
#print axioms EulerP2G.rho2_mul
#print axioms EulerP2G.rho2_T
#print axioms EulerP2G.rho2_S
#print axioms EulerP2G.upper_cases
#print axioms EulerP2G.rho2_upper_fix_e0
#print axioms EulerP2G.rhoPL
#print axioms EulerP2G.rhoPL_apply
#print axioms EulerP2G.rhoPL_mul
#print axioms EulerP2G.rhoP_one
#print axioms EulerP2G.red2
#print axioms EulerP2G.rhoTot
#print axioms EulerP2G.rhoTot_mul
#print axioms EulerP2G.sl2T
#print axioms EulerP2G.sl2S
#print axioms EulerP2G.red2_T
#print axioms EulerP2G.red2_S
#print axioms EulerP2G.rhoPL_T
#print axioms EulerP2G.rhoPL_S
#print axioms EulerP2G.rhoTot_T
#print axioms EulerP2G.rhoTot_S
#print axioms EulerP2G.rhoP_delta0
#print axioms EulerP2G.rhoTot_F0
#print axioms EulerP2G.rho2_one
#print axioms EulerP2G.rhoTot_one
#print axioms EulerP2G.rhoTot_F0_line
#print axioms EulerP2G.rhoTot_T_F0
#print axioms EulerP2G.Ttot_F0_rederived
#print axioms EulerP2G.Tact_deltaAt
