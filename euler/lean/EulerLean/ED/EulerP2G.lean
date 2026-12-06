import Mathlib

/-!
# EulerP2G.lean : F4-F6, finite Fourier development on A = (ZMod P)^2, P = p^2 (P general with NeZero P)
(UNREVIEWED, cloud-compiled only; scratch.  Depends only on Mathlib.)

Conventions.  e(n) := ZMod.stdAddChar n = exp(2 pi i n.val / P).  Pairing <x,y> = x ⬝ᵥ y on A = Fin 2 → ZMod P.
D = A × A with coordinates (u,v), q(u,v) = u⬝v / P, bilinear form B((u,v),(u',v')) = u⬝v' + u'⬝v.
F4  character orthogonality and |A| = P²
F5  partial Fourier transform in the second variable, forward/inverse, both inverse identities
F6  T f(u,v) = e(u⬝v) f(u,v);  S f(u,v) = P⁻² Σ e(-B) f.   On the partial-Fourier column (x,z):
      T acts by (x,z) ↦ (x, z - x)   = γ^{-T} for γ = [[1,1],[0,1]]
      S acts by (x,z) ↦ (-z, x)      = γ^{-T} for γ = [[0,-1],[1,0]]
    p-part Gauss sum Σ e(q) = P² (signature 0, phase 1).  The 2-primary component D₂ is NOT treated here.
-/

namespace EulerP2G
open scoped BigOperators

variable (P : ℕ) [NeZero P]

/-- the standard additive character `e(n) = exp(2πi n/P)` -/
noncomputable abbrev e (n : ZMod P) : ℂ := ZMod.stdAddChar (N := P) n

abbrev A := Fin 2 → ZMod P

theorem e_add (a b : ZMod P) : e P (a + b) = e P a * e P b := AddChar.map_add_eq_mul _ a b
theorem e_zero : e P 0 = 1 := AddChar.map_zero_eq_one _
theorem e_neg_mul (a : ZMod P) : e P a * e P (-a) = 1 := by
  rw [← e_add, add_neg_cancel, e_zero]

/-! ## F4 -/

theorem card_A : Fintype.card (A P) = P ^ 2 := by
  simp [A, Fintype.card_fun, ZMod.card]

theorem sum_zmod (b : ZMod P) : ∑ x : ZMod P, e P (x * b) = if b = 0 then (P : ℂ) else 0 := by
  have := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar (N := P))) b (ZMod.isPrimitive_stdAddChar P)
  simpa [ZMod.card] using this

theorem sum_pi2 {M : Type*} [AddCommMonoid M] (g : A P → M) :
    ∑ x : A P, g x = ∑ a : ZMod P, ∑ b : ZMod P, g ![a, b] := by
  have h := (piFinTwoEquiv fun _ : Fin 2 => ZMod P).symm.sum_comp (fun x : A P => g x)
  rw [← h, Fintype.sum_prod_type]
  rfl

/-- F4: character orthogonality on `A`:  Σ_x e(x⬝y) = P² · [y = 0] -/
theorem char_orth (y : A P) : ∑ x : A P, e P (x ⬝ᵥ y) = if y = 0 then ((P : ℂ) ^ 2) else 0 := by
  rw [sum_pi2]
  have h : ∀ a b : ZMod P, e P (![a, b] ⬝ᵥ y) = e P (a * y 0) * e P (b * y 1) := by
    intro a b
    simp [dotProduct, Fin.sum_univ_two, e_add]
  simp_rw [h, ← Finset.mul_sum, ← Finset.sum_mul, sum_zmod]
  by_cases h0 : y 0 = 0 <;> by_cases h1 : y 1 = 0
  · have : y = 0 := by ext i; fin_cases i <;> simp [h0, h1]
    simp [h0, h1, this]; ring
  · have : y ≠ 0 := fun h => h1 (by simp [h])
    simp [h0, h1, this]
  · have : y ≠ 0 := fun h => h0 (by simp [h])
    simp [h0, h1, this]
  · have : y ≠ 0 := fun h => h0 (by simp [h])
    simp [h0, h1, this]

/-- orthogonality of two characters: Σ_x e(x⬝y) e(-(x⬝y')) = P² [y = y'] -/
theorem char_orth2 (y y' : A P) :
    ∑ x : A P, e P (x ⬝ᵥ y) * e P (-(x ⬝ᵥ y')) = if y = y' then ((P : ℂ) ^ 2) else 0 := by
  have h : ∀ x : A P, e P (x ⬝ᵥ y) * e P (-(x ⬝ᵥ y')) = e P (x ⬝ᵥ (y - y')) := by
    intro x
    rw [← e_add, dotProduct_sub]; congr 1; ring
  simp_rw [h, char_orth, sub_eq_zero]

/-- normalized form: P⁻² Σ_x e(x⬝y) = [y = 0] -/
theorem char_orth_norm (y : A P) :
    ((P : ℂ) ^ 2)⁻¹ * ∑ x : A P, e P (x ⬝ᵥ y) = if y = 0 then 1 else 0 := by
  have hP : ((P : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast NeZero.ne P)
  rw [char_orth]; split_ifs <;> simp [hP]

/-! ## F5 : partial Fourier transform in the second variable -/

/-- forward: (Φ f)(x,z) = P⁻¹ Σ_v e(-(v⬝z)) f(x,v) -/
noncomputable def Phi (f : A P × A P → ℂ) : A P × A P → ℂ :=
  fun xz => (P : ℂ)⁻¹ * ∑ v : A P, e P (-(v ⬝ᵥ xz.2)) * f (xz.1, v)

/-- inverse: (Ψ g)(x,v) = P⁻¹ Σ_z e(v⬝z) g(x,z) -/
noncomputable def Psi (g : A P × A P → ℂ) : A P × A P → ℂ :=
  fun xv => (P : ℂ)⁻¹ * ∑ z : A P, e P (xv.2 ⬝ᵥ z) * g (xv.1, z)

theorem Psi_Phi (f : A P × A P → ℂ) : Psi P (Phi P f) = f := by
  funext ⟨x, v⟩
  have hP : (P : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne P
  simp only [Psi, Phi]
  have : ∀ z : A P, e P (v ⬝ᵥ z) * ((P : ℂ)⁻¹ * ∑ v' : A P, e P (-(v' ⬝ᵥ z)) * f (x, v'))
      = (P : ℂ)⁻¹ * ∑ v' : A P, (e P (z ⬝ᵥ v) * e P (-(z ⬝ᵥ v'))) * f (x, v') := by
    intro z
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v' _
    rw [dotProduct_comm v z, dotProduct_comm v' z]; ring
  simp_rw [this, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, char_orth2]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  field_simp

theorem Phi_Psi (g : A P × A P → ℂ) : Phi P (Psi P g) = g := by
  funext ⟨x, z⟩
  have hP : (P : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne P
  simp only [Psi, Phi]
  have : ∀ v : A P, e P (-(v ⬝ᵥ z)) * ((P : ℂ)⁻¹ * ∑ z' : A P, e P (v ⬝ᵥ z') * g (x, z'))
      = (P : ℂ)⁻¹ * ∑ z' : A P, (e P (v ⬝ᵥ z') * e P (-(v ⬝ᵥ z))) * g (x, z') := by
    intro v
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z' _
    ring
  simp_rw [this, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, char_orth2]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  field_simp

/-- F5: Φ is a linear equivalence with explicit inverse Ψ -/
noncomputable def PhiEquiv : (A P × A P → ℂ) ≃ₗ[ℂ] (A P × A P → ℂ) where
  toFun := Phi P
  invFun := Psi P
  left_inv := Psi_Phi P
  right_inv := Phi_Psi P
  map_add' f g := by
    funext xz; simp only [Phi, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext xz; simp only [Phi, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_; ring

-- normalisation is witnessed by the two inverse identities (no Plancherel claim).

/-! ## F6 : T and S on D = A × A, and their conjugates under Φ -/

/-- T f (u,v) = e(u⬝v) f(u,v) -/
noncomputable def Tact (f : A P × A P → ℂ) : A P × A P → ℂ :=
  fun uv => e P (uv.1 ⬝ᵥ uv.2) * f uv

/-- S f (u,v) = P⁻² Σ_{u',v'} e(-(u⬝v' + u'⬝v)) f(u',v') -/
noncomputable def Sact (f : A P × A P → ℂ) : A P × A P → ℂ :=
  fun uv => ((P : ℂ) ^ 2)⁻¹ * ∑ w : A P × A P, e P (-(uv.1 ⬝ᵥ w.2 + w.1 ⬝ᵥ uv.2)) * f w

/-- the transformation on columns (x,z): `col γ^{-T}` -/
def colT (xz : A P × A P) : A P × A P := (xz.1, xz.2 - xz.1)
def colS (xz : A P × A P) : A P × A P := (-xz.2, xz.1)

/-- T on the partial-Fourier side: (Φ T f)(x,z) = (Φ f)(x, z - x) -/
theorem Phi_T (f : A P × A P → ℂ) : Phi P (Tact P f) = Phi P f ∘ colT P := by
  funext ⟨x, z⟩
  simp only [Phi, Tact, colT, Function.comp]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_assoc, ← e_add, dotProduct_sub]
  congr 2
  rw [dotProduct_comm x v]; ring

/-- S on the partial-Fourier side: (Φ S f)(x,z) = (Φ f)(-z, x) -/
theorem Phi_S (f : A P × A P → ℂ) : Phi P (Sact P f) = Phi P f ∘ colS P := by
  funext ⟨x, z⟩
  have hP : (P : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne P
  simp only [Phi, Sact, colS, Function.comp]
  -- expand and exchange sums over v and w = (u',v')
  have step : ∀ v : A P,
      e P (-(v ⬝ᵥ z)) * (((P : ℂ) ^ 2)⁻¹ * ∑ w : A P × A P, e P (-(x ⬝ᵥ w.2 + w.1 ⬝ᵥ v)) * f w)
      = ((P : ℂ) ^ 2)⁻¹ * ∑ w : A P × A P,
          (e P (-(w.1 ⬝ᵥ v)) * e P (-(v ⬝ᵥ z))) * (e P (-(x ⬝ᵥ w.2)) * f w) := by
    intro v
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w _
    rw [show e P (-(x ⬝ᵥ w.2 + w.1 ⬝ᵥ v)) = e P (-(x ⬝ᵥ w.2)) * e P (-(w.1 ⬝ᵥ v)) by
      rw [← e_add]; congr 1; ring]
    ring
  simp_rw [step, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have step2 : ∀ w : A P × A P, ∑ v : A P,
      (e P (-(w.1 ⬝ᵥ v)) * e P (-(v ⬝ᵥ z))) * (e P (-(x ⬝ᵥ w.2)) * f w)
      = (∑ v : A P, e P (v ⬝ᵥ (-(w.1 + z)))) * (e P (-(x ⬝ᵥ w.2)) * f w) := by
    intro w
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← e_add, dotProduct_neg, dotProduct_add, dotProduct_comm w.1 v, dotProduct_comm v z]
    congr 2; ring
  simp_rw [step2, char_orth]
  -- only w.1 = -z survives
  have hsurv : ∀ w : A P × A P, (if -(w.1 + z) = 0 then ((P : ℂ) ^ 2) else 0) =
      if w.1 = -z then ((P : ℂ) ^ 2) else 0 := by
    intro w
    have : (-(w.1 + z) = 0) ↔ w.1 = -z := by
      constructor
      · intro h; have := neg_eq_zero.mp h; exact eq_neg_of_add_eq_zero_left this
      · intro h; rw [h]; simp
    simp only [this]
  simp_rw [hsurv, ite_mul, zero_mul]
  rw [Fintype.sum_prod_type]
  have hite : ∀ x1 : A P, ∑ x2 : A P, (if x1 = -z then ((P : ℂ) ^ 2) * (e P (-(x ⬝ᵥ x2)) * f (x1, x2)) else 0)
      = if x1 = -z then ∑ x2 : A P, ((P : ℂ) ^ 2) * (e P (-(x ⬝ᵥ x2)) * f (x1, x2)) else 0 := by
    intro x1; split_ifs <;> simp
  simp_rw [hite]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hP2 : ((P : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 hP
  rw [← Finset.mul_sum, ← mul_assoc ((P : ℂ) ^ 2)⁻¹]
  rw [inv_mul_cancel₀ hP2, one_mul]
  apply congrArg; apply Finset.sum_congr rfl; intro v' _
  rw [dotProduct_comm x v']

/-- Gauss sum of the p-part: Σ_{(u,v)} e(u⬝v) = P².  Equals |D|^{1/2} = P² with phase 1. -/
theorem gauss_hyp : ∑ w : A P × A P, e P (w.1 ⬝ᵥ w.2) = (P : ℂ) ^ 2 := by
  rw [Fintype.sum_prod_type]
  have : ∀ u : A P, ∑ v : A P, e P (u ⬝ᵥ v) = if u = 0 then ((P : ℂ) ^ 2) else 0 := by
    intro u
    simp_rw [dotProduct_comm u]; exact char_orth P u
  simp_rw [this]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-! ### the column action is `γ^{-T}` (not `γ^{-1}`) -/

/-- the action of an integer matrix `M` on a column `(x,z)` of vectors of `A` -/
def act (M : Matrix (Fin 2) (Fin 2) ℤ) (xz : A P × A P) : A P × A P :=
  (M 0 0 • xz.1 + M 0 1 • xz.2, M 1 0 • xz.1 + M 1 1 • xz.2)

def gT : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]
def gS : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]

/-- `M = γ^{-T}` is characterised by `γᵀ * M = 1`; for γ = T this is `[[1,0],[-1,1]]` -/
theorem colT_matrix : (gT).transpose * !![1, 0; -1, 1] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gT, Matrix.mul_apply, Fin.sum_univ_two]

theorem colS_matrix : (gS).transpose * !![0, -1; 1, 0] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gS, Matrix.mul_apply, Fin.sum_univ_two]

theorem colT_eq_act (xz : A P × A P) : colT P xz = act P !![1, 0; -1, 1] xz := by
  simp [colT, act, sub_eq_add_neg, add_comm]

theorem colS_eq_act (xz : A P × A P) : colS P xz = act P !![0, -1; 1, 0] xz := by
  simp [colS, act]

/-- `γ^{-1}` would give a different map: for T it is `(x,z) ↦ (x - z, z)`, which is not `colT` -/
theorem colT_ne_inv_action (hP : 1 < P) : ∃ xz : A P × A P, colT P xz ≠ act P !![1, -1; 0, 1] xz := by
  haveI : Fact (1 < P) := ⟨hP⟩
  refine ⟨(fun _ => 1, fun _ => 1), ?_⟩
  intro h
  have := congrArg (fun q => q.1 0) h
  simp [colT, act] at this

end EulerP2G

#print axioms EulerP2G.card_A
#print axioms EulerP2G.sum_zmod
#print axioms EulerP2G.char_orth
#print axioms EulerP2G.char_orth2
#print axioms EulerP2G.char_orth_norm
#print axioms EulerP2G.Psi_Phi
#print axioms EulerP2G.Phi_Psi
#print axioms EulerP2G.PhiEquiv
#print axioms EulerP2G.Phi_T
#print axioms EulerP2G.Phi_S
#print axioms EulerP2G.gauss_hyp
#print axioms EulerP2G.colT_matrix
#print axioms EulerP2G.colS_matrix
#print axioms EulerP2G.colT_eq_act
#print axioms EulerP2G.colS_eq_act
#print axioms EulerP2G.colT_ne_inv_action
