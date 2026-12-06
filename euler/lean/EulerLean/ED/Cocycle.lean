import Mathlib
open Matrix MatrixGroups

structure Cocycle (G X : Type*) [Group G] [MulAction G X] where
  j : G → X → ℂ
  mul : ∀ g h x, j (g * h) x = j g (h • x) * j h x
  one : ∀ x, j 1 x = 1

variable {G X V : Type*} [Group G] [MulAction G X] [AddCommGroup V] [Module ℂ V]

def Law (c : Cocycle G X) (ρ : G →* Module.End ℂ V) (Θ : X → V) (g : G) : Prop :=
  ∀ x, Θ (g • x) = c.j g x • ρ g (Θ x)

theorem Law.one' (c : Cocycle G X) (ρ : G →* Module.End ℂ V) (Θ : X → V) :
    Law c ρ Θ 1 := by
  intro x; simp [c.one, map_one]

theorem Law.mul' {c : Cocycle G X} {ρ : G →* Module.End ℂ V} {Θ : X → V} {g h : G}
    (hg : Law c ρ Θ g) (hh : Law c ρ Θ h) : Law c ρ Θ (g * h) := by
  intro x
  rw [mul_smul, hg (h • x), hh x, c.mul, map_mul, Module.End.mul_apply,
      map_smul, smul_smul]

theorem Law.inv' {c : Cocycle G X} {ρ : G →* Module.End ℂ V} {Θ : X → V} {g : G}
    (hg : Law c ρ Θ g) (hne : ∀ x, c.j g x ≠ 0) : Law c ρ Θ g⁻¹ := by
  intro x
  have h1 := hg (g⁻¹ • x)
  rw [smul_inv_smul] at h1
  have hj : c.j g (g⁻¹ • x) * c.j g⁻¹ x = 1 := by
    have := c.mul g g⁻¹ x
    simpa [c.one] using this.symm
  have hρ : ρ g⁻¹ (ρ g (Θ (g⁻¹ • x))) = Θ (g⁻¹ • x) := by
    rw [← Module.End.mul_apply, ← map_mul]; simp
  calc Θ (g⁻¹ • x) = (c.j g (g⁻¹ • x) * c.j g⁻¹ x) • Θ (g⁻¹ • x) := by rw [hj, one_smul]
    _ = c.j g⁻¹ x • ρ g⁻¹ (c.j g (g⁻¹ • x) • ρ g (Θ (g⁻¹ • x))) := by
        rw [map_smul, hρ, smul_smul, mul_comm]
    _ = c.j g⁻¹ x • ρ g⁻¹ (Θ x) := by rw [← h1]

theorem law_closure {c : Cocycle G X} {ρ : G →* Module.End ℂ V} {Θ : X → V}
    (hne : ∀ g x, c.j g x ≠ 0) {S : Set G} (hS : ∀ s ∈ S, Law c ρ Θ s)
    {g : G} (hg : g ∈ Subgroup.closure S) : Law c ρ Θ g := by
  induction hg using Subgroup.closure_induction with
  | mem s hs => exact hS s hs
  | one => exact Law.one' c ρ Θ
  | mul a b _ _ ha hb => exact ha.mul' hb
  | inv a _ ha => exact ha.inv' (hne a)

open ModularGroup in
theorem law_all_SL2Z [MulAction SL(2,ℤ) X] (c : Cocycle SL(2,ℤ) X) (ρ : SL(2,ℤ) →* Module.End ℂ V) (Θ : X → V)
    (hne : ∀ g x, c.j g x ≠ 0)
    (hS : Law c ρ Θ S) (hT : Law c ρ Θ T) (g : SL(2,ℤ)) :
    Law c ρ Θ g := by
  have hg : g ∈ Subgroup.closure ({S, T} : Set SL(2,ℤ)) := by
    simp [SpecialLinearGroup.SL2Z_generators]
  exact law_closure hne (by rintro s (rfl | rfl) <;> assumption) hg
#print axioms law_all_SL2Z
