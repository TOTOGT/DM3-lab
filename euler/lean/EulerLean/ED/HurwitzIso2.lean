import Mathlib
import HurwitzIso
open Section71d EulerP2

noncomputable section

lemma sq_cast (p : ℕ) : (((p ^ 2 : ℕ) : ℚ)) = (((p : ℤ) ^ 2 : ℤ) : ℚ) := by push_cast; ring

lemma odd_smul_ZMod2 (n : ℤ) (hn : Odd n) (a : ZMod 2 × ZMod 2) : n • a = a := by
  obtain ⟨s, rfl⟩ := hn
  have h2z : (2 : ZMod 2) = 0 := by decide
  ext
  · simp; rw [h2z]; ring
  · simp; rw [h2z]; ring

section
variable (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2)) (hxy : x' ^ 2 + y' ^ 2 = -1)
include hp2 hxy

/-- `p²•w` with `w ∈ Lam 1` reduces to zero -/
lemma red_zero_of_p2 (w : Fin 4 → ℤ) (hw : w ∈ Lam 1) :
    red_p_sq p x' y' (toQ (((p : ℤ) ^ 2) • w)) = 0 := by
  have := Rhom_p2 p x' y' hp2 hxy ⟨w, hw⟩
  exact this

theorem Ghom_ker (hodd : Odd p) :
    (Ghom p x' y' hodd).ker = (Lam p).addSubgroupOf Sh := by
  ext ⟨m, hm⟩
  simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
  show (EulerLean.Hurwitz.phiSh ⟨m, hm⟩, (Rhom p x' y') (pHom p hodd ⟨m, hm⟩)) = 0 ↔ m ∈ Lam p
  rw [Prod.ext_iff]
  simp only [Prod.fst_zero, Prod.snd_zero]
  have hphi : EulerLean.Hurwitz.phiSh ⟨m, hm⟩ = phi2 m := rfl
  rw [hphi, phi2_ker hm]
  have hw : (1 - (p : ℤ) ^ 2) • m ∈ Lam 1 := (primary_decomp hodd m).2
  have hR : (Rhom p x' y') (pHom p hodd ⟨m, hm⟩) = red_p_sq p x' y' (toQ ((1 - (p : ℤ) ^ 2) • m)) := rfl
  rw [hR]
  constructor
  · rintro ⟨hm1, h0⟩
    rw [red_p_sq_ker_iff p hp2 x' y' hxy (QH_toQ hw)] at h0
    obtain ⟨y, hy, hyeq⟩ := h0
    obtain ⟨z', hz', rfl⟩ := QH_inv hy
    have : (1 - (p : ℤ) ^ 2) • m = (p : ℤ) ^ 2 • z' := by
      apply toQ_inj
      rw [hyeq, toQ_smul, sq_cast]
    have hm' : m = (p : ℤ) ^ 2 • (m + z') := by
      funext i
      have := congrFun this i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at this ⊢
      linarith
    exact Lam_eq_smul.mpr ⟨m + z', (Lam 1).add_mem hm1 hz', hm'⟩
  · intro hl
    refine ⟨Lam_le_Lam1 p hl, ?_⟩
    obtain ⟨m', hm', rfl⟩ := Lam_eq_smul.mp hl
    have hw' : (1 - (p : ℤ) ^ 2) • m' ∈ Lam 1 := (primary_decomp hodd m').2
    have : (1 - (p : ℤ) ^ 2) • ((p : ℤ) ^ 2 • m') = (p : ℤ) ^ 2 • ((1 - (p : ℤ) ^ 2) • m') := by
      rw [smul_comm]
    rw [this]
    exact red_zero_of_p2 p hp2 x' y' hxy _ hw'

theorem Ghom_surj (hodd : Odd p) : Function.Surjective (Ghom p x' y' hodd) := by
  rintro ⟨a, M⟩
  obtain ⟨m2, hm2, ha⟩ := phi2_surj_Sh a
  obtain ⟨x, hx, hM⟩ := red_p_sq_surj p hp2 x' y' hxy M
  obtain ⟨z, hz, rfl⟩ := QH_inv hx
  have hpodd : Odd ((p : ℤ) ^ 2) := by
    have : Odd (p : ℤ) := by exact_mod_cast hodd
    exact this.pow
  have hmS : (p : ℤ) ^ 2 • m2 + z ∈ Sh :=
    Sh.add_mem (Sh.zsmul_mem hm2 _) (Lam_le_Sh 1 hz)
  refine ⟨⟨(p : ℤ) ^ 2 • m2 + z, hmS⟩, ?_⟩
  have hu : (1 - (p : ℤ) ^ 2) • m2 - z ∈ Lam 1 :=
    (Lam 1).sub_mem (primary_decomp hodd m2).2 hz
  refine Prod.ext ?_ ?_
  · show phi2 ((p : ℤ) ^ 2 • m2 + z) = a
    rw [map_add, map_zsmul, ha, odd_smul_ZMod2 _ hpodd,
      (phi2_ker (Lam_le_Sh 1 hz)).mpr hz, add_zero]
  · show red_p_sq p x' y' (toQ ((1 - (p : ℤ) ^ 2) • ((p : ℤ) ^ 2 • m2 + z))) = M
    have e : (1 - (p : ℤ) ^ 2) • ((p : ℤ) ^ 2 • m2 + z) =
        z + (p : ℤ) ^ 2 • ((1 - (p : ℤ) ^ 2) • m2 - z) := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply]; ring
    rw [e, toQ_add, red_p_sq_add p x' y' (QH_toQ hz) (QH_toQ ((Lam 1).zsmul_mem hu _)), hM,
      red_zero_of_p2 p hp2 x' y' hxy _ hu, add_zero]

/-- **Combined additive equivalence** `Sh/Lam p ≃+ (ℤ/2)² × M₂(ℤ/p²)`. -/
def Dequiv (hodd : Odd p) :
    (Sh ⧸ (Lam p).addSubgroupOf Sh) ≃+ (ZMod 2 × ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) :=
  (QuotientAddGroup.quotientAddEquivOfEq (Ghom_ker p hp2 x' y' hxy hodd).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (Ghom_surj p hp2 x' y' hxy hodd))

theorem Dequiv_mk (hodd : Odd p) (m : Sh) :
    Dequiv p hp2 x' y' hxy hodd (QuotientAddGroup.mk m) = Ghom p x' y' hodd m := rfl

end

#print axioms Ghom_ker
#print axioms Ghom_surj
#print axioms Dequiv
