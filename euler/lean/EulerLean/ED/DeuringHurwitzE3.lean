import Mathlib
import DeuringAut
import DeuringTorsion3
import DeuringHecke3Arithmetic
import DeuringGeomEnd
import DeuringGeomEnd2
import DeuringGeomEnd3
import DeuringHurwitzAction
import DeuringE4Link

/-!
# DeuringHurwitzE3.lean   (UNTESTED when written: CI is the only compiler)

Compatibility of the geometric integral Hurwitz ring action `hurAct` (`DeuringHurwitzAction`) on `E(F4)` with the
certified reduction `Mq` of `DeuringHecke3Arithmetic`:

  for every Hurwitz element `q = a + b i + d j + e c`,
  the matrix of `hurAct q` on `E(F4)` in the basis `(P3, Q3)` equals `Mq (2a - e, 2b - e, 2d - e, -e)`
  (doubled integer coordinates).

In particular, every element of the certified lists of Hurwitz units and of norm-three elements has its
`Mq`-matrix realized as the matrix of an actual additive endomorphism of Mathlib's `E(F4)` obtained from the ring
homomorphism `hurAct`.

## NOT proved here
That `hurAct q` is an algebraic endomorphism of degree `N(q)`, quaternion conjugation = duality, Hecke operators.
-/

open WeierstrassCurve WeierstrassCurve.Affine DeuringAut DeuringTorsion3 DeuringGeomEnd DeuringGeomEnd2
  DeuringGeomEnd3 DeuringHurwitzAction DeuringE4Link

namespace DeuringHurwitzE3

open DeuringHecke3Arithmetic

theorem coord_add : ∀ P Q : E4, coord (P + Q) = coord P + coord Q := by decide +kernel

def coordHom : E4 →+ ZMod 3 × ZMod 3 := AddMonoidHom.mk' coord coord_add

/-- `f ↦ coord (f x)` is additive in `f` -/
noncomputable def colHom (x : (E F4).Point) : AddMonoid.End (E F4).Point →+ ZMod 3 × ZMod 3 :=
  (coordHom.comp ptEquiv.toAddMonoidHom).comp (AddMonoidHom.mk' (fun f => f x) (fun _ _ => rfl))

theorem colHom_apply (x : (E F4).Point) (f : AddMonoid.End (E F4).Point) :
    colHom x f = coord (toE4 (f x)) := rfl

theorem colP1 : colHom (ofE4 P3) 1 = (1, 0) := by
  rw [colHom_apply]
  show coord (toE4 (ofE4 P3)) = _
  rw [toE4_ofE4]
  decide +kernel

theorem colQ1 : colHom (ofE4 Q3) 1 = (0, 1) := by
  rw [colHom_apply]
  show coord (toE4 (ofE4 Q3)) = _
  rw [toE4_ofE4]
  decide +kernel

theorem colP_of (f : AddMonoid.End (E F4).Point) (M : Mat2) (h : matOf f = M) :
    colHom (ofE4 P3) f = (M.a, M.c) := by
  rw [colHom_apply]
  have := congrArg (fun N : Mat2 => (N.a, N.c)) h
  exact this

theorem colQ_of (f : AddMonoid.End (E F4).Point) (M : Mat2) (h : matOf f = M) :
    colHom (ofE4 Q3) f = (M.b, M.d) := by
  rw [colHom_apply]
  have := congrArg (fun N : Mat2 => (N.b, N.d)) h
  exact this

theorem matOf_eq (f : AddMonoid.End (E F4).Point) :
    matOf f = ⟨(colHom (ofE4 P3) f).1, (colHom (ofE4 Q3) f).1, (colHom (ofE4 P3) f).2,
      (colHom (ofE4 Q3) f).2⟩ := rfl

/-- linear combination of the certified matrices -/
def Mlin (a b d e : ZMod 3) : Mat2 :=
  ⟨a + b * MI.a + d * MJ.a + e * MC.a, b * MI.b + d * MJ.b + e * MC.b,
   b * MI.c + d * MJ.c + e * MC.c, a + b * MI.d + d * MJ.d + e * MC.d⟩

theorem matOf_ev (a b d e : ℤ) :
    matOf (ev (aE (admI w_root)) (aE (admJ w_root)) (aE (admC w_root)) a b d e)
      = Mlin (a : ZMod 3) (b : ZMod 3) (d : ZMod 3) (e : ZMod 3) := by
  have hP : colHom (ofE4 P3)
      (ev (aE (admI w_root)) (aE (admJ w_root)) (aE (admC w_root)) a b d e)
      = a • ((1 : ZMod 3), (0 : ZMod 3)) + b • (MI.a, MI.c) + d • (MJ.a, MJ.c) + e • (MC.a, MC.c) := by
    unfold ev
    simp only [map_add, map_zsmul]
    rw [colP1, colP_of _ _ matOf_aE_I, colP_of _ _ matOf_aE_J, colP_of _ _ matOf_aE_C]
  have hQ : colHom (ofE4 Q3)
      (ev (aE (admI w_root)) (aE (admJ w_root)) (aE (admC w_root)) a b d e)
      = a • ((0 : ZMod 3), (1 : ZMod 3)) + b • (MI.b, MI.d) + d • (MJ.b, MJ.d) + e • (MC.b, MC.d) := by
    unfold ev
    simp only [map_add, map_zsmul]
    rw [colQ1, colQ_of _ _ matOf_aE_I, colQ_of _ _ matOf_aE_J, colQ_of _ _ matOf_aE_C]
  rw [matOf_eq, hP, hQ]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Mlin, Mat2.mk.injEq]
  simp only [zsmul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-! ## The certified reduction `Mq` in terms of `Mlin` -/

theorem cf_eq (x : ℤ) : cf x = 2 * (x : ZMod 3) := by
  unfold cf
  have h0 : 0 ≤ (2 * x) % 3 := Int.emod_nonneg _ (by norm_num)
  have h1 : (((2 * x) % 3).toNat : ZMod 3) = (((2 * x) % 3 : ℤ) : ZMod 3) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  rw [h1]
  have h2 := ZMod.intCast_mod (2 * x) 3
  simp only [Nat.cast_ofNat] at h2
  rw [h2]
  push_cast
  try ring

def mqz (t1 t2 t3 t4 : ZMod 3) : Mat2 :=
  ⟨t1 * 1 + t2 * MI.a + t3 * MJ.a + t4 * MK.a, t2 * MI.b + t3 * MJ.b + t4 * MK.b,
   t2 * MI.c + t3 * MJ.c + t4 * MK.c, t1 * 1 + t2 * MI.d + t3 * MJ.d + t4 * MK.d⟩

theorem Mq_eq (t : Q4) :
    Mq t = mqz (2 * (t.1 : ZMod 3)) (2 * (t.2.1 : ZMod 3)) (2 * (t.2.2.1 : ZMod 3))
      (2 * (t.2.2.2 : ZMod 3)) := by
  unfold Mq mqz
  simp only [cf_eq]

theorem mqz_eq : ∀ a b d e : ZMod 3,
    mqz (2 * (2 * a - e)) (2 * (2 * b - e)) (2 * (2 * d - e)) (2 * (-e)) = Mlin a b d e := by
  decide +kernel

/-! ## Main theorem -/

theorem hurAct_matrix (a b d e : ℤ) (q : Hur) (hq : q.1 = comb a b d e) :
    matOf (hurAct w_root q) = Mq (2 * a - e, 2 * b - e, 2 * d - e, -e) := by
  have h1 : hurAct w_root q
      = ev (aE (admI w_root)) (aE (admJ w_root)) (aE (admC w_root)) a b d e :=
    hurHom_comb _ _ _ _ a b d e q hq
  rw [h1, matOf_ev, Mq_eq]
  have h2 := mqz_eq (a : ZMod 3) (b : ZMod 3) (d : ZMod 3) (e : ZMod 3)
  push_cast
  exact h2.symm

theorem half_cast (x : ℤ) (h : x % 2 = 0) : (((x / 2 : ℤ)) : ℚ) = (x : ℚ) / 2 := by
  have h1 : x = 2 * (x / 2) := by omega
  have h2 : (x : ℚ) = 2 * ((x / 2 : ℤ) : ℚ) := by exact_mod_cast h1
  linarith

/-- every element with doubled coordinates `t` (all of one parity), e.g. every certified unit and every
certified norm-three quaternion, is realized by an element of the Hurwitz order whose geometric action on `E(F4)`
has matrix `Mq t`. -/
theorem hurAct_matrix_doubled (t : Q4)
    (hpar : t.1 % 2 = t.2.1 % 2 ∧ t.1 % 2 = t.2.2.1 % 2 ∧ t.1 % 2 = t.2.2.2 % 2) :
    ∃ q : Hur, q.1 = ⟨(t.1 : ℚ) / 2, (t.2.1 : ℚ) / 2, (t.2.2.1 : ℚ) / 2, (t.2.2.2 : ℚ) / 2⟩ ∧
      matOf (hurAct w_root q) = Mq t := by
  obtain ⟨t1, t2, t3, t4⟩ := t
  obtain ⟨h12, h13, h14⟩ := hpar
  simp only at h12 h13 h14
  have e1 : (t1 - t4) % 2 = 0 := by omega
  have e2 : (t2 - t4) % 2 = 0 := by omega
  have e3 : (t3 - t4) % 2 = 0 := by omega
  have hq : (comb ((t1 - t4) / 2) ((t2 - t4) / 2) ((t3 - t4) / 2) (-t4) : Quaternion ℚ)
      = ⟨(t1 : ℚ) / 2, (t2 : ℚ) / 2, (t3 : ℚ) / 2, (t4 : ℚ) / 2⟩ := by
    have c1 := half_cast _ e1
    have c2 := half_cast _ e2
    have c3 := half_cast _ e3
    ext <;> simp [comb] <;> push_cast at c1 c2 c3 ⊢ <;> linarith
  refine ⟨⟨comb ((t1 - t4) / 2) ((t2 - t4) / 2) ((t3 - t4) / 2) (-t4),
    ⟨_, _, _, _, rfl⟩⟩, hq, ?_⟩
  have := hurAct_matrix ((t1 - t4) / 2) ((t2 - t4) / 2) ((t3 - t4) / 2) (-t4)
    ⟨comb ((t1 - t4) / 2) ((t2 - t4) / 2) ((t3 - t4) / 2) (-t4), ⟨_, _, _, _, rfl⟩⟩ rfl
  have htup : (2 * ((t1 - t4) / 2) - -t4, 2 * ((t2 - t4) / 2) - -t4, 2 * ((t3 - t4) / 2) - -t4,
      - -t4) = (t1, t2, t3, t4) := by
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  rw [htup] at this
  exact this

end DeuringHurwitzE3

#print axioms DeuringHurwitzE3.matOf_ev
#print axioms DeuringHurwitzE3.cf_eq
#print axioms DeuringHurwitzE3.mqz_eq
#print axioms DeuringHurwitzE3.hurAct_matrix
#print axioms DeuringHurwitzE3.hurAct_matrix_doubled
