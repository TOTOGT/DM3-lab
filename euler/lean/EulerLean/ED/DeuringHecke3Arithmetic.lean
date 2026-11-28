import Mathlib
import DeuringAut
import DeuringTorsion3

/-!
# DeuringHecke3Arithmetic.lean   (UNTESTED when written: CI is the only compiler)

p = 7 context, l = 3.  Pure ARITHMETIC finite certificate: Hurwitz quaternions of norm 3, their 24 left unit
orbits, the reduction of the Hurwitz order mod 3 into `Mat2` (ZMod 3) built from the 3-torsion matrices of
`I, J, K` of `DeuringTorsion3`, and the kernels (lines of `(ZMod 3)^2`).

Quaternions are stored with DOUBLED integer coordinates `(2a, 2b, 2c, 2d)` (all of one parity); the norm is
`(t1^2 + t2^2 + t3^2 + t4^2) / 4`.  Division by 2 mod 3 is multiplication by 2.

## Proved here (if CI is green)
* `box_bound`: norm-3 and norm-1 doubled coordinates lie in `[-3, 3]`.
* `N3_eq`, `U_eq`: the filter of the box `[-3,3]^4` by (sum of squares = 12, resp. 4; all coordinates of one
  parity) is exactly the literal lists of 96 and 24 elements.
* `qmul_mem`, `act_free`: left multiplication by the 24 units preserves the norm-3 set and is free.
* `orbit_reps`: the 96 elements split into exactly 4 unit orbits (4 representatives, each element is `u * rep`,
  representatives pairwise in distinct orbits).
* `Mq_gen`: `Mq` of `-1, i, j, k, (-1-i-j-k)/2` equals `mat` of `Zel, Iel, Jel, Kel, Cel` on `E[3]`.
* `Mq_mul`: `Mq (u * q) = Mq u * Mq q` for units u and norm-3 q (and for unit-unit), `Mq_det_unit`, `Mq_det_N3`
  (det = reduced norm mod 3: 1 on units, 0 on norm 3), `Mq_ne_zero`.
* `ker_inv`: kernel of `Mq (u * q)` equals the kernel of `Mq q`.
* `orbit_ker`: the four orbit representatives have the four distinct lines of `(ZMod 3)^2`, every norm-3
  quaternion has the line of its orbit.

## NOT proved here
That `Mq q` is the action of a geometric endomorphism of `E` of degree 3, that its kernel is the kernel of an
isogeny, quaternion conjugation = duality, `deg = N`, Hecke operators on the 28 vertices, RPEigen.
The matrices are the ALGEBRAIC reduction of the Hurwitz order via the automorphism representation on E[3].
-/

open DeuringAut DeuringTorsion3

namespace DeuringHecke3Arithmetic

abbrev Q4 := Int × Int × Int × Int

def rng : List Int := [-3, -2, -1, 0, 1, 2, 3]

def box : List Q4 :=
  rng.flatMap fun a => rng.flatMap fun b => rng.flatMap fun c => rng.map fun d => (a, b, c, d)

def sumsq (t : Q4) : Int := t.1 * t.1 + t.2.1 * t.2.1 + t.2.2.1 * t.2.2.1 + t.2.2.2 * t.2.2.2

def sameParity (t : Q4) : Bool :=
  decide (t.1 % 2 = t.2.1 % 2 ∧ t.1 % 2 = t.2.2.1 % 2 ∧ t.1 % 2 = t.2.2.2 % 2)

def N3 : List Q4 :=
  [(-3, -1, -1, -1), (-3, -1, -1, 1), (-3, -1, 1, -1), (-3, -1, 1, 1), (-3, 1, -1, -1), (-3, 1, -1, 1), (-3, 1, 1, -1), (-3, 1, 1, 1), (-2, -2, -2, 0), (-2, -2, 0, -2), (-2, -2, 0, 2), (-2, -2, 2, 0), (-2, 0, -2, -2), (-2, 0, -2, 2), (-2, 0, 2, -2), (-2, 0, 2, 2), (-2, 2, -2, 0), (-2, 2, 0, -2), (-2, 2, 0, 2), (-2, 2, 2, 0), (-1, -3, -1, -1), (-1, -3, -1, 1), (-1, -3, 1, -1), (-1, -3, 1, 1), (-1, -1, -3, -1), (-1, -1, -3, 1), (-1, -1, -1, -3), (-1, -1, -1, 3), (-1, -1, 1, -3), (-1, -1, 1, 3), (-1, -1, 3, -1), (-1, -1, 3, 1), (-1, 1, -3, -1), (-1, 1, -3, 1), (-1, 1, -1, -3), (-1, 1, -1, 3), (-1, 1, 1, -3), (-1, 1, 1, 3), (-1, 1, 3, -1), (-1, 1, 3, 1), (-1, 3, -1, -1), (-1, 3, -1, 1), (-1, 3, 1, -1), (-1, 3, 1, 1), (0, -2, -2, -2), (0, -2, -2, 2), (0, -2, 2, -2), (0, -2, 2, 2), (0, 2, -2, -2), (0, 2, -2, 2), (0, 2, 2, -2), (0, 2, 2, 2), (1, -3, -1, -1), (1, -3, -1, 1), (1, -3, 1, -1), (1, -3, 1, 1), (1, -1, -3, -1), (1, -1, -3, 1), (1, -1, -1, -3), (1, -1, -1, 3), (1, -1, 1, -3), (1, -1, 1, 3), (1, -1, 3, -1), (1, -1, 3, 1), (1, 1, -3, -1), (1, 1, -3, 1), (1, 1, -1, -3), (1, 1, -1, 3), (1, 1, 1, -3), (1, 1, 1, 3), (1, 1, 3, -1), (1, 1, 3, 1), (1, 3, -1, -1), (1, 3, -1, 1), (1, 3, 1, -1), (1, 3, 1, 1), (2, -2, -2, 0), (2, -2, 0, -2), (2, -2, 0, 2), (2, -2, 2, 0), (2, 0, -2, -2), (2, 0, -2, 2), (2, 0, 2, -2), (2, 0, 2, 2), (2, 2, -2, 0), (2, 2, 0, -2), (2, 2, 0, 2), (2, 2, 2, 0), (3, -1, -1, -1), (3, -1, -1, 1), (3, -1, 1, -1), (3, -1, 1, 1), (3, 1, -1, -1), (3, 1, -1, 1), (3, 1, 1, -1), (3, 1, 1, 1)]

def U : List Q4 :=
  [(-2, 0, 0, 0), (-1, -1, -1, -1), (-1, -1, -1, 1), (-1, -1, 1, -1), (-1, -1, 1, 1), (-1, 1, -1, -1), (-1, 1, -1, 1), (-1, 1, 1, -1), (-1, 1, 1, 1), (0, -2, 0, 0), (0, 0, -2, 0), (0, 0, 0, -2), (0, 0, 0, 2), (0, 0, 2, 0), (0, 2, 0, 0), (1, -1, -1, -1), (1, -1, -1, 1), (1, -1, 1, -1), (1, -1, 1, 1), (1, 1, -1, -1), (1, 1, -1, 1), (1, 1, 1, -1), (1, 1, 1, 1), (2, 0, 0, 0)]

theorem box_bound (a b c d n : Int) (h : a * a + b * b + c * c + d * d = n) (hn : n ≤ 12) :
    -3 ≤ a ∧ a ≤ 3 := by
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]

theorem box_length : box.length = 2401 := by decide +kernel

theorem N3_eq : box.filter (fun t => decide (sumsq t = 12) && sameParity t) = N3 := by decide +kernel
theorem U_eq : box.filter (fun t => decide (sumsq t = 4) && sameParity t) = U := by decide +kernel
theorem N3_length : N3.length = 96 := by decide +kernel
theorem U_length : U.length = 24 := by decide +kernel

def qmul (a b : Q4) : Q4 :=
  ((a.1 * b.1 - a.2.1 * b.2.1 - a.2.2.1 * b.2.2.1 - a.2.2.2 * b.2.2.2) / 2,
   (a.1 * b.2.1 + a.2.1 * b.1 + a.2.2.1 * b.2.2.2 - a.2.2.2 * b.2.2.1) / 2,
   (a.1 * b.2.2.1 - a.2.1 * b.2.2.2 + a.2.2.1 * b.1 + a.2.2.2 * b.2.1) / 2,
   (a.1 * b.2.2.2 + a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1 + a.2.2.2 * b.1) / 2)

/-- the unit `1` in doubled coordinates -/
def one : Q4 := (2, 0, 0, 0)

theorem qmul_exact : ∀ a ∈ U, ∀ b ∈ N3,
    2 * (qmul a b).1 = a.1 * b.1 - a.2.1 * b.2.1 - a.2.2.1 * b.2.2.1 - a.2.2.2 * b.2.2.2 ∧
    2 * (qmul a b).2.1 = a.1 * b.2.1 + a.2.1 * b.1 + a.2.2.1 * b.2.2.2 - a.2.2.2 * b.2.2.1 ∧
    2 * (qmul a b).2.2.1 = a.1 * b.2.2.1 - a.2.1 * b.2.2.2 + a.2.2.1 * b.1 + a.2.2.2 * b.2.1 ∧
    2 * (qmul a b).2.2.2 = a.1 * b.2.2.2 + a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1 + a.2.2.2 * b.1 := by
  decide +kernel

theorem qmul_mem : ∀ u ∈ U, ∀ q ∈ N3, qmul u q ∈ N3 := by decide +kernel
theorem act_free : ∀ u ∈ U, ∀ u' ∈ U, ∀ q ∈ N3, qmul u q = qmul u' q → u = u' := by decide +kernel

def reps : List Q4 := [(-3, -1, -1, -1), (-3, -1, -1, 1), (-3, -1, 1, -1), (-3, -1, 1, 1)]

theorem orbit_reps :
    reps.length = 4 ∧
    (∀ q ∈ N3, ∃ r ∈ reps, ∃ u ∈ U, q = qmul u r) ∧
    (∀ r ∈ reps, ∀ r' ∈ reps, ∀ u ∈ U, r' = qmul u r → r = r') := by decide +kernel

/-! ## Reduction of the Hurwitz order mod 3 through `E[3]` -/

def hw : F4 := ⟨0, 1⟩
def hw2 : F4 := ⟨1, 1⟩
def Zp : Par F4 := ⟨1, 0, 1⟩
def Ip : Par F4 := ⟨1, 1, hw2⟩
def Jp : Par F4 := ⟨1, hw, hw2⟩
def Kp : Par F4 := ⟨1, hw2, hw2⟩
def Cp : Par F4 := ⟨hw, 0, 0⟩
theorem adm_Z : Adm Zp := by decide +kernel
theorem adm_I : Adm Ip := by decide +kernel
theorem adm_J : Adm Jp := by decide +kernel
theorem adm_K : Adm Kp := by decide +kernel
theorem adm_C : Adm Cp := by decide +kernel
def Zel : AutE := ⟨Zp, adm_Z⟩
def Iel : AutE := ⟨Ip, adm_I⟩
def Jel : AutE := ⟨Jp, adm_J⟩
def Kel : AutE := ⟨Kp, adm_K⟩
def Cel : AutE := ⟨Cp, adm_C⟩

def MI : Mat2 := mat Iel
def MJ : Mat2 := mat Jel
def MK : Mat2 := mat Kel
def MZ : Mat2 := mat Zel
def MC : Mat2 := mat Cel

def cf (x : Int) : ZMod 3 := (((2 * x) % 3).toNat : ZMod 3)

def Mq (t : Q4) : Mat2 :=
  ⟨cf t.1 * 1 + cf t.2.1 * MI.a + cf t.2.2.1 * MJ.a + cf t.2.2.2 * MK.a,
   cf t.2.1 * MI.b + cf t.2.2.1 * MJ.b + cf t.2.2.2 * MK.b,
   cf t.2.1 * MI.c + cf t.2.2.1 * MJ.c + cf t.2.2.2 * MK.c,
   cf t.1 * 1 + cf t.2.1 * MI.d + cf t.2.2.1 * MJ.d + cf t.2.2.2 * MK.d⟩

theorem Mq_gen :
    Mq (-2, 0, 0, 0) = MZ ∧ Mq (0, 2, 0, 0) = MI ∧ Mq (0, 0, 2, 0) = MJ ∧ Mq (0, 0, 0, 2) = MK ∧
    Mq (-1, -1, -1, -1) = MC := by decide +kernel

theorem Mq_one : Mq one = Mat2.I := by decide +kernel

theorem Mq_mul : ∀ u ∈ U, ∀ q ∈ N3, Mq (qmul u q) = (Mq u).mul (Mq q) := by decide +kernel
theorem Mq_mul_units : ∀ u ∈ U, ∀ v ∈ U, Mq (qmul u v) = (Mq u).mul (Mq v) := by decide +kernel
theorem Mq_det_unit : ∀ u ∈ U, (Mq u).det = 1 := by decide +kernel
theorem Mq_det_N3 : ∀ q ∈ N3, (Mq q).det = 0 := by decide +kernel
theorem Mq_ne_zero : ∀ q ∈ N3, Mq q ≠ ⟨0, 0, 0, 0⟩ := by decide +kernel

def ker3 (A : Mat2) : List (ZMod 3 × ZMod 3) := vecs.filter fun v => decide (A.act v = (0, 0))

theorem ker_inv : ∀ u ∈ U, ∀ q ∈ N3, ker3 (Mq (qmul u q)) = ker3 (Mq q) := by decide +kernel

def lines4 : List (List (ZMod 3 × ZMod 3)) :=
  [[(0, 0), (1, 0), (2, 0)], [(0, 0), (1, 1), (2, 2)], [(0, 0), (1, 2), (2, 1)], [(0, 0), (0, 1), (0, 2)]]

theorem orbit_ker :
    (∀ i ∈ List.range 4, ker3 (Mq (reps.getD i one)) = lines4.getD i []) ∧
    (∀ i ∈ List.range 4, ∀ j ∈ List.range 4, lines4.getD i [] = lines4.getD j [] → i = j) ∧
    (∀ q ∈ N3, ∃ i ∈ List.range 4, ∃ u ∈ U, q = qmul u (reps.getD i one) ∧ ker3 (Mq q) = lines4.getD i []) := by
  decide +kernel

theorem lines_card : ∀ l ∈ lines4, l.length = 3 := by decide +kernel

#print axioms box_bound
#print axioms box_length
#print axioms N3_eq
#print axioms U_eq
#print axioms N3_length
#print axioms U_length
#print axioms qmul_exact
#print axioms qmul_mem
#print axioms act_free
#print axioms orbit_reps
#print axioms Mq_gen
#print axioms Mq_one
#print axioms Mq_mul
#print axioms Mq_mul_units
#print axioms Mq_det_unit
#print axioms Mq_det_N3
#print axioms Mq_ne_zero
#print axioms ker_inv
#print axioms orbit_ker
#print axioms lines_card

end DeuringHecke3Arithmetic
