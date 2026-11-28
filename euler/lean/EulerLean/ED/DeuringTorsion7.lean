import Mathlib
import DeuringAut

/-!
# DeuringTorsion7.lean   (UNTESTED when written: CI is the only compiler)

FINITE MODEL for the 7-torsion of `E : y^2 + y = x^3` (supersingular, char 2), `p = 7` being the first prime
in the admissible range `p > 3` of `RPEigen`.  Companion of `DeuringTorsion3` (p = 3) and of
`DeuringFrobenius` (generic char-2 algebra: `[2](x,y) = (x^4, y^4 + 1)`, hence Frob_4 = -2).

## Field model
`F4096 = F2[t]/(t^12 + t^6 + t^4 + t + 1)` as 12-bit naturals (`gmul`).  `F4 ⊂ F64 ⊂ F4096` are the
fixed fields of `z ↦ z^4`, `z ↦ z^64`.  The embedding `iota : DeuringAut.F4 → ℕ` is checked to be additive and
multiplicative (`iota_add`, `iota_mul`).  This is a model by computation, NOT a tower of `Field` instances.

## Proved here (if CI is green)
* `F64_card`: exactly 64 elements with `z^64 = z`; `iota_mem_F64`.
* trace certificate (replaces an exhaustive search over `y`): `xs_trace` (the x with `Tr(x^3) = 1` are exactly `xs24`),
  `ysol_sol`, `T7aff_eq` (T7aff = both solutions over `xs24`), `T7_exclusion` (the trace-0 candidates are not killed by 7),
  `T7_killed` (the 48 points are killed by 7).  `T7aff_length`, `T7aff_nodup`, `T7aff_xcount` (24 distinct x).
  Closure under `addP` follows from `phi_add` and `phi_mem`.
* `frob_restriction`: every point of `T7aff` satisfies `x^64 = x`, `y^64 = y + 1` (the consequence of
  `(-2)^3 = -1 mod 7`), checked, not assumed.
* `phi_add`, `phi_inj`, `phi_surj`: `phi (a, b) = a P + b Q` (via the table `phiTab`, with `phi_def`
  checking it equals `a • P + b • Q` computed with `addP`) is an additive bijection `(Z/7)^2 → T7` for the law `addP`.
  Hence `addP` restricted to the 49 points IS an abelian group isomorphic to `(Z/7)^2` (group axioms
  transported along `phi`; no separate associativity check).
* the 24 `DeuringAut` automorphisms act on `T7` (`mat_act`): in the basis `(P, Q)` they give matrices over
  Z/7 with determinant 1 (`mat_det`), multiplicative (`mat_mul`), injective (`mat_inj`).  The elements acting
  as `±I` number 2 (`card_scalar`); `card_SL2F7 : 336`.  The image has 24 elements, so the image is a PROPER
  subgroup of `SL_2(F_7)`; surjectivity is NOT claimed.

## NOT proved here
1. The Weil pairing is not constructed; `det = 1` is a consequence-consistent check, not a construction.
2. `addP` being the elliptic-curve group law (cited), and that `T7` is ALL of `E[7](F4-bar)` (uses `#E[7] = 49`,
   cited); the Lean statement is about points with `x ∈ F64`, `y ∈ F4096`.  That every 7-torsion point has
   `x ∈ F64` is the Frobenius argument (`DeuringFrobenius.frob_iter_eq` plus the group law), not proved here.
3. Identification of `AutE/{±1}` with projective Hurwitz units or the 28 vertices of `Y_7`; the quotient order
   is only `24/2 = 12` and `336/12 = 28` is arithmetic, not a verified vertex set.
4. Any statement about general `p`, `RPEigen`, Eichler–Shimura or purity.
-/

open DeuringAut

namespace DeuringTorsion7

/-! ## The field model F4096 -/

def modPoly : Nat := 4179

/-- carry-less product reduced modulo `t^12 + t^6 + t^4 + t + 1` -/
def gmul (a b : Nat) : Nat :=
  let r := (List.range 12).foldl (fun r i => if (b >>> i) &&& 1 = 1 then r ^^^ (a <<< i) else r) 0
  (List.range 11).foldl
    (fun r j => if (r >>> (22 - j)) &&& 1 = 1 then r ^^^ (modPoly <<< (10 - j)) else r) r

def gsq (a : Nat) : Nat := gmul a a

/-- `a^64` -/
def g64 (a : Nat) : Nat := gsq (gsq (gsq (gsq (gsq (gsq a)))))

/-- `a^4094 = a^(-1)` for `a ≠ 0` -/
def ginv (a : Nat) : Nat :=
  ((List.range 11).foldl (fun (p : Nat × Nat) _ => let s := gsq p.1; (s, gmul p.2 s)) (a, 1)).2

def F64list : List Nat := [0, 1, 70, 71, 130, 131, 196, 197, 270, 271, 328, 329, 396, 397, 458, 459, 548, 549, 610, 611, 678, 679, 736, 737, 810, 811, 876, 877, 936, 937, 1006, 1007, 1068, 1069, 1130, 1131, 1198, 1199, 1256, 1257, 1314, 1315, 1380, 1381, 1440, 1441, 1510, 1511, 1544, 1545, 1614, 1615, 1674, 1675, 1740, 1741, 1798, 1799, 1856, 1857, 1924, 1925, 1986, 1987]

theorem F64_card : F64list.length = 64 := by decide +kernel
theorem F64_fixed : ∀ z ∈ F64list, g64 z = z := by decide +kernel
theorem F64_complete : ∀ z ∈ List.range 4096, g64 z = z → z ∈ F64list := by decide +kernel

/-- embedding of the existing `F4` -/
def iota (a : F4) : Nat := (if a.a = 1 then 1 else 0) ^^^ (if a.b = 1 then 70 else 0)

theorem iota_add : ∀ a b : F4, iota (a + b) = iota a ^^^ iota b := by decide +kernel
theorem iota_mul : ∀ a b : F4, iota (a * b) = gmul (iota a) (iota b) := by decide +kernel
theorem iota_inj : ∀ a b : F4, iota a = iota b → a = b := by decide +kernel
theorem iota_mem_F64 : ∀ a : F4, g64 (iota a) = iota a := by decide +kernel

/-! ## Curve and law -/

abbrev Pt12 := Option (Nat × Nat)

def onB (P : Pt12) : Bool :=
  match P with
  | none => true
  | some (x, y) => decide (gsq y ^^^ y = gmul (gsq x) x)

def third (x1 y1 lam x3 : Nat) : Pt12 := some (x3, gmul lam x3 ^^^ y1 ^^^ gmul lam x1 ^^^ 1)

def addP : Pt12 → Pt12 → Pt12
  | none, Q => Q
  | some P, none => some P
  | some (x1, y1), some (x2, y2) =>
    if x1 = x2 then
      (if y1 ^^^ y2 = 1 then none else third x1 y1 (gsq x1) (gsq (gsq x1)))
    else
      third x1 y1 (gmul (y1 ^^^ y2) (ginv (x1 ^^^ x2)))
        (gsq (gmul (y1 ^^^ y2) (ginv (x1 ^^^ x2))) ^^^ x1 ^^^ x2)

def nsmulP : Nat → Pt12 → Pt12
  | 0, _ => none
  | n + 1, P => addP (nsmulP n P) P

def T7aff : List (Nat × Nat) := [
  (396, 112),
  (396, 113),
  (397, 442),
  (397, 443),
  (458, 1656),
  (458, 1657),
  (459, 2036),
  (459, 2037),
  (678, 1970),
  (678, 1971),
  (679, 1362),
  (679, 1363),
  (736, 312),
  (736, 313),
  (737, 926),
  (737, 927),
  (1068, 1362),
  (1068, 1363),
  (1069, 312),
  (1069, 313),
  (1130, 1970),
  (1130, 1971),
  (1131, 926),
  (1131, 927),
  (1544, 2036),
  (1544, 2037),
  (1545, 442),
  (1545, 443),
  (1614, 112),
  (1614, 113),
  (1615, 1656),
  (1615, 1657),
  (1674, 926),
  (1674, 927),
  (1675, 1362),
  (1675, 1363),
  (1740, 1970),
  (1740, 1971),
  (1741, 312),
  (1741, 313),
  (1924, 442),
  (1924, 443),
  (1925, 1656),
  (1925, 1657),
  (1986, 112),
  (1986, 113),
  (1987, 2036),
  (1987, 2037)]

def T7 : List Pt12 := none :: T7aff.map some

theorem T7aff_length : T7aff.length = 48 := by decide +kernel
theorem T7aff_nodup : T7aff.Nodup := by decide +kernel
theorem T7aff_xcount : (T7aff.map Prod.fst).toFinset.card = 24 := by decide +kernel

/-- the Frobenius restriction predicted by `(-2)^3 ≡ -1 mod 7`, verified on the 48 points -/
theorem frob_restriction : ∀ p ∈ T7aff, g64 p.1 = p.1 ∧ g64 p.2 = p.2 ^^^ 1 := by decide +kernel

theorem T7_onCurve : ∀ P ∈ T7, onB P = true := by decide +kernel
theorem T7_killed : ∀ P ∈ T7, nsmulP 7 P = none := by decide +kernel

def cube (x : Nat) : Nat := gmul (gsq x) x

/-- `a + a^2 + ... + a^32` -/
def tr64 (a : Nat) : Nat :=
  ((List.range 6).foldl (fun (p : Nat × Nat) _ => (p.1 ^^^ p.2, gsq p.2)) (0, a)).1

/-- witness table: a solution of `y^2 + y = x^3` for each `x` in `F64list` (see `DeuringTrace`) -/
def ytab : List (Nat × Nat) := [
  (0, 0),\n  (1, 70),\n  (70, 70),\n  (71, 70),\n  (130, 1798),\n  (131, 1986),\n  (196, 1256),\n  (197, 1130),\n  (270, 1544),\n  (271, 1856),\n  (328, 936),\n  (329, 678),\n  (396, 112),\n  (397, 442),\n  (458, 1656),\n  (459, 2036),\n  (548, 1740),\n  (549, 1198),\n  (610, 1006),\n  (611, 458),\n  (678, 1970),\n  (679, 1362),\n  (736, 312),\n  (737, 926),\n  (810, 1798),\n  (811, 1130),\n  (876, 1986),\n  (877, 1256),\n  (936, 1798),\n  (937, 1256),\n  (1006, 1130),\n  (1007, 1986),\n  (1068, 1362),\n  (1069, 312),\n  (1130, 1970),\n  (1131, 926),\n  (1198, 1856),\n  (1199, 936),\n  (1256, 1544),\n  (1257, 678),\n  (1314, 458),\n  (1315, 1198),\n  (1380, 1740),\n  (1381, 1006),\n  (1440, 678),\n  (1441, 1856),\n  (1510, 1544),\n  (1511, 936),\n  (1544, 2036),\n  (1545, 442),\n  (1614, 112),\n  (1615, 1656),\n  (1674, 926),\n  (1675, 1362),\n  (1740, 1970),\n  (1741, 312),\n  (1798, 1198),\n  (1799, 1006),\n  (1856, 1740),\n  (1857, 458),\n  (1924, 442),\n  (1925, 1656),\n  (1986, 112),\n  (1987, 2036)]

def ysol (x : Nat) : Nat := ((ytab.find? (fun p => p.1 = x)).map Prod.snd).getD 0

def xs24 : List Nat := [396, 397, 458, 459, 678, 679, 736, 737, 1068, 1069, 1130, 1131, 1544, 1545, 1614, 1615, 1674, 1675, 1740, 1741, 1924, 1925, 1986, 1987]

/-- trace certificate: the x-coordinates of the 48 torsion points are the elements with trace 1 -/
theorem xs_trace : ∀ x ∈ F64list, (tr64 (cube x) = 1 ↔ x ∈ xs24) := by decide +kernel

theorem ysol_sol : ∀ x ∈ F64list, gsq (ysol x) ^^^ ysol x = cube x := by decide +kernel

/-- the explicit points: both solutions over each trace-1 `x` -/
theorem T7aff_eq : T7aff.toFinset =
    (xs24.flatMap (fun x => [(x, ysol x), (x, ysol x ^^^ 1)])).toFinset := by decide +kernel

/-- trace-0 candidates are NOT killed by 7 (both solutions) -/
theorem T7_exclusion : ∀ x ∈ F64list, x ∉ xs24 →
    nsmulP 7 (some (x, ysol x)) ≠ none ∧ nsmulP 7 (some (x, ysol x ^^^ 1)) ≠ none := by
  decide +kernel

/-! ## The level structure -/

def P7 : Pt12 := some (396, 112)
def Q7 : Pt12 := some (397, 442)

def phiTab : List Pt12 := [
  none,
  some (397, 442),
  some (1614, 113),
  some (1925, 1656),
  some (1925, 1657),
  some (1614, 112),
  some (397, 443),
  some (396, 112),
  some (1130, 1970),
  some (1069, 312),
  some (736, 312),
  some (1544, 2037),
  some (1986, 113),
  some (1131, 927),
  some (1615, 1656),
  some (1987, 2037),
  some (1740, 1970),
  some (458, 1657),
  some (1675, 1362),
  some (1741, 313),
  some (1068, 1362),
  some (1924, 442),
  some (1545, 443),
  some (1674, 927),
  some (678, 1971),
  some (679, 1362),
  some (459, 2036),
  some (737, 927),
  some (1924, 443),
  some (737, 926),
  some (459, 2037),
  some (679, 1363),
  some (678, 1970),
  some (1674, 926),
  some (1545, 442),
  some (1615, 1657),
  some (1068, 1363),
  some (1741, 312),
  some (1675, 1363),
  some (458, 1656),
  some (1740, 1971),
  some (1987, 2036),
  some (396, 113),
  some (1131, 926),
  some (1986, 112),
  some (1544, 2036),
  some (736, 313),
  some (1069, 313),
  some (1130, 1971)]

/-- `phi (a, b)` for `a, b < 7`, by table lookup -/
def phi (a b : Nat) : Pt12 := phiTab.getD (a * 7 + b) none

theorem phi_def : ∀ a ∈ List.range 7, ∀ b ∈ List.range 7,
    phi a b = addP (nsmulP a P7) (nsmulP b Q7) := by decide +kernel

theorem phiTab_nodup : phiTab.Nodup := by decide +kernel
theorem phi_mem : ∀ a ∈ List.range 7, ∀ b ∈ List.range 7, phi a b ∈ T7 := by decide +kernel

theorem phi_add : ∀ a ∈ List.range 7, ∀ b ∈ List.range 7, ∀ c ∈ List.range 7, ∀ d ∈ List.range 7,
    phi ((a + c) % 7) ((b + d) % 7) = addP (phi a b) (phi c d) := by decide +kernel

theorem phi_inj : ∀ a ∈ List.range 7, ∀ b ∈ List.range 7, ∀ c ∈ List.range 7, ∀ d ∈ List.range 7,
    phi a b = phi c d → a = c ∧ b = d := by decide +kernel

theorem phi_surj : ∀ P ∈ T7, ∃ a ∈ List.range 7, ∃ b ∈ List.range 7, phi a b = P := by decide +kernel

/-! ## The 24 automorphisms -/

def actPt (p : AutE) : Pt12 → Pt12
  | none => none
  | some (x, y) =>
    some (gmul (gsq (iota p.1.u)) x ^^^ gsq (iota p.1.s),
          gmul (gmul (gsq (iota p.1.u)) (iota p.1.u)) y ^^^ gmul (gmul (gsq (iota p.1.u)) (iota p.1.s)) x
            ^^^ iota p.1.t)

/-- index of a point in `phiTab` -/
def idx (P : Pt12) : Nat := ((List.range 49).find? (fun i => decide (phiTab.getD i none = P))).getD 0

structure Mat2 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq

def Mat2.mul (A B : Mat2) : Mat2 :=
  ⟨(A.a * B.a + A.b * B.c) % 7, (A.a * B.b + A.b * B.d) % 7,
   (A.c * B.a + A.d * B.c) % 7, (A.c * B.b + A.d * B.d) % 7⟩

def Mat2.det (A : Mat2) : Nat := (A.a * A.d + 6 * (A.b * A.c)) % 7

/-- matrix of `p` in the basis `(P7, Q7)`: columns are the coordinates of the images -/
def mat (p : AutE) : Mat2 :=
  ⟨idx (actPt p P7) / 7, idx (actPt p Q7) / 7, idx (actPt p P7) % 7, idx (actPt p Q7) % 7⟩

theorem P7_Q7_phi : phi 1 0 = P7 ∧ phi 0 1 = Q7 := by decide +kernel

theorem mat_act : ∀ p : AutE, ∀ a ∈ List.range 7, ∀ b ∈ List.range 7,
    actPt p (phi a b) = phi ((((mat p).a * a + (mat p).b * b)) % 7) ((((mat p).c * a + (mat p).d * b)) % 7) := by
  decide +kernel

theorem mat_det : ∀ p : AutE, (mat p).det = 1 := by decide +kernel
theorem mat_mul : ∀ p q : AutE, mat (p * q) = (mat p).mul (mat q) := by decide +kernel
theorem mat_inj : ∀ p q : AutE, mat p = mat q → p = q := by decide +kernel

theorem card_scalar :
    (Finset.univ.filter (fun p : AutE => mat p = ⟨1, 0, 0, 1⟩ ∨ mat p = ⟨6, 0, 0, 6⟩)).card = 2 := by
  decide +kernel

theorem card_SL2F7 :
    (Finset.univ.filter (fun A : Fin 7 × Fin 7 × Fin 7 × Fin 7 =>
      (A.1.val * A.2.2.2.val + 6 * (A.2.1.val * A.2.2.1.val)) % 7 = 1)).card = 336 := by
  decide +kernel

end DeuringTorsion7

#print axioms DeuringTorsion7.F64_card
#print axioms DeuringTorsion7.iota_add
#print axioms DeuringTorsion7.iota_mul
#print axioms DeuringTorsion7.iota_inj
#print axioms DeuringTorsion7.iota_mem_F64
#print axioms DeuringTorsion7.T7aff_length
#print axioms DeuringTorsion7.T7aff_nodup
#print axioms DeuringTorsion7.T7aff_xcount
#print axioms DeuringTorsion7.frob_restriction
#print axioms DeuringTorsion7.T7_onCurve
#print axioms DeuringTorsion7.T7_killed
#print axioms DeuringTorsion7.xs_trace
#print axioms DeuringTorsion7.ysol_sol
#print axioms DeuringTorsion7.T7aff_eq
#print axioms DeuringTorsion7.T7_exclusion
#print axioms DeuringTorsion7.F64_fixed
#print axioms DeuringTorsion7.F64_complete
#print axioms DeuringTorsion7.phi_def
#print axioms DeuringTorsion7.phiTab_nodup
#print axioms DeuringTorsion7.phi_mem
#print axioms DeuringTorsion7.phi_add
#print axioms DeuringTorsion7.phi_inj
#print axioms DeuringTorsion7.phi_surj
#print axioms DeuringTorsion7.P7_Q7_phi
#print axioms DeuringTorsion7.mat_act
#print axioms DeuringTorsion7.mat_det
#print axioms DeuringTorsion7.mat_mul
#print axioms DeuringTorsion7.mat_inj
#print axioms DeuringTorsion7.card_scalar
#print axioms DeuringTorsion7.card_SL2F7
