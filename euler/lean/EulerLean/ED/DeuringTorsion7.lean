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
* `torsion_enum`: among points `(x, y)` of the curve with `x` in F64 (all `y` in F4096 tried), exactly those
  in the explicit list `T7aff` (48 points) are killed by 7 (`nsmulP 7`).  `T7aff_length`, `T7aff_nodup`,
  `T7aff_xcount` (24 distinct x-coordinates), `T7_closed` (closure under `addP`).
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

def F64list : List Nat := (List.range 4096).filter (fun z => g64 z = z)

theorem F64_card : F64list.length = 64 := by decide +kernel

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

/-- completeness over the candidate x-coordinates: all `x` with `x^64 = x` and ALL `y` in F4096 -/
theorem torsion_enum : ∀ x ∈ F64list, ∀ y ∈ List.range 4096,
    onB (some (x, y)) = true → (nsmulP 7 (some (x, y)) = none ↔ (x, y) ∈ T7aff) := by
  decide +kernel

theorem T7_closed : ∀ P ∈ T7, ∀ Q ∈ T7, addP P Q ∈ T7 := by decide +kernel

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
#print axioms DeuringTorsion7.torsion_enum
#print axioms DeuringTorsion7.T7_closed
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
