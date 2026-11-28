import Mathlib

/-!
# DeuringTrace.lean   (UNTESTED when written: CI is the only compiler)

Artin–Schreier / trace algebra for `y^2 + y = a` in characteristic 2, and its use to describe the candidate
`x`-coordinates of the 7-torsion of `E : y^2 + y = x^3` WITHOUT exhaustive search over `y`.

## Proved here (if CI is green)
Generic, over any commutative ring `R` with `2 = 0` (fields where noted):
* `L_add` : `L(a + b) = L a + L b` for `L y = y^2 + y`; `L_zero`, `L_one` (`L 0 = L 1 = 0`).
* `L_ker` (field, char 2) : `y^2 + y = 0 ↔ y = 0 ∨ y = 1`.
* `add_pow2` : `(a + b)^(2^n) = a^(2^n) + b^(2^n)`.
* `telescope` : `∑_{j<n} (y^2 + y)^(2^j) = y^(2^n) + y`.
* `trace_identity` : if `y^2 + y = x^3` then `y^64 + y = ∑_{j<6} (x^3)^(2^j)`.
Finite model (`F4096` as 12-bit naturals, identical to the model of `DeuringTorsion7`, re-declared here so
this file is independent):
* `F64_fixed`, `F64_complete`, `F64_len`: the 64 elements with `z^64 = z` are exactly the literal list `F64list`.
* `tr64 (x^3)` takes only the values 0, 1 on the 64 elements with `x^64 = x` (`tr_values`);
  exactly 24 have trace 1 (`count_tr1 : 24`), exactly 40 have trace 0.
* `ytab_sol`: an explicit witness table `ytab` solves `y^2 + y = x^3` for all 64 `x`.
* `y64_trace`: for the witness, `y^64 + y = tr64 (x^3)` (the model instance of `trace_identity`).
* `ker_L_model`: in the model, `y^2 + y = 0` only for `y ∈ {0, 1}` (all 4096 elements tried).
* `xs24_iff`: the trace-1 elements are exactly an explicit list `xs24`, which is the list of x-coordinates
  of the 48 nonzero 7-torsion points found in the independent run of `DeuringTorsion7`.

## NOT proved here
1. `Frob_64 = [-8]`, hence `P ∈ E[7] ↔ x ∈ F64 ∧ Tr(x^3) = 1 ∧ y^2 + y = x^3`, uses the elliptic-curve group law
   and the Frobenius identity of `DeuringFrobenius`; that equivalence is NOT proved here (conditional on the
   group-law formalization).  This file only proves the trace algebra and the finite counts.
2. That the model solutions of `y^2 + y = a` are EXACTLY `{y0, y0 + 1}`: the kernel is checked in the model
   (`ker_L_model`), but additivity of squaring in the model is not proved for all pairs, and the model is not a
   `Field` instance; the generic `L_ker`/`L_add` apply to genuine fields only.
3. Any statement about primes other than 7.
-/

namespace DeuringTrace

/-! ## Generic algebra -/

section Generic
variable {R : Type*} [CommRing R]

def L (y : R) : R := y ^ 2 + y

theorem L_add (h2 : (2 : R) = 0) (a b : R) : L (a + b) = L a + L b := by
  unfold L
  linear_combination (a * b) * h2

theorem L_zero : L (0 : R) = 0 := by unfold L; ring

theorem L_one (h2 : (2 : R) = 0) : L (1 : R) = 0 := by
  unfold L
  linear_combination h2

theorem add_pow2 (h2 : (2 : R) = 0) (a b : R) : ∀ n : ℕ, (a + b) ^ (2 ^ n) = a ^ (2 ^ n) + b ^ (2 ^ n)
  | 0 => by simp
  | n + 1 => by
    have e : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    have ih := add_pow2 h2 a b n
    rw [e, pow_mul, pow_mul, pow_mul, ih]
    linear_combination (a ^ (2 ^ n) * b ^ (2 ^ n)) * h2

theorem telescope (h2 : (2 : R) = 0) (y : R) :
    ∀ n : ℕ, ∑ j ∈ Finset.range n, (y ^ 2 + y) ^ (2 ^ j) = y ^ (2 ^ n) + y
  | 0 => by
    rw [Finset.sum_range_zero, pow_zero, pow_one]
    linear_combination (-y) * h2
  | n + 1 => by
    rw [Finset.sum_range_succ, telescope h2 y n, add_pow2 h2 (y ^ 2) y n]
    have e : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    rw [e, pow_mul]
    linear_combination (y ^ (2 ^ n)) * h2

theorem trace_identity (h2 : (2 : R) = 0) {x y : R} (hc : y ^ 2 + y = x ^ 3) :
    y ^ (2 ^ 6) + y = ∑ j ∈ Finset.range 6, (x ^ 3) ^ (2 ^ j) := by
  rw [← telescope h2 y 6]
  exact Finset.sum_congr rfl (fun j _ => by rw [hc])

end Generic

theorem L_ker {K : Type*} [Field K] (h2 : (2 : K) = 0) (y : K) : y ^ 2 + y = 0 ↔ y = 0 ∨ y = 1 := by
  constructor
  · intro h
    have h' : y * (y + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h0 | h1
    · exact Or.inl h0
    · right
      linear_combination h1 - h2
  · rintro (h | h)
    · rw [h]; ring
    · rw [h]; linear_combination h2

/-! ## The finite model F4096 (as in DeuringTorsion7) -/

def modPoly : Nat := 4179

def gmul (a b : Nat) : Nat :=
  let r := (List.range 12).foldl (fun r i => if (b >>> i) &&& 1 = 1 then r ^^^ (a <<< i) else r) 0
  (List.range 11).foldl
    (fun r j => if (r >>> (22 - j)) &&& 1 = 1 then r ^^^ (modPoly <<< (10 - j)) else r) r

def gsq (a : Nat) : Nat := gmul a a
def g64 (a : Nat) : Nat := gsq (gsq (gsq (gsq (gsq (gsq a)))))
def cube (x : Nat) : Nat := gmul (gsq x) x

/-- `a + a^2 + a^4 + ... + a^32` (absolute trace from F64 to F2 when `a ∈ F64`) -/
def tr64 (a : Nat) : Nat :=
  ((List.range 6).foldl (fun (p : Nat × Nat) _ => (p.1 ^^^ p.2, gsq p.2)) (0, a)).1

/-- the 64 elements with `z^64 = z`, as a literal list (completeness is `F64_complete`) -/
def F64list : List Nat := [0, 1, 70, 71, 130, 131, 196, 197, 270, 271, 328, 329, 396, 397, 458, 459, 548, 549, 610, 611, 678, 679, 736, 737, 810, 811, 876, 877, 936, 937, 1006, 1007, 1068, 1069, 1130, 1131, 1198, 1199, 1256, 1257, 1314, 1315, 1380, 1381, 1440, 1441, 1510, 1511, 1544, 1545, 1614, 1615, 1674, 1675, 1740, 1741, 1798, 1799, 1856, 1857, 1924, 1925, 1986, 1987]

theorem F64_len : F64list.length = 64 := by decide +kernel
theorem F64_fixed : ∀ z ∈ F64list, g64 z = z := by decide +kernel
/-- no other element of the 4096 is fixed by `z ↦ z^64` -/
theorem F64_complete : ∀ z ∈ List.range 4096, g64 z = z → z ∈ F64list := by decide +kernel

theorem tr_values : ∀ x ∈ F64list, tr64 (cube x) = 0 ∨ tr64 (cube x) = 1 := by decide +kernel

theorem count_tr1 : (F64list.filter (fun x => tr64 (cube x) = 1)).length = 24 := by decide +kernel
theorem count_tr0 : (F64list.filter (fun x => tr64 (cube x) = 0)).length = 40 := by decide +kernel

def ytab : List (Nat × Nat) := [
  (0, 0),
  (1, 70),
  (70, 70),
  (71, 70),
  (130, 1798),
  (131, 1986),
  (196, 1256),
  (197, 1130),
  (270, 1544),
  (271, 1856),
  (328, 936),
  (329, 678),
  (396, 112),
  (397, 442),
  (458, 1656),
  (459, 2036),
  (548, 1740),
  (549, 1198),
  (610, 1006),
  (611, 458),
  (678, 1970),
  (679, 1362),
  (736, 312),
  (737, 926),
  (810, 1798),
  (811, 1130),
  (876, 1986),
  (877, 1256),
  (936, 1798),
  (937, 1256),
  (1006, 1130),
  (1007, 1986),
  (1068, 1362),
  (1069, 312),
  (1130, 1970),
  (1131, 926),
  (1198, 1856),
  (1199, 936),
  (1256, 1544),
  (1257, 678),
  (1314, 458),
  (1315, 1198),
  (1380, 1740),
  (1381, 1006),
  (1440, 678),
  (1441, 1856),
  (1510, 1544),
  (1511, 936),
  (1544, 2036),
  (1545, 442),
  (1614, 112),
  (1615, 1656),
  (1674, 926),
  (1675, 1362),
  (1740, 1970),
  (1741, 312),
  (1798, 1198),
  (1799, 1006),
  (1856, 1740),
  (1857, 458),
  (1924, 442),
  (1925, 1656),
  (1986, 112),
  (1987, 2036)]

def ysol (x : Nat) : Nat := ((ytab.find? (fun p => p.1 = x)).map Prod.snd).getD 0

theorem ytab_dom : ytab.map Prod.fst = F64list := by decide +kernel

theorem ytab_sol : ∀ x ∈ F64list, gsq (ysol x) ^^^ ysol x = cube x := by decide +kernel

theorem ytab_sol_flip : ∀ x ∈ F64list, gsq (ysol x ^^^ 1) ^^^ (ysol x ^^^ 1) = cube x := by decide +kernel

theorem y64_trace : ∀ x ∈ F64list, g64 (ysol x) ^^^ ysol x = tr64 (cube x) := by decide +kernel

theorem ker_L_model : ∀ y ∈ List.range 4096, gsq y ^^^ y = 0 → (y = 0 ∨ y = 1) := by decide +kernel

def xs24 : List Nat := [
  396, 397, 458, 459, 678, 679, 736, 737, 1068, 1069, 1130, 1131, 1544, 1545, 1614, 1615, 1674, 1675, 1740, 1741, 1924, 1925, 1986, 1987]

theorem xs24_iff : ∀ x ∈ F64list, (tr64 (cube x) = 1 ↔ x ∈ xs24) := by decide +kernel
theorem xs24_len : xs24.length = 24 := by decide +kernel
theorem xs24_nodup : xs24.Nodup := by decide +kernel

end DeuringTrace

#print axioms DeuringTrace.L_add
#print axioms DeuringTrace.L_zero
#print axioms DeuringTrace.L_one
#print axioms DeuringTrace.add_pow2
#print axioms DeuringTrace.telescope
#print axioms DeuringTrace.trace_identity
#print axioms DeuringTrace.L_ker
#print axioms DeuringTrace.F64_len
#print axioms DeuringTrace.F64_fixed
#print axioms DeuringTrace.F64_complete
#print axioms DeuringTrace.tr_values
#print axioms DeuringTrace.count_tr1
#print axioms DeuringTrace.count_tr0
#print axioms DeuringTrace.ytab_dom
#print axioms DeuringTrace.ytab_sol
#print axioms DeuringTrace.ytab_sol_flip
#print axioms DeuringTrace.y64_trace
#print axioms DeuringTrace.ker_L_model
#print axioms DeuringTrace.xs24_iff
#print axioms DeuringTrace.xs24_len
#print axioms DeuringTrace.xs24_nodup
