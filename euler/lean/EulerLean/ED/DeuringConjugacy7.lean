import Mathlib
import DeuringAut
import DeuringTorsion7
import DeuringHurwitz

/-!
# DeuringConjugacy7.lean   (UNTESTED when written: CI is the only compiler)

At `p = 7`: the geometric representation `mat : AutE → Mat2` (action on the 7-torsion in the basis `(P7, Q7)`,
`DeuringTorsion7`) is intertwined with the arithmetic splitting representation `rhoH` of the Hurwitz units
(`DeuringHurwitz.Zc`, the image `toHur g`), by ONE explicit linear conjugator `Bm`.

## The splitting `rhoH`
`rhoH g = psi 2 3 (c a) (c b) (c c) (c d)` where `(a,b,c,d)` are the coordinates of `toHur g` and
`c z = floor(2 z) / 2 mod 7`, i.e. the formula of `Section74a.psi` / `Section74b.red` at
`xs = 2, ys = 3` (`2^2 + 3^2 = 13 = -1 mod 7`), written out over `ZMod 7`-as-naturals:
`psi x y a b c d = [[a + c x - d y, -b + c y + d x], [b + c y + d x, a - c x + d y]]`.
The formula is COPIED into this file (not imported from `Stage74a`), so the agreement with the repo's `psi` at
these parameters is by inspection of the formula, not a Lean theorem.  This is the LINEAR matrix
(in `GL_2(F_7)`), before projectivization.

## Proved here (if CI is green)
* `rhoH_mul`, `rhoH_det`: `rhoH` is multiplicative on `AutE` and has determinant 1.
* `Bm = [[1,2],[2,6]]`, `det Bm = 2 ≠ 0`.
* `intertwine`: `mat g * Bm = Bm * rhoH g` for ALL 24 `g` (linear, not merely projective).
* `mat_named`, `rhoH_named`: the matrices of `I, J, K, C, Z`, so the named-generator equations
  `rho_E(I) B = B rho_H(i)`, `rho_E(J) B = B rho_H(j)`, `rho_E(C) B = B rho_H(c)` are visible.
* `algebra_generated`: `1, rho_H(i), rho_H(j), rho_H(i) rho_H(j)` are linearly independent over `F_7`, hence span
  `M_2(F_7)`.
* `uniqueness`, `count_six`: every invertible `X` intertwining `I, J, C` is a scalar multiple `l * Bm`,
  `l ∈ {1..6}`; exactly 6 invertible solutions among all 7^4 matrices (so exactly one projective conjugator).
* `classes12_E`, `classes12_H`: the 24 matrices give exactly 12 projective classes (both representations);
  `kernel_two`: the classes of `1` and `Z` coincide and no other.
* `pgl_336`: 336 normalized invertible matrices, i.e. `|PGL_2(F_7)| = 336 = 12 * 28`.
* `det_scale`: `det (l A) = l^2 det A` for all `l, A`, so the determinant-square-class (Legendre) character of the
  determinant is well defined on `PGL_2(F_7)`.

## NOT proved here
That the finite sets above are the repo's type `Y_7 = Gamma_7 \ PGL_2(F_7)` (no bridge to `SectionA2.PGL2`,
`Csub`, or the repo's `Gamma_p` is built); the identification of the 28 cosets with the supersingular vertices
of any isogeny graph; any Hecke equivariance; the Weil pairing; `RPEigen` (OPEN).  The geometric matrices come from the
FINITE model `DeuringTorsion7` (cited: that model is all of `E[7]`).
-/

open DeuringAut

namespace DeuringConjugacy7

abbrev M2 := DeuringTorsion7.Mat2

/-- `z / 2` modulo 7 for an integer `z`. -/
def r7 (z : ℤ) : ℕ := (z * 4 % 7).toNat

/-- `psi 2 3` of the (doubled-coordinate) quaternion `z`, entries mod 7. -/
def psiN (z : DeuringHurwitz.D4) : M2 :=
  let a := r7 z.1
  let b := r7 z.2.1
  let c := r7 z.2.2.1
  let d := r7 z.2.2.2
  ⟨(a + 2 * c + 4 * d) % 7, (6 * b + 3 * c + 2 * d) % 7, (b + 3 * c + 2 * d) % 7, (a + 5 * c + 3 * d) % 7⟩

def rhoH (g : AutE) : M2 := psiN (DeuringHurwitz.Zc g)

def Bm : M2 := ⟨1, 2, 2, 6⟩

theorem rhoH_mul : ∀ a b : AutE, rhoH (a * b) = (rhoH a).mul (rhoH b) := by decide +kernel
theorem rhoH_det : ∀ g : AutE, (rhoH g).det = 1 := by decide +kernel
theorem B_det : Bm.det = 2 := by decide +kernel

theorem intertwine : ∀ g : AutE, (DeuringTorsion7.mat g).mul Bm = Bm.mul (rhoH g) := by decide +kernel

theorem mat_named :
    DeuringTorsion7.mat DeuringHurwitz.Iel = ⟨0, 1, 6, 0⟩ ∧
    DeuringTorsion7.mat DeuringHurwitz.Jel = ⟨4, 2, 2, 3⟩ ∧
    DeuringTorsion7.mat DeuringHurwitz.Kel = ⟨2, 3, 3, 5⟩ ∧
    DeuringTorsion7.mat DeuringHurwitz.Cel = ⟨0, 4, 5, 6⟩ ∧
    DeuringTorsion7.mat DeuringHurwitz.Zel = ⟨6, 0, 0, 6⟩ := by decide +kernel

theorem rhoH_named :
    rhoH DeuringHurwitz.Iel = ⟨0, 6, 1, 0⟩ ∧
    rhoH DeuringHurwitz.Jel = ⟨2, 3, 3, 5⟩ ∧
    rhoH DeuringHurwitz.Kel = ⟨4, 2, 2, 3⟩ ∧
    rhoH DeuringHurwitz.Cel = ⟨0, 5, 4, 6⟩ ∧
    rhoH DeuringHurwitz.Zel = ⟨6, 0, 0, 6⟩ := by decide +kernel

/-- Linear combination `α 1 + β rho(i) + γ rho(j) + δ rho(i) rho(j)` (entries mod 7). -/
def lin (α β γ δ : ℕ) : M2 :=
  let i := rhoH DeuringHurwitz.Iel
  let j := rhoH DeuringHurwitz.Jel
  let ij := i.mul j
  ⟨(α + β * i.a + γ * j.a + δ * ij.a) % 7, (β * i.b + γ * j.b + δ * ij.b) % 7,
   (β * i.c + γ * j.c + δ * ij.c) % 7, (α + β * i.d + γ * j.d + δ * ij.d) % 7⟩

theorem algebra_generated :
    ∀ α ∈ List.range 7, ∀ β ∈ List.range 7, ∀ γ ∈ List.range 7, ∀ δ ∈ List.range 7,
      lin α β γ δ = ⟨0, 0, 0, 0⟩ → α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0 := by decide +kernel

/-- Every matrix over `F_7` as 4 digits. -/
def cands : List M2 := (List.range 2401).map (fun n => ⟨n / 343, n / 49 % 7, n / 7 % 7, n % 7⟩)

theorem uniqueness :
    ∀ X ∈ cands, X.det ≠ 0 →
      (⟨0, 1, 6, 0⟩ : M2).mul X = X.mul ⟨0, 6, 1, 0⟩ →
      (⟨4, 2, 2, 3⟩ : M2).mul X = X.mul ⟨2, 3, 3, 5⟩ →
      (⟨0, 4, 5, 6⟩ : M2).mul X = X.mul ⟨0, 5, 4, 6⟩ →
      ∃ l ∈ List.range 7, l ≠ 0 ∧ X = ⟨l * 1 % 7, l * 2 % 7, l * 2 % 7, l * 6 % 7⟩ := by
  decide +kernel

def isSolution (X : M2) : Bool :=
  decide (X.det ≠ 0) &&
  decide ((⟨0, 1, 6, 0⟩ : M2).mul X = X.mul ⟨0, 6, 1, 0⟩) &&
  decide ((⟨4, 2, 2, 3⟩ : M2).mul X = X.mul ⟨2, 3, 3, 5⟩) &&
  decide ((⟨0, 4, 5, 6⟩ : M2).mul X = X.mul ⟨0, 5, 4, 6⟩)

theorem count_six : (cands.filter isSolution).length = 6 := by decide +kernel

/-! ## Projective classes -/

def inv7 (n : ℕ) : ℕ := [0, 1, 4, 5, 2, 3, 6].getD (n % 7) 0

def firstNZ (A : M2) : ℕ :=
  if A.a ≠ 0 then A.a else if A.b ≠ 0 then A.b else if A.c ≠ 0 then A.c else A.d

/-- Normalized representative: scale so that the first nonzero entry is 1. -/
def pnorm (A : M2) : M2 :=
  let l := inv7 (firstNZ A)
  ⟨A.a * l % 7, A.b * l % 7, A.c * l % 7, A.d * l % 7⟩

theorem classes12_E :
    (Finset.univ.image (fun g : AutE => pnorm (DeuringTorsion7.mat g))).card = 12 := by decide +kernel

theorem classes12_H :
    (Finset.univ.image (fun g : AutE => pnorm (rhoH g))).card = 12 := by decide +kernel

theorem kernel_two :
    (Finset.univ.filter (fun g : AutE => pnorm (DeuringTorsion7.mat g) = pnorm (DeuringTorsion7.mat 1))).card = 2 := by
  decide +kernel

theorem pgl_336 : (cands.filter (fun X => decide (X.det ≠ 0) && decide (pnorm X = X))).length = 336 := by
  decide +kernel

theorem pgl_index : 336 = 12 * 28 := by norm_num

def scale (l : ℕ) (A : M2) : M2 := ⟨l * A.a % 7, l * A.b % 7, l * A.c % 7, l * A.d % 7⟩

theorem det_scale : ∀ l ∈ List.range 7, ∀ A ∈ cands, (scale l A).det = (l * l * A.det) % 7 := by
  decide +kernel

end DeuringConjugacy7

#print axioms DeuringConjugacy7.rhoH_mul
#print axioms DeuringConjugacy7.rhoH_det
#print axioms DeuringConjugacy7.B_det
#print axioms DeuringConjugacy7.intertwine
#print axioms DeuringConjugacy7.mat_named
#print axioms DeuringConjugacy7.rhoH_named
#print axioms DeuringConjugacy7.algebra_generated
#print axioms DeuringConjugacy7.uniqueness
#print axioms DeuringConjugacy7.count_six
#print axioms DeuringConjugacy7.classes12_E
#print axioms DeuringConjugacy7.classes12_H
#print axioms DeuringConjugacy7.kernel_two
#print axioms DeuringConjugacy7.pgl_336
#print axioms DeuringConjugacy7.det_scale
