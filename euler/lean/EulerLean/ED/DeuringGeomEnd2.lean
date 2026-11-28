import Mathlib
import DeuringAut
import DeuringGeomEnd

/-!
# DeuringGeomEnd2.lean   (UNTESTED when written: CI is the only compiler)

Composition law and the quaternion relations for the geometric action of `DeuringGeomEnd`, as equalities
in the ring `AddMonoid.End (E K).Point` (Mathlib's point group of `y^2 + y = x^3` over a field `K` of
characteristic 2 containing a root `ω` of `ω^2 + ω + 1`).

## Proved here (if CI is green)
* `actPt_comp` : `actPt h1 (actPt h2 P) = actPt h3 P` when the parameters compose (`DeuringAut.comp`).
* `actPt_Z` : the parameter `(1,0,1)` acts as `P ↦ -P`; `actPt_E` : `(1,0,0)` acts as the identity.
* The generators `Iel, Jel, Kel, Cel` of `DeuringHecke3Arithmetic` as endomorphisms:
  `I*I = J*J = K*K = -1`, `I*J = K`, `J*K = I`, `K*I = J`, `J*I = -K`, `K*J = -I`, `I*K = -J`,
  `C*C*C = 1`, `C*I = J*C`, `C*J = K*C`, `C*K = I*C`.

## NOT proved here
The identity `2*C = -(1+I+J+K)` (it needs the addition formulas pointwise; see the next module);
that `AddMonoid.End` is a division ring or equals the algebraic endomorphism ring; the action on `E[3]`.
-/

open WeierstrassCurve WeierstrassCurve.Affine DeuringAut DeuringGeomEnd

namespace DeuringGeomEnd2

section
variable {K : Type*} [Field K] [DecidableEq K] [CharP K 2]
variable {u1 s1 t1 u2 s2 t2 u3 s3 t3 : K} {ω : K}

theorem actPt_comp (h1 : AdmK u1 s1 t1) (h2 : AdmK u2 s2 t2) (h3 : AdmK u3 s3 t3)
    (e1 : u3 = u1 * u2) (e2 : s3 = u1 * s2 + s1) (e3 : t3 = t1 + t2 + u1 ^ 2 * s1 * s2 ^ 2)
    (P : (E K).Point) : actPt h1 (actPt h2 P) = actPt h3 P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  · rw [actPt_some, actPt_some, actPt_some]
    subst e1 e2 e3
    apply some_eq
    · linear_combination (-(u1 * s2 * s1)) * (two_zero (K := K))
    · linear_combination t2 * h1.hu

theorem mulHom (h1 : AdmK u1 s1 t1) (h2 : AdmK u2 s2 t2) (h3 : AdmK u3 s3 t3)
    (e1 : u3 = u1 * u2) (e2 : s3 = u1 * s2 + s1) (e3 : t3 = t1 + t2 + u1 ^ 2 * s1 * s2 ^ 2) :
    (actHom h1 : AddMonoid.End (E K).Point) * actHom h2 = actHom h3 := by
  ext P
  exact actPt_comp h1 h2 h3 e1 e2 e3 P

theorem actPt_Z (h : AdmK (1 : K) 0 1) (P : (E K).Point) : actPt h P = -P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  · rw [actPt_some, Point.neg_some]
    apply some_eq
    · ring
    · rw [negY_E]; ring

theorem actPt_E (h : AdmK (1 : K) 0 0) (P : (E K).Point) : actPt h P = P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  · rw [actPt_some]
    apply some_eq <;> ring

lemma admZ (hω : ω ^ 2 + ω + 1 = 0) : AdmK (1 : K) (0) (1) :=
  ⟨by ring, by ring, by linear_combination (1) * (two_zero (K := K))⟩

lemma admI (hω : ω ^ 2 + ω + 1 = 0) : AdmK (1 : K) (1) (ω^2) :=
  ⟨by ring, by ring, by linear_combination (ω^2 - ω + 1) * hω + (-1) * (two_zero (K := K))⟩

lemma admJ (hω : ω ^ 2 + ω + 1 = 0) : AdmK (1 : K) (ω) (ω^2) :=
  ⟨by ring, by linear_combination (ω^2 - ω) * hω, by linear_combination (-ω^4 + ω^3 + ω^2 - 2*ω + 2) * hω + (-1) * (two_zero (K := K))⟩

lemma admK (hω : ω ^ 2 + ω + 1 = 0) : AdmK (1 : K) (ω^2) (ω^2) :=
  ⟨by ring, by linear_combination (ω^6 - ω^5 + ω^3 - ω^2) * hω, by linear_combination (-ω^10 + ω^9 - ω^7 + ω^6 - ω^4 + ω^3 + ω^2 - 2*ω + 2) * hω + (-1) * (two_zero (K := K))⟩

lemma admC (hω : ω ^ 2 + ω + 1 = 0) : AdmK (ω : K) (0) (0) :=
  ⟨by linear_combination (ω - 1) * hω, by ring, by ring⟩

lemma admX (hω : ω ^ 2 + ω + 1 = 0) : AdmK (1 : K) (ω^2) (ω) :=
  ⟨by ring, by linear_combination (ω^6 - ω^5 + ω^3 - ω^2) * hω, by linear_combination (-ω^10 + ω^9 - ω^7 + ω^6 - ω^4 + ω^3 - ω + 2) * hω + (-1) * (two_zero (K := K))⟩

lemma admY1 (hω : ω ^ 2 + ω + 1 = 0) : AdmK (1 : K) (1) (ω) :=
  ⟨by ring, by ring, by linear_combination (1) * hω + (-1) * (two_zero (K := K))⟩

lemma admY2 (hω : ω ^ 2 + ω + 1 = 0) : AdmK (1 : K) (ω) (ω) :=
  ⟨by ring, by linear_combination (ω^2 - ω) * hω, by linear_combination (-ω^4 + ω^3 - ω + 2) * hω + (-1) * (two_zero (K := K))⟩

lemma admCI (hω : ω ^ 2 + ω + 1 = 0) : AdmK (ω : K) (ω) (ω^2) :=
  ⟨by linear_combination (ω - 1) * hω, by linear_combination (ω^2 - ω) * hω, by linear_combination (-ω^4 + ω^3 + ω^2 - 2*ω + 2) * hω + (-1) * (two_zero (K := K))⟩

lemma admCJ (hω : ω ^ 2 + ω + 1 = 0) : AdmK (ω : K) (ω^2) (ω^2) :=
  ⟨by linear_combination (ω - 1) * hω, by linear_combination (ω^6 - ω^5 + ω^3 - ω^2) * hω, by linear_combination (-ω^10 + ω^9 - ω^7 + ω^6 - ω^4 + ω^3 + ω^2 - 2*ω + 2) * hω + (-1) * (two_zero (K := K))⟩

lemma admCK (hω : ω ^ 2 + ω + 1 = 0) : AdmK (ω : K) (1) (ω^2) :=
  ⟨by linear_combination (ω - 1) * hω, by ring, by linear_combination (ω^2 - ω + 1) * hω + (-1) * (two_zero (K := K))⟩

lemma admW2 (hω : ω ^ 2 + ω + 1 = 0) : AdmK (ω^2 : K) (0) (0) :=
  ⟨by linear_combination (ω^4 - ω^3 + ω - 1) * hω, by ring, by ring⟩

lemma admE (hω : ω ^ 2 + ω + 1 = 0) : AdmK (1 : K) (0) (0) :=
  ⟨by ring, by ring, by ring⟩

lemma mulII (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admI hω) : AddMonoid.End (E K).Point) * actHom (admI hω) = actHom (admZ hω) :=
  mulHom _ _ _ (by ring) (by linear_combination (-1) * (two_zero (K := K))) (by linear_combination (-2) * hω + (ω + 1) * (two_zero (K := K)))

lemma mulJJ (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admJ hω) : AddMonoid.End (E K).Point) * actHom (admJ hω) = actHom (admZ hω) :=
  mulHom _ _ _ (by ring) (by linear_combination (-ω) * (two_zero (K := K))) (by linear_combination (-ω - 1) * hω + (ω + 1) * (two_zero (K := K)))

lemma mulKK (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admK hω) : AddMonoid.End (E K).Point) * actHom (admK hω) = actHom (admZ hω) :=
  mulHom _ _ _ (by ring) (by linear_combination (-2) * hω + (ω + 1) * (two_zero (K := K))) (by linear_combination (-ω^4 + ω^3 - ω - 1) * hω + (ω + 1) * (two_zero (K := K)))

lemma mulIJ (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admI hω) : AddMonoid.End (E K).Point) * actHom (admJ hω) = actHom (admK hω) :=
  mulHom _ _ _ (by ring) (by linear_combination (1) * hω + (-ω - 1) * (two_zero (K := K))) (by linear_combination (-2) * hω + (ω + 1) * (two_zero (K := K)))

lemma mulJK (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admJ hω) : AddMonoid.End (E K).Point) * actHom (admK hω) = actHom (admI hω) :=
  mulHom _ _ _ (by ring) (by linear_combination (-1) * hω + (1) * (two_zero (K := K))) (by linear_combination (-ω^3 + ω^2 - 2) * hω + (ω + 1) * (two_zero (K := K)))

lemma mulKI (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admK hω) : AddMonoid.End (E K).Point) * actHom (admI hω) = actHom (admJ hω) :=
  mulHom _ _ _ (by ring) (by linear_combination (-1) * hω + (ω) * (two_zero (K := K))) (by linear_combination (-2) * hω + (ω + 1) * (two_zero (K := K)))

lemma mulJI (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admJ hω) : AddMonoid.End (E K).Point) * actHom (admI hω) = actHom (admX hω) :=
  mulHom _ _ _ (by ring) (by linear_combination (1) * hω + (-ω - 1) * (two_zero (K := K))) (by linear_combination (-2) * hω + (ω + 1) * (two_zero (K := K)))

lemma mulZK (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admZ hω) : AddMonoid.End (E K).Point) * actHom (admK hω) = actHom (admX hω) :=
  mulHom _ _ _ (by ring) (by ring) (by linear_combination (-1) * hω + (ω) * (two_zero (K := K)))

lemma mulKJ (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admK hω) : AddMonoid.End (E K).Point) * actHom (admJ hω) = actHom (admY1 hω) :=
  mulHom _ _ _ (by ring) (by linear_combination (-1) * hω + (1) * (two_zero (K := K))) (by linear_combination (-ω^2 + ω - 2) * hω + (ω + 1) * (two_zero (K := K)))

lemma mulZI (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admZ hω) : AddMonoid.End (E K).Point) * actHom (admI hω) = actHom (admY1 hω) :=
  mulHom _ _ _ (by ring) (by ring) (by linear_combination (-1) * hω + (ω) * (two_zero (K := K)))

lemma mulIK (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admI hω) : AddMonoid.End (E K).Point) * actHom (admK hω) = actHom (admY2 hω) :=
  mulHom _ _ _ (by ring) (by linear_combination (-1) * hω + (ω) * (two_zero (K := K))) (by linear_combination (-ω^2 + ω - 2) * hω + (ω + 1) * (two_zero (K := K)))

lemma mulZJ (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admZ hω) : AddMonoid.End (E K).Point) * actHom (admJ hω) = actHom (admY2 hω) :=
  mulHom _ _ _ (by ring) (by ring) (by linear_combination (-1) * hω + (ω) * (two_zero (K := K)))

lemma mulCC (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admC hω) : AddMonoid.End (E K).Point) * actHom (admC hω) = actHom (admW2 hω) :=
  mulHom _ _ _ (by ring) (by ring) (by ring)

lemma mulW2C (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admW2 hω) : AddMonoid.End (E K).Point) * actHom (admC hω) = actHom (admE hω) :=
  mulHom _ _ _ (by linear_combination (1 - ω) * hω) (by ring) (by ring)

lemma mulCI (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admC hω) : AddMonoid.End (E K).Point) * actHom (admI hω) = actHom (admCI hω) :=
  mulHom _ _ _ (by ring) (by ring) (by ring)

lemma mulJC (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admJ hω) : AddMonoid.End (E K).Point) * actHom (admC hω) = actHom (admCI hω) :=
  mulHom _ _ _ (by ring) (by ring) (by ring)

lemma mulCJ (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admC hω) : AddMonoid.End (E K).Point) * actHom (admJ hω) = actHom (admCJ hω) :=
  mulHom _ _ _ (by ring) (by ring) (by ring)

lemma mulKC (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admK hω) : AddMonoid.End (E K).Point) * actHom (admC hω) = actHom (admCJ hω) :=
  mulHom _ _ _ (by ring) (by ring) (by ring)

lemma mulCK (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admC hω) : AddMonoid.End (E K).Point) * actHom (admK hω) = actHom (admCK hω) :=
  mulHom _ _ _ (by ring) (by linear_combination (1 - ω) * hω) (by ring)

lemma mulIC (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admI hω) : AddMonoid.End (E K).Point) * actHom (admC hω) = actHom (admCK hω) :=
  mulHom _ _ _ (by ring) (by ring) (by ring)

theorem actHom_Z (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admZ hω) : AddMonoid.End (E K).Point) = -1 := by
  ext P
  first | exact actPt_Z (admZ hω) P | simpa using actPt_Z (admZ hω) P

theorem actHom_E (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admE hω) : AddMonoid.End (E K).Point) = 1 := by
  ext P
  first | exact actPt_E (admE hω) P | simpa using actPt_E (admE hω) P

theorem relII (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admI hω) : AddMonoid.End (E K).Point) * actHom (admI hω) = -1 := by
  rw [mulII hω, actHom_Z hω]

theorem relJJ (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admJ hω) : AddMonoid.End (E K).Point) * actHom (admJ hω) = -1 := by
  rw [mulJJ hω, actHom_Z hω]

theorem relKK (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admK hω) : AddMonoid.End (E K).Point) * actHom (admK hω) = -1 := by
  rw [mulKK hω, actHom_Z hω]

theorem relIJ (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admI hω) : AddMonoid.End (E K).Point) * actHom (admJ hω) = actHom (admK hω) :=
  mulIJ hω

theorem relJK (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admJ hω) : AddMonoid.End (E K).Point) * actHom (admK hω) = actHom (admI hω) :=
  mulJK hω

theorem relKI (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admK hω) : AddMonoid.End (E K).Point) * actHom (admI hω) = actHom (admJ hω) :=
  mulKI hω

theorem relJI (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admJ hω) : AddMonoid.End (E K).Point) * actHom (admI hω) = -actHom (admK hω) := by
  rw [mulJI hω, ← mulZK hω, actHom_Z hω, neg_mul, one_mul]

theorem relKJ (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admK hω) : AddMonoid.End (E K).Point) * actHom (admJ hω) = -actHom (admI hω) := by
  rw [mulKJ hω, ← mulZI hω, actHom_Z hω, neg_mul, one_mul]

theorem relIK (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admI hω) : AddMonoid.End (E K).Point) * actHom (admK hω) = -actHom (admJ hω) := by
  rw [mulIK hω, ← mulZJ hω, actHom_Z hω, neg_mul, one_mul]

theorem relC3 (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admC hω) : AddMonoid.End (E K).Point) * actHom (admC hω) * actHom (admC hω) = 1 := by
  rw [mulCC hω, mulW2C hω, actHom_E hω]

theorem relCI (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admC hω) : AddMonoid.End (E K).Point) * actHom (admI hω) =
      actHom (admJ hω) * actHom (admC hω) := by
  rw [mulCI hω, mulJC hω]

theorem relCJ (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admC hω) : AddMonoid.End (E K).Point) * actHom (admJ hω) =
      actHom (admK hω) * actHom (admC hω) := by
  rw [mulCJ hω, mulKC hω]

theorem relCK (hω : ω ^ 2 + ω + 1 = 0) :
    (actHom (admC hω) : AddMonoid.End (E K).Point) * actHom (admK hω) =
      actHom (admI hω) * actHom (admC hω) := by
  rw [mulCK hω, mulIC hω]

end

end DeuringGeomEnd2

#print axioms DeuringGeomEnd2.actPt_comp
#print axioms DeuringGeomEnd2.mulHom
#print axioms DeuringGeomEnd2.actPt_Z
#print axioms DeuringGeomEnd2.actPt_E
#print axioms DeuringGeomEnd2.actHom_Z
#print axioms DeuringGeomEnd2.actHom_E
#print axioms DeuringGeomEnd2.relII
#print axioms DeuringGeomEnd2.relJJ
#print axioms DeuringGeomEnd2.relKK
#print axioms DeuringGeomEnd2.relIJ
#print axioms DeuringGeomEnd2.relJK
#print axioms DeuringGeomEnd2.relKI
#print axioms DeuringGeomEnd2.relJI
#print axioms DeuringGeomEnd2.relKJ
#print axioms DeuringGeomEnd2.relIK
#print axioms DeuringGeomEnd2.relC3
#print axioms DeuringGeomEnd2.relCI
#print axioms DeuringGeomEnd2.relCJ
#print axioms DeuringGeomEnd2.relCK
