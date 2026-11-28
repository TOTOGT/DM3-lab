import Mathlib
import DeuringEndArithmetic

/-!
# DeuringEndAdditive.lean   (UNTESTED when written: CI is the only compiler)

An elementary route to the additive Hurwitz identity `2 C = -(1 + I + J + K)` that avoids the centralizer-dimension
theorem (and the hypothesis `W = 4` of `DeuringEndArithmetic.two_C_eq_A_of_W`).

Setting: a division ring `R` of characteristic zero (the intended instance is the rational endomorphism algebra of E,
which has no zero divisors: NOT proved here), with `I J K C : R` satisfying the quaternion relations, `C^3 = 1` and the
cyclic conjugation `C I = J C`, `C J = K C`, `C K = I C` (the orientation of the named generators `Iel, Jel, Kel, Cel`
of `DeuringHurwitz`: `C_conj : Cel * Iel * Cel⁻¹ = Jel` etc.).

Proof (division-free form of the `D = A/2`, `U = D⁻¹ C` argument): with `S = 1+I+J+K`, `A = -S`, put `V = C² A`.
* `V` commutes with `I` (both `A` and `C` conjugate `I ↦ J ↦ K ↦ I`), and with `A` and `C`.
* `V³ = C⁶ A³ = 8`, so `(V - 2)(V² + 2V + 4) = 0`.
* `A² + 2A + 4 = 0` (from `S² = 2S - 4`), so `V² + 2V + 4 = 0` forces `(V - A)(V + 2 + A) = 0`.
* `V = A` and `V = -2 - A` each make `A` commute with `I`; but `A I = J A` and `A` is invertible (`A³ = 8`), so
  `I = J`, which contradicts the relations in characteristic zero (`I_ne_J`).
* Hence `V = 2`, i.e. `C² A = 2`, and multiplying by `C` gives `A = 2 C`.

## Proved here (if CI is green): `I_ne_J`, `two_C_eq_negS`.
## NOT proved here
That `End(E) ⊗ ℚ` is a division ring, that `I, J, K, C` (images of the automorphisms) satisfy these relations in it
(the relations are kernel-checked on `AutE` in `DeuringHurwitz`; their transport to End(E) needs the realization of
`AutE` as a group of endomorphisms), the Deuring identification, anything about isogenies or degrees, RPEigen.
-/

namespace DeuringEndAdditive

open DeuringEndArithmetic

variable {R : Type*} [DivisionRing R] [CharZero R] {I J K C : R}

theorem I_ne_J (hI : I * I = -1) (hIJ : I * J = K) (hKI : K * I = J) : I ≠ J := by
  intro h
  rw [← h] at hIJ hKI
  have hK : K = -1 := by rw [← hIJ, hI]
  rw [hK] at hKI
  have h1 : (-1 : R) * I = -I := by noncomm_ring
  rw [h1] at hKI
  have h2 : (2 : R) * I = 0 := by
    calc (2 : R) * I = I + I := two_mul I
      _ = -I + I := by rw [hKI]
      _ = 0 := neg_add_cancel I
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact two_ne_zero h3
  · rw [h3] at hI
    simp at hI

theorem two_C_eq_negS (hI : I * I = -1) (hJ : J * J = -1) (hK : K * K = -1)
    (hIJ : I * J = K) (hJK : J * K = I) (hKI : K * I = J)
    (hCI : C * I = J * C) (hCJ : C * J = K * C) (hCK : C * K = I * C) (hC : C * C * C = 1) :
    2 * C = -(1 + I + J + K) := by
  obtain ⟨A, hAdef⟩ : ∃ A : R, A = -(1 + I + J + K) := ⟨_, rfl⟩
  have hS := S_sq hI hJ hK hIJ hJK hKI
  have hA3 : A * A * A = 8 := by rw [hAdef]; exact A_cube hS
  have hAI : A * I = J * A := by rw [hAdef]; exact A_I hI hJ hK hIJ hJK hKI
  have hAA : A * A + 2 * A + 4 = 0 := by
    rw [hAdef]
    have e : (-(1 + I + J + K)) * (-(1 + I + J + K)) = (1 + I + J + K) * (1 + I + J + K) := by
      noncomm_ring
    rw [e, hS]
    noncomm_ring
  have hCA : C * A = A * C := by
    rw [hAdef]
    have h := C_comm_S hCI hCJ hCK
    calc C * (-(1 + I + J + K)) = -(C * (1 + I + J + K)) := by noncomm_ring
      _ = -((1 + I + J + K) * C) := by rw [h]
      _ = (-(1 + I + J + K)) * C := by noncomm_ring
  obtain ⟨V, hV⟩ : ∃ V : R, V = C * C * A := ⟨_, rfl⟩
  have hVI : V * I = I * V := by
    rw [hV]
    calc C * C * A * I = C * C * (A * I) := by noncomm_ring
      _ = C * C * (J * A) := by rw [hAI]
      _ = C * (C * J) * A := by noncomm_ring
      _ = C * (K * C) * A := by rw [hCJ]
      _ = (C * K) * C * A := by noncomm_ring
      _ = (I * C) * C * A := by rw [hCK]
      _ = I * (C * C * A) := by noncomm_ring
  have hVA : V * A = A * V := by
    rw [hV]
    calc C * C * A * A = C * (C * A) * A := by noncomm_ring
      _ = C * (A * C) * A := by rw [hCA]
      _ = (C * A) * C * A := by noncomm_ring
      _ = (A * C) * C * A := by rw [hCA]
      _ = A * (C * C * A) := by noncomm_ring
  have hV3 : V * V * V = 8 := by
    have hcomm : Commute (C * C) A := by
      show (C * C) * A = A * (C * C)
      calc (C * C) * A = C * (C * A) := mul_assoc _ _ _
        _ = C * (A * C) := by rw [hCA]
        _ = (C * A) * C := (mul_assoc _ _ _).symm
        _ = (A * C) * C := by rw [hCA]
        _ = A * (C * C) := mul_assoc _ _ _
    have hVV : V * V * V = V ^ 3 := by rw [pow_succ, pow_two]
    have hA3' : A ^ 3 = 8 := by rw [pow_succ, pow_two]; exact hA3
    have hC6 : (C * C) ^ 3 = 1 := by
      calc (C * C) ^ 3 = (C * C * C) * (C * C * C) := by noncomm_ring
        _ = 1 := by rw [hC]; simp
    rw [hVV, hV, hcomm.mul_pow, hC6, hA3', one_mul]
  have hnotcomm : A * I = I * A → False := by
    intro h
    have h1 : (I - J) * A = 0 := by
      calc (I - J) * A = I * A - J * A := by noncomm_ring
        _ = A * I - J * A := by rw [h]
        _ = 0 := by rw [hAI]; simp
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact I_ne_J hI hIJ hKI (sub_eq_zero.mp h2)
    · have h3 : A * A * A = 0 := by rw [h2]; simp
      rw [hA3] at h3
      exact (by norm_num : (8 : R) ≠ 0) h3
  have hfac : (V - 2) * (V * V + 2 * V + 4) = 0 := by
    have e : (V - 2) * (V * V + 2 * V + 4) = V * V * V - 8 := by
      noncomm_ring
      norm_num [zsmul_eq_mul]
    rw [e, hV3]; simp
  rcases mul_eq_zero.mp hfac with h | h
  · have hV2 : V = 2 := sub_eq_zero.mp h
    have hA : A = C * V := by
      rw [hV]
      calc A = (C * C * C) * A := by rw [hC, one_mul]
        _ = C * (C * C * A) := by noncomm_ring
    rw [hV2] at hA
    rw [← hAdef, hA]
    noncomm_ring
  · have hfac2 : (V - A) * (V + 2 + A) = 0 := by
      have e : (V - A) * (V + 2 + A)
          = (V * V + 2 * V + 4) - (A * A + 2 * A + 4) + (V * A - A * V) := by noncomm_ring
      rw [e, h, hAA, hVA]; simp
    rcases mul_eq_zero.mp hfac2 with h' | h'
    · have hVA' : V = A := sub_eq_zero.mp h'
      rw [hVA'] at hVI
      exact (hnotcomm hVI).elim
    · have hVneg : V = -(2 + A) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← add_assoc]; exact h'
      rw [hVneg] at hVI
      have e1 : (-(2 + A)) * I = -(2 * I) - A * I := by noncomm_ring
      have e2 : I * (-(2 + A)) = -(2 * I) - I * A := by noncomm_ring
      rw [e1, e2] at hVI
      exact (hnotcomm (sub_right_inj.mp hVI)).elim

#print axioms I_ne_J
#print axioms two_C_eq_negS

end DeuringEndAdditive
