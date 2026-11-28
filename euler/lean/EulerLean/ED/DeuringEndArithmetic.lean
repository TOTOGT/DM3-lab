import Mathlib

/-!
# DeuringEndArithmetic.lean   (UNTESTED when written: CI is the only compiler)

RING-LEVEL arithmetic behind the additive identity `2 C = -(1 + I + J + K)` for Hurwitz generators.

Everything here is stated for an ARBITRARY (noncommutative) ring `R` with elements `I J K C` satisfying
hypotheses that are meant to be instantiated later in the GEOMETRIC endomorphism ring of `E`
(once the multiplicative relations proved on `AutE` in `DeuringHurwitz` have been transported there, with `Z = [-1]`).
It is NOT a statement about an abstract quaternion algebra standing in for `End(E)`.

## Proved here (if CI is green)
* `anti_JI`, `anti_IK`, `anti_KJ`: from `I^2 = J^2 = K^2 = -1`, `IJ = K`, `JK = I`, `KI = J` one gets `JI = -K`,
  `IK = -J`, `KJ = -I`.
* `S_sq`: `S^2 = 2 S - 4` for `S = 1 + I + J + K`.  `cube_of_sq`: any `S` with `S^2 = 2S - 4` has `S^3 = -8`.
  `A_cube`: `A = -S` has `A^3 = 8`.
* `A_I`, `A_J`, `A_K`: `A I = J A`, `A J = K A`, `A K = I A`.
* `C_comm_S`: if `C I = J C`, `C J = K C`, `C K = I C` then `C S = S C`.
* `W_comm_I/J/K`: `W = A^2 C` commutes with `I`, `J`, `K` (needs the intertwinings for `A` and `C`).
* `W_cube`: `W^3 = 64` if `C^3 = 1` and `C` commutes with `A`.
* `two_C_eq_A_of_W`: IF `W = 4` then `8 C = 4 A`, and in a ring that is a domain of characteristic 0, `2 C = A`.

## NOT proved here (the hypothesis that closes the loop)
`W = 4`.  `B = W/4` is a cube root of unity commuting with `I, J, K`; concluding `B = 1` needs that the centralizer
of the quaternion subalgebra inside `End^0(E)` is `Q` (a dimension bound for endomorphism algebras of elliptic
curves, cited, not formalized here) and that `W/4` is rational.  Hence the geometric identity
`2 C = -(1 + I + J + K)` in `End(E)` is NOT established by this file.  Nothing here concerns `RPEigen`.
-/

namespace DeuringEndArithmetic

variable {R : Type*} [Ring R]

/-- Numerals as sums of `1`, so that `abel1` can treat them as additive combinations. -/
theorem num4 : (4 : R) = 1 + 1 + 1 + 1 := by norm_num

theorem num8 : (8 : R) = (1 + 1 + 1 + 1) + (1 + 1 + 1 + 1) := by norm_num

section quat
variable {I J K : R}

theorem anti_JI (hJK : J * K = I) (hJ : J * J = -1) (hK : K * K = -1) : J * I = -K := by
  calc J * I = J * (J * K) := by rw [hJK]
    _ = (J * J) * K := (mul_assoc _ _ _).symm
    _ = -K := by rw [hJ]; noncomm_ring

theorem anti_IK (hIJ : I * J = K) (hI : I * I = -1) : I * K = -J := by
  calc I * K = I * (I * J) := by rw [hIJ]
    _ = (I * I) * J := (mul_assoc _ _ _).symm
    _ = -J := by rw [hI]; noncomm_ring

theorem anti_KJ (hIJ : I * J = K) (hJ : J * J = -1) : K * J = -I := by
  calc K * J = (I * J) * J := by rw [hIJ]
    _ = I * (J * J) := mul_assoc _ _ _
    _ = -I := by rw [hJ]; noncomm_ring

theorem S_sq (hI : I * I = -1) (hJ : J * J = -1) (hK : K * K = -1)
    (hIJ : I * J = K) (hJK : J * K = I) (hKI : K * I = J) :
    (1 + I + J + K) * (1 + I + J + K) = 2 * (1 + I + J + K) - 4 := by
  have hJI := anti_JI hJK hJ hK
  have hIK := anti_IK hIJ hI
  have hKJ := anti_KJ hIJ hJ
  have e : (1 + I + J + K) * (1 + I + J + K) =
      (1 + I + J + K) + (I + I * I + I * J + I * K) + (J + J * I + J * J + J * K)
        + (K + K * I + K * J + K * K) := by noncomm_ring
  rw [e, hI, hJ, hK, hIJ, hJK, hKI, hJI, hIK, hKJ]
  rw [two_mul, (num4 (R := R))]
  abel1

end quat

theorem cube_of_sq {S : R} (h : S * S = 2 * S - 4) : S * S * S = -8 := by
  have e : S * S * S = (S * S) * S := rfl
  have e2 : (2 * S - 4) * S = 2 * (S * S) - 4 * S := by noncomm_ring
  rw [e, h, e2, h]
  rw [(num8 (R := R)), (num4 (R := R))]
  simp only [mul_sub, two_mul, add_mul, one_mul]
  abel1

theorem A_cube {S : R} (h : S * S = 2 * S - 4) : (-S) * (-S) * (-S) = 8 := by
  have := cube_of_sq h
  have e : (-S) * (-S) * (-S) = -(S * S * S) := by noncomm_ring
  rw [e, this, neg_neg]

section intertwine
variable {I J K : R}

theorem A_I (hI : I * I = -1) (hJ : J * J = -1) (hK : K * K = -1)
    (hIJ : I * J = K) (hJK : J * K = I) (hKI : K * I = J) :
    (-(1 + I + J + K)) * I = J * (-(1 + I + J + K)) := by
  have hJI := anti_JI hJK hJ hK
  have l : (-(1 + I + J + K)) * I = -(I + I * I + J * I + K * I) := by noncomm_ring
  have r : J * (-(1 + I + J + K)) = -(J + J * I + J * J + J * K) := by noncomm_ring
  rw [l, r, hI, hJI, hKI, hJ, hJK]
  first | (noncomm_ring; done) | abel | (simp only [two_mul, sub_eq_add_neg, neg_add]; abel) | (noncomm_ring; abel)

theorem A_J (hI : I * I = -1) (hJ : J * J = -1) (hK : K * K = -1)
    (hIJ : I * J = K) (hJK : J * K = I) (hKI : K * I = J) :
    (-(1 + I + J + K)) * J = K * (-(1 + I + J + K)) := by
  have hKJ := anti_KJ hIJ hJ
  have l : (-(1 + I + J + K)) * J = -(J + I * J + J * J + K * J) := by noncomm_ring
  have r : K * (-(1 + I + J + K)) = -(K + K * I + K * J + K * K) := by noncomm_ring
  rw [l, r, hIJ, hJ, hKJ, hKI, hK]
  first | (noncomm_ring; done) | abel | (simp only [two_mul, sub_eq_add_neg, neg_add]; abel) | (noncomm_ring; abel)

theorem A_K (hI : I * I = -1) (hJ : J * J = -1) (hK : K * K = -1)
    (hIJ : I * J = K) (hJK : J * K = I) (hKI : K * I = J) :
    (-(1 + I + J + K)) * K = I * (-(1 + I + J + K)) := by
  have hIK := anti_IK hIJ hI
  have l : (-(1 + I + J + K)) * K = -(K + I * K + J * K + K * K) := by noncomm_ring
  have r : I * (-(1 + I + J + K)) = -(I + I * I + I * J + I * K) := by noncomm_ring
  rw [l, r, hIK, hJK, hK, hI, hIJ]
  first | (noncomm_ring; done) | abel | (simp only [two_mul, sub_eq_add_neg, neg_add]; abel) | (noncomm_ring; abel)

variable {C : R}

theorem C_comm_S (hCI : C * I = J * C) (hCJ : C * J = K * C) (hCK : C * K = I * C) :
    C * (1 + I + J + K) = (1 + I + J + K) * C := by
  have l : C * (1 + I + J + K) = C + C * I + C * J + C * K := by noncomm_ring
  have r : (1 + I + J + K) * C = C + I * C + J * C + K * C := by noncomm_ring
  rw [l, r, hCI, hCJ, hCK]
  first | (noncomm_ring; done) | abel | (simp only [two_mul, sub_eq_add_neg, neg_add]; abel) | (noncomm_ring; abel)

end intertwine

section W
variable {A I J K C : R}

theorem W_comm_I (hAJ : A * J = K * A) (hAK : A * K = I * A) (hCI : C * I = J * C) :
    (A * A * C) * I = I * (A * A * C) := by
  calc A * A * C * I = A * A * (C * I) := by noncomm_ring
    _ = A * A * (J * C) := by rw [hCI]
    _ = A * (A * J) * C := by noncomm_ring
    _ = A * (K * A) * C := by rw [hAJ]
    _ = (A * K) * A * C := by noncomm_ring
    _ = (I * A) * A * C := by rw [hAK]
    _ = I * (A * A * C) := by noncomm_ring

theorem W_comm_J (hAI : A * I = J * A) (hAK : A * K = I * A) (hCJ : C * J = K * C) :
    (A * A * C) * J = J * (A * A * C) := by
  calc A * A * C * J = A * A * (C * J) := by noncomm_ring
    _ = A * A * (K * C) := by rw [hCJ]
    _ = A * (A * K) * C := by noncomm_ring
    _ = A * (I * A) * C := by rw [hAK]
    _ = (A * I) * A * C := by noncomm_ring
    _ = (J * A) * A * C := by rw [hAI]
    _ = J * (A * A * C) := by noncomm_ring

theorem W_comm_K (hAI : A * I = J * A) (hAJ : A * J = K * A) (hCK : C * K = I * C) :
    (A * A * C) * K = K * (A * A * C) := by
  calc A * A * C * K = A * A * (C * K) := by noncomm_ring
    _ = A * A * (I * C) := by rw [hCK]
    _ = A * (A * I) * C := by noncomm_ring
    _ = A * (J * A) * C := by rw [hAI]
    _ = (A * J) * A * C := by noncomm_ring
    _ = (K * A) * A * C := by rw [hAJ]
    _ = K * (A * A * C) := by noncomm_ring

theorem W_cube (hA : A * A * A = 8) (hC : C * C * C = 1) (hCA : C * A = A * C) :
    (A * A * C) ^ 3 = 64 := by
  have hcomm : Commute (A * A) C := by
    show (A * A) * C = C * (A * A)
    calc (A * A) * C = A * (A * C) := mul_assoc _ _ _
      _ = A * (C * A) := by rw [hCA]
      _ = (A * C) * A := (mul_assoc _ _ _).symm
      _ = (C * A) * A := by rw [hCA]
      _ = C * (A * A) := mul_assoc _ _ _
  rw [hcomm.mul_pow]
  have hA3 : A ^ 3 = 8 := by rw [pow_succ, pow_two]; exact hA
  have hC3 : C ^ 3 = 1 := by rw [pow_succ, pow_two]; exact hC
  have hP : (A * A) ^ 3 = 64 := by
    rw [← pow_two, ← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, hA3]
    norm_num
  rw [hP, hC3]; norm_num

theorem eight_C_of_W (hA : A * A * A = 8) (hW : A * A * C = 4) : 8 * C = 4 * A := by
  calc 8 * C = (A * A * A) * C := by rw [hA]
    _ = A * (A * A * C) := by noncomm_ring
    _ = A * 4 := by rw [hW]
    _ = 4 * A := by noncomm_ring

theorem two_C_eq_A_of_W [NoZeroDivisors R] [CharZero R]
    (hA : A * A * A = 8) (hW : A * A * C = 4) : 2 * C = A := by
  have h := eight_C_of_W hA hW
  have h4 : (4 : R) * (2 * C - A) = 0 := by
    have : (4 : R) * (2 * C - A) = 8 * C - 4 * A := by noncomm_ring
    rw [this, h]; noncomm_ring
  rcases mul_eq_zero.mp h4 with h0 | h0
  · exact absurd h0 (by norm_num)
  · exact sub_eq_zero.mp h0

end W

end DeuringEndArithmetic

#print axioms DeuringEndArithmetic.anti_JI
#print axioms DeuringEndArithmetic.anti_IK
#print axioms DeuringEndArithmetic.anti_KJ
#print axioms DeuringEndArithmetic.S_sq
#print axioms DeuringEndArithmetic.cube_of_sq
#print axioms DeuringEndArithmetic.A_cube
#print axioms DeuringEndArithmetic.A_I
#print axioms DeuringEndArithmetic.A_J
#print axioms DeuringEndArithmetic.A_K
#print axioms DeuringEndArithmetic.C_comm_S
#print axioms DeuringEndArithmetic.W_comm_I
#print axioms DeuringEndArithmetic.W_comm_J
#print axioms DeuringEndArithmetic.W_comm_K
#print axioms DeuringEndArithmetic.W_cube
#print axioms DeuringEndArithmetic.eight_C_of_W
#print axioms DeuringEndArithmetic.two_C_eq_A_of_W
