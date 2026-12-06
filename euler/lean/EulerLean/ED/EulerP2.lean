import StageA4o

/-!
# EulerP2.lean : compatible quaternion splitting and reduction modulo p^2 (UNREVIEWED, cloud-compiled only)

Generalizes the existing `Section74b.red` / `red_mul` / `det_red` / `red_ker` / `psi_surj` arguments from `ZMod p`
to a commutative ring `K` with `2 * i2 = 1`, then instantiates `K = ZMod (p^2)`.  Reuses `Section74a.psi`,
`psi_mul`, `psi_det`, `QH`, `coord_int`, `exists_quat`, `half_case` unchanged.  Does not touch EDd7-EDd9.
No Fourier, Poisson, modular-form or geometric content.
-/

namespace EulerP2
open Section71d Section74b

theorem scale_eq' {K : Type*} [CommRing K] (c W i : K) (hi : 2 * i = 1) (h : 2 * c = W) :
    c * i = W * (i * i) := by
  linear_combination (-c * i) * hi + i ^ 2 * h

theorem int_case' (P : ℤ) (hP : IsCoprime P 2) (n a : ℤ) (ha : a = 2 * n) (hd : P ∣ a) :
    ∃ m : ℤ, n = P * m := by
  rw [ha] at hd
  obtain ⟨m, hm⟩ := hP.dvd_of_dvd_mul_left hd
  exact ⟨m, hm⟩

theorem half_case' (P : ℤ) (n a : ℤ) (ha : a = 2 * n + 1) (hd : P ∣ a) :
    ∃ m : ℤ, 2 * n + 1 = P * (2 * m + 1) := Section74b.half_case P n a ha hd

section general
variable {K : Type*} [CommRing K]

def czK (i2 : K) (q : ℚ) : K := ((⌊2 * q⌋ : ℤ) : K) * i2

theorem czK_eq (i2 : K) (q : ℚ) (z : ℤ) (h : 2 * q = (z : ℚ)) : czK i2 q = (z : K) * i2 := by
  unfold czK; rw [h, Int.floor_intCast]

def redK (i2 xs ys : K) (x : Quaternion ℚ) : Matrix (Fin 2) (Fin 2) K :=
  Section74a.psi xs ys (czK i2 x.re) (czK i2 x.imI) (czK i2 x.imJ) (czK i2 x.imK)

theorem redK_mul (i2 : K) (hi : 2 * i2 = 1) (xs ys : K) (hxy : xs ^ 2 + ys ^ 2 = -1)
    {x y : Quaternion ℚ} (hx : QH x) (hy : QH y) :
    redK i2 xs ys (x * y) = redK i2 xs ys x * redK i2 xs ys y := by
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3⟩ := coord_int hx
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3⟩ := coord_int hy
  obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3⟩ := coord_int (QH_mul hx hy)
  obtain ⟨m0, m1, m2, m3⟩ := Section73b.mul_comp x y
  have k0 : (2 : ℤ) * c0 = a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3 := by
    have : (2 : ℚ) * c0 = a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3 := by
      rw [← hc0, ← ha0, ← ha1, ← ha2, ← ha3, ← hb0, ← hb1, ← hb2, ← hb3, m0]; ring
    exact_mod_cast this
  have k1 : (2 : ℤ) * c1 = a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2 := by
    have : (2 : ℚ) * c1 = a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2 := by
      rw [← hc1, ← ha0, ← ha1, ← ha2, ← ha3, ← hb0, ← hb1, ← hb2, ← hb3, m1]; ring
    exact_mod_cast this
  have k2 : (2 : ℤ) * c2 = a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1 := by
    have : (2 : ℚ) * c2 = a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1 := by
      rw [← hc2, ← ha0, ← ha1, ← ha2, ← ha3, ← hb0, ← hb1, ← hb2, ← hb3, m2]; ring
    exact_mod_cast this
  have k3 : (2 : ℤ) * c3 = a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0 := by
    have : (2 : ℚ) * c3 = a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0 := by
      rw [← hc3, ← ha0, ← ha1, ← ha2, ← ha3, ← hb0, ← hb1, ← hb2, ← hb3, m3]; ring
    exact_mod_cast this
  have z0 : (2 : K) * (c0 : K) = a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3 := by
    have := congrArg (Int.cast : ℤ → K) k0
    push_cast at this
    exact this
  have z1 : (2 : K) * (c1 : K) = a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2 := by
    have := congrArg (Int.cast : ℤ → K) k1
    push_cast at this
    exact this
  have z2 : (2 : K) * (c2 : K) = a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1 := by
    have := congrArg (Int.cast : ℤ → K) k2
    push_cast at this
    exact this
  have z3 : (2 : K) * (c3 : K) = a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0 := by
    have := congrArg (Int.cast : ℤ → K) k3
    push_cast at this
    exact this
  have e0 : (c0 : K) * i2 =
      ((a0 : K) * i2) * ((b0 : K) * i2)
      - ((a1 : K) * i2) * ((b1 : K) * i2)
      - ((a2 : K) * i2) * ((b2 : K) * i2)
      - ((a3 : K) * i2) * ((b3 : K) * i2) := by
    rw [scale_eq' _ _ _ hi z0]; ring
  have e1 : (c1 : K) * i2 =
      ((a0 : K) * i2) * ((b1 : K) * i2)
      + ((a1 : K) * i2) * ((b0 : K) * i2)
      + ((a2 : K) * i2) * ((b3 : K) * i2)
      - ((a3 : K) * i2) * ((b2 : K) * i2) := by
    rw [scale_eq' _ _ _ hi z1]; ring
  have e2 : (c2 : K) * i2 =
      ((a0 : K) * i2) * ((b2 : K) * i2)
      - ((a1 : K) * i2) * ((b3 : K) * i2)
      + ((a2 : K) * i2) * ((b0 : K) * i2)
      + ((a3 : K) * i2) * ((b1 : K) * i2) := by
    rw [scale_eq' _ _ _ hi z2]; ring
  have e3 : (c3 : K) * i2 =
      ((a0 : K) * i2) * ((b3 : K) * i2)
      + ((a1 : K) * i2) * ((b2 : K) * i2)
      - ((a2 : K) * i2) * ((b1 : K) * i2)
      + ((a3 : K) * i2) * ((b0 : K) * i2) := by
    rw [scale_eq' _ _ _ hi z3]; ring
  unfold redK
  rw [czK_eq i2 _ c0 hc0, czK_eq i2 _ c1 hc1, czK_eq i2 _ c2 hc2, czK_eq i2 _ c3 hc3,
    czK_eq i2 _ a0 ha0, czK_eq i2 _ a1 ha1, czK_eq i2 _ a2 ha2, czK_eq i2 _ a3 ha3,
    czK_eq i2 _ b0 hb0, czK_eq i2 _ b1 hb1, czK_eq i2 _ b2 hb2, czK_eq i2 _ b3 hb3]
  rw [Section74a.psi_mul xs ys hxy, e0, e1, e2, e3]


theorem redK_det (i2 : K) (hi : 2 * i2 = 1) (xs ys : K) (hxy : xs ^ 2 + ys ^ 2 = -1)
    {x : Quaternion ℚ} (hx : QH x) (n : ℕ) (hn : Quaternion.normSq x = (n : ℚ)) :
    (redK i2 xs ys x).det = (n : K) := by
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3⟩ := coord_int hx
  have hs : (a0 : ℚ) ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 4 * n := by
    rw [← ha0, ← ha1, ← ha2, ← ha3, ← hn, Quaternion.normSq_def']
    ring
  have hs' : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 4 * (n : ℤ) := by exact_mod_cast hs
  have hz : (a0 : K) ^ 2 + (a1 : K) ^ 2 + (a2 : K) ^ 2 + (a3 : K) ^ 2
      = 4 * (n : K) := by
    have := congrArg (Int.cast : ℤ → K) hs'
    push_cast at this
    exact this
  unfold redK
  rw [czK_eq i2 _ a0 ha0, czK_eq i2 _ a1 ha1, czK_eq i2 _ a2 ha2,
    czK_eq i2 _ a3 ha3, Section74a.psi_det xs ys hxy]
  linear_combination (i2) ^ 2 * hz + ((n : K) * (2 * i2 + 1)) * hi


theorem psi_surj_ring {K : Type*} [CommRing K] (i2 : K) (hi : 2 * i2 = 1) (x y : K) (h : x ^ 2 + y ^ 2 = -1)
    (M : Matrix (Fin 2) (Fin 2) K) : ∃ a b c d : K, Section74a.psi x y a b c d = M := by
  refine ⟨(M 0 0 + M 1 1) * i2, (M 1 0 - M 0 1) * i2,
    -(x * ((M 0 0 - M 1 1) * i2) + y * ((M 0 1 + M 1 0) * i2)),
    -(x * ((M 0 1 + M 1 0) * i2) - y * ((M 0 0 - M 1 1) * i2)), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Section74a.psi]
    linear_combination (-i2 * (M 0 0 - M 1 1)) * h + M 0 0 * hi
  · simp [Section74a.psi]
    linear_combination (-i2 * (M 0 1 + M 1 0)) * h + M 0 1 * hi
  · simp [Section74a.psi]
    linear_combination (-i2 * (M 0 1 + M 1 0)) * h + M 1 0 * hi
  · simp [Section74a.psi]
    linear_combination (i2 * (M 0 0 - M 1 1)) * h + M 1 1 * hi


theorem psi_eq_zero_ring (i2 : K) (hi : 2 * i2 = 1) (x y : K) (hxy : x ^ 2 + y ^ 2 = -1)
    (a b c d : K) (h : Section74a.psi x y a b c d = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have e1 := congrFun (congrFun h 0) 0
  have e2 := congrFun (congrFun h 1) 1
  have e3 := congrFun (congrFun h 0) 1
  have e4 := congrFun (congrFun h 1) 0
  simp [Section74a.psi] at e1 e2 e3 e4
  have ha : a = 0 := by linear_combination i2 * (e1 + e2) + (-a) * hi
  have hb : b = 0 := by linear_combination i2 * (e4 - e3) + (-b) * hi
  have hu : c * x - d * y = 0 := by linear_combination i2 * (e1 - e2) + (-(c * x - d * y)) * hi
  have hv : c * y + d * x = 0 := by linear_combination i2 * (e3 + e4) + (-(c * y + d * x)) * hi
  have hc : c = 0 := by linear_combination (-x) * hu + (-y) * hv + c * hxy
  have hd : d = 0 := by linear_combination (-x) * hv + y * hu + d * hxy
  exact ⟨ha, hb, hc, hd⟩

theorem map_psi {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (x y a b c d : K) :
    (Section74a.psi x y a b c d).map f = Section74a.psi (f x) (f y) (f a) (f b) (f c) (f d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Section74a.psi]



theorem redK_ker_zmod (N : ℕ) [NeZero N] (i2 : ZMod N) (hi : 2 * i2 = 1) (hcop : IsCoprime (N : ℤ) 2)
    (xs ys : ZMod N) (hxy : xs ^ 2 + ys ^ 2 = -1)
    {x : Quaternion ℚ} (hx : QH x) (hz : redK i2 xs ys x = 0) :
    ∃ y : Quaternion ℚ, QH y ∧ x = (N : ℚ) • y := by
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3⟩ := coord_int hx
  have kill : ∀ a : ℤ, (a : ZMod N) * i2 = 0 → (N : ℤ) ∣ a := by
    intro a h
    have h0 : (a : ZMod N) = 0 := by
      calc (a : ZMod N) = (a : ZMod N) * (2 * i2) := by rw [hi, mul_one]
        _ = 2 * ((a : ZMod N) * i2) := by ring
        _ = 0 := by rw [h, mul_zero]
    exact (CharP.intCast_eq_zero_iff (ZMod N) N a).mp h0
  have hdiv : (N : ℤ) ∣ a0 ∧ (N : ℤ) ∣ a1 ∧ (N : ℤ) ∣ a2 ∧ (N : ℤ) ∣ a3 := by
    unfold redK at hz
    rw [czK_eq i2 _ a0 ha0, czK_eq i2 _ a1 ha1, czK_eq i2 _ a2 ha2, czK_eq i2 _ a3 ha3] at hz
    obtain ⟨z0, z1, z2, z3⟩ := psi_eq_zero_ring i2 hi xs ys hxy _ _ _ _ hz
    exact ⟨kill _ z0, kill _ z1, kill _ z2, kill _ z3⟩
  obtain ⟨d0, d1, d2, d3⟩ := hdiv
  unfold QH Section71c.H at hx
  rcases hx with ⟨n0, n1, n2, n3, h0, h1, h2', h3⟩ | ⟨n0, n1, n2, n3, h0, h1, h2', h3⟩
  · have g0 : a0 = 2 * n0 := by
      have : (a0 : ℚ) = 2 * n0 := by rw [← ha0, h0]
      exact_mod_cast this
    have g1 : a1 = 2 * n1 := by
      have : (a1 : ℚ) = 2 * n1 := by rw [← ha1, h1]
      exact_mod_cast this
    have g2 : a2 = 2 * n2 := by
      have : (a2 : ℚ) = 2 * n2 := by rw [← ha2, h2']
      exact_mod_cast this
    have g3 : a3 = 2 * n3 := by
      have : (a3 : ℚ) = 2 * n3 := by rw [← ha3, h3]
      exact_mod_cast this
    obtain ⟨m0, hm0⟩ := int_case' (N : ℤ) hcop n0 a0 g0 d0
    obtain ⟨m1, hm1⟩ := int_case' (N : ℤ) hcop n1 a1 g1 d1
    obtain ⟨m2, hm2⟩ := int_case' (N : ℤ) hcop n2 a2 g2 d2
    obtain ⟨m3, hm3⟩ := int_case' (N : ℤ) hcop n3 a3 g3 d3
    obtain ⟨y, y0, y1, y2, y3⟩ := exists_quat (m0 : ℚ) (m1 : ℚ) (m2 : ℚ) (m3 : ℚ)
    refine ⟨y, ?_, ?_⟩
    · unfold QH Section71c.H
      left
      exact ⟨m0, m1, m2, m3, y0, y1, y2, y3⟩
    · first
      | refine Quaternion.ext _ _ ?_ ?_ ?_ ?_
      | refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
      · simp [y0, h0, hm0]
      · simp [y1, h1, hm1]
      · simp [y2, h2', hm2]
      · simp [y3, h3, hm3]
  · have g0 : a0 = 2 * n0 + 1 := by
      have : (a0 : ℚ) = 2 * n0 + 1 := by rw [← ha0, h0]; ring
      exact_mod_cast this
    have g1 : a1 = 2 * n1 + 1 := by
      have : (a1 : ℚ) = 2 * n1 + 1 := by rw [← ha1, h1]; ring
      exact_mod_cast this
    have g2 : a2 = 2 * n2 + 1 := by
      have : (a2 : ℚ) = 2 * n2 + 1 := by rw [← ha2, h2']; ring
      exact_mod_cast this
    have g3 : a3 = 2 * n3 + 1 := by
      have : (a3 : ℚ) = 2 * n3 + 1 := by rw [← ha3, h3]; ring
      exact_mod_cast this
    obtain ⟨m0, hm0⟩ := half_case' (N : ℤ) n0 a0 g0 d0
    obtain ⟨m1, hm1⟩ := half_case' (N : ℤ) n1 a1 g1 d1
    obtain ⟨m2, hm2⟩ := half_case' (N : ℤ) n2 a2 g2 d2
    obtain ⟨m3, hm3⟩ := half_case' (N : ℤ) n3 a3 g3 d3
    have q0 : (2 * (n0 : ℚ) + 1) = (N : ℚ) * (2 * m0 + 1) := by exact_mod_cast hm0
    have q1 : (2 * (n1 : ℚ) + 1) = (N : ℚ) * (2 * m1 + 1) := by exact_mod_cast hm1
    have q2 : (2 * (n2 : ℚ) + 1) = (N : ℚ) * (2 * m2 + 1) := by exact_mod_cast hm2
    have q3 : (2 * (n3 : ℚ) + 1) = (N : ℚ) * (2 * m3 + 1) := by exact_mod_cast hm3
    obtain ⟨y, y0, y1, y2, y3⟩ := exists_quat ((m0 : ℚ) + 1 / 2) ((m1 : ℚ) + 1 / 2)
      ((m2 : ℚ) + 1 / 2) ((m3 : ℚ) + 1 / 2)
    refine ⟨y, ?_, ?_⟩
    · unfold QH Section71c.H
      right
      exact ⟨m0, m1, m2, m3, y0, y1, y2, y3⟩
    · first
      | refine Quaternion.ext _ _ ?_ ?_ ?_ ?_
      | refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
      · simp [y0, h0]; linear_combination (1 / 2 : ℚ) * q0
      · simp [y1, h1]; linear_combination (1 / 2 : ℚ) * q1
      · simp [y2, h2']; linear_combination (1 / 2 : ℚ) * q2
      · simp [y3, h3]; linear_combination (1 / 2 : ℚ) * q3

theorem redK_surj_zmod (N : ℕ) [NeZero N] (i2 : ZMod N) (hi : 2 * i2 = 1)
    (xs ys : ZMod N) (hxy : xs ^ 2 + ys ^ 2 = -1) (M : Matrix (Fin 2) (Fin 2) (ZMod N)) :
    ∃ x : Quaternion ℚ, QH x ∧ redK i2 xs ys x = M := by
  obtain ⟨a, b, c, d, habcd⟩ := psi_surj_ring i2 hi xs ys hxy M
  obtain ⟨n0, hn0⟩ := ZMod.intCast_surjective a
  obtain ⟨n1, hn1⟩ := ZMod.intCast_surjective b
  obtain ⟨n2, hn2⟩ := ZMod.intCast_surjective c
  obtain ⟨n3, hn3⟩ := ZMod.intCast_surjective d
  obtain ⟨x, x0, x1, x2, x3⟩ := exists_quat (n0 : ℚ) (n1 : ℚ) (n2 : ℚ) (n3 : ℚ)
  have cz_int : ∀ n : ℤ, czK i2 (n : ℚ) = (n : ZMod N) := by
    intro n
    rw [czK_eq i2 (n : ℚ) (2 * n) (by push_cast; ring)]
    push_cast
    linear_combination (n : ZMod N) * hi
  refine ⟨x, ?_, ?_⟩
  · unfold QH Section71c.H
    left
    exact ⟨n0, n1, n2, n3, x0, x1, x2, x3⟩
  · unfold redK
    rw [x0, x1, x2, x3, cz_int, cz_int, cz_int, cz_int, hn0, hn1, hn2, hn3]
    exact habcd

end general

section p2
variable (p : ℕ) [Fact p.Prime]

theorem coprime_two_p_sq (hp2 : p ≠ 2) : Nat.Coprime 2 (p ^ 2) :=
  Nat.Coprime.pow_right 2 ((Nat.coprime_primes Nat.prime_two Fact.out).mpr (Ne.symm hp2))

theorem inv2_spec (hp2 : p ≠ 2) : 2 * (2 : ZMod (p ^ 2))⁻¹ = 1 := by
  have hu : IsUnit (2 : ZMod (p ^ 2)) := by
    have := (ZMod.isUnit_iff_coprime 2 (p ^ 2)).mpr (coprime_two_p_sq p hp2)
    simpa using this
  exact ZMod.mul_inv_of_unit _ hu

theorem isCoprime_p_sq (hp2 : p ≠ 2) : IsCoprime (((p ^ 2 : ℕ)) : ℤ) 2 := by
  have := Nat.isCoprime_iff_coprime.mpr (coprime_two_p_sq p hp2).symm
  simpa using this

theorem two_ne_zero_of_ne (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hd)

/-- the compatible splitting lift modulo p^2 -/
theorem splitting_lift_p_sq (hp2 : p ≠ 2) (xs ys : ZMod p) (hxy : xs ^ 2 + ys ^ 2 = -1) :
    ∃ x' y' : ZMod (p ^ 2), x' ^ 2 + y' ^ 2 = -1 ∧
      ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) x' = xs ∧
      ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) y' = ys := by
  have h2 := two_ne_zero_of_ne p hp2
  obtain ⟨X, hX⟩ := ZMod.intCast_surjective xs
  obtain ⟨Y, hY⟩ := ZMod.intCast_surjective ys
  have hn : (p : ℤ) ∣ X ^ 2 + Y ^ 2 + 1 := by
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    push_cast
    rw [hX, hY]
    linear_combination hxy
  obtain ⟨t, ht⟩ := hn
  have hsol : ∃ u0 v0 : ZMod p, 2 * xs * u0 + 2 * ys * v0 = -(t : ZMod p) := by
    by_cases hx0 : xs = 0
    · have hy0 : ys ≠ 0 := by
        intro hy
        rw [hx0, hy] at hxy
        norm_num at hxy
      refine ⟨0, -(t : ZMod p) / (2 * ys), ?_⟩
      have : (2 * ys) ≠ 0 := mul_ne_zero h2 hy0
      field_simp
      ring
    · refine ⟨-(t : ZMod p) / (2 * xs), 0, ?_⟩
      have : (2 * xs) ≠ 0 := mul_ne_zero h2 hx0
      field_simp
      ring
  obtain ⟨u0, v0, huv⟩ := hsol
  obtain ⟨u, hu⟩ := ZMod.intCast_surjective u0
  obtain ⟨v, hv⟩ := ZMod.intCast_surjective v0
  have hK : (p : ℤ) ∣ t + 2 * X * u + 2 * Y * v := by
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    push_cast
    rw [hX, hY, hu, hv]
    linear_combination huv
  obtain ⟨k, hk⟩ := hK
  refine ⟨((X + p * u : ℤ) : ZMod (p ^ 2)), ((Y + p * v : ℤ) : ZMod (p ^ 2)), ?_, ?_, ?_⟩
  · have hE : (((p ^ 2 : ℕ) : ℤ)) ∣ (X + p * u) ^ 2 + (Y + p * v) ^ 2 + 1 := by
      refine ⟨k + u ^ 2 + v ^ 2, ?_⟩
      push_cast
      have h1 : (t : ℤ) = k * p - 2 * X * u - 2 * Y * v := by linarith [hk]
      have h2' : (X : ℤ) ^ 2 + Y ^ 2 + 1 = p * t := ht
      nlinarith [h1, h2']
    have := (CharP.intCast_eq_zero_iff (ZMod (p ^ 2)) (p ^ 2) _).mpr hE
    push_cast at this
    push_cast
    linear_combination this
  · simp [map_intCast, ← hX, ZMod.natCast_self]
  · simp [map_intCast, ← hY, ZMod.natCast_self]

/-- quaternion reduction modulo p^2 for splitting parameters (x', y') -/
noncomputable def red_p_sq (x' y' : ZMod (p ^ 2)) (x : Quaternion ℚ) :
    Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) :=
  redK ((2 : ZMod (p ^ 2))⁻¹) x' y' x

theorem red_p_sq_mul (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2)) (hxy : x' ^ 2 + y' ^ 2 = -1)
    {x y : Quaternion ℚ} (hx : QH x) (hy : QH y) :
    red_p_sq p x' y' (x * y) = red_p_sq p x' y' x * red_p_sq p x' y' y :=
  redK_mul _ (inv2_spec p hp2) x' y' hxy hx hy

theorem red_p_sq_det (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2)) (hxy : x' ^ 2 + y' ^ 2 = -1)
    {x : Quaternion ℚ} (hx : QH x) (n : ℕ) (hn : Quaternion.normSq x = (n : ℚ)) :
    (red_p_sq p x' y' x).det = (n : ZMod (p ^ 2)) :=
  redK_det _ (inv2_spec p hp2) x' y' hxy hx n hn

theorem red_p_sq_surj (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2)) (hxy : x' ^ 2 + y' ^ 2 = -1)
    (M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) :
    ∃ x : Quaternion ℚ, QH x ∧ red_p_sq p x' y' x = M :=
  redK_surj_zmod (p ^ 2) _ (inv2_spec p hp2) x' y' hxy M

theorem red_p_sq_ker (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2)) (hxy : x' ^ 2 + y' ^ 2 = -1)
    {x : Quaternion ℚ} (hx : QH x) (hz : red_p_sq p x' y' x = 0) :
    ∃ y : Quaternion ℚ, QH y ∧ x = ((p ^ 2 : ℕ) : ℚ) • y :=
  redK_ker_zmod (p ^ 2) _ (inv2_spec p hp2) (isCoprime_p_sq p hp2) x' y' hxy hx hz

/-- compatibility with the existing reduction modulo p -/
theorem red_p_sq_compat (hp2 : p ≠ 2) (x' y' : ZMod (p ^ 2))
    (xs0 ys0 : ZMod p)
    (hx : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) x' = xs0)
    (hy : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) y' = ys0)
    (x : Quaternion ℚ) :
    (red_p_sq p x' y' x).map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) =
      Section74b.red p xs0 ys0 x := by
  set f := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) with hf
  have hi2 : f ((2 : ZMod (p ^ 2))⁻¹) = (2 : ZMod p)⁻¹ := by
    have h1 : (2 : ZMod p) * f ((2 : ZMod (p ^ 2))⁻¹) = 1 := by
      have := congrArg f (inv2_spec p hp2)
      rw [map_mul, map_one, map_ofNat] at this
      exact this
    exact eq_inv_of_mul_eq_one_right h1
  have hcz : ∀ q : ℚ, f (czK ((2 : ZMod (p ^ 2))⁻¹) q) = Section74b.cz p q := by
    intro q
    unfold czK Section74b.cz
    rw [map_mul, map_intCast, hi2]
  unfold red_p_sq redK Section74b.red
  rw [map_psi, hx, hy, hcz, hcz, hcz, hcz]

end p2


section lift


/-! Part 1: norm-one lift  SL₂(ℤ/p²) → SL₂(𝔽_p) is surjective (direct proof). -/

theorem sl2_lift_general {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (π : R) (hπ : π * π = 0) (hfπ : f π = 0)
    (hker : ∀ z, f z = 0 → ∃ t, z = π * t)
    (hsurj : Function.Surjective f)
    (A₀ : Matrix (Fin 2) (Fin 2) S) (hA₀ : A₀.det = 1) :
    ∃ A : Matrix (Fin 2) (Fin 2) R, A.det = 1 ∧ A.map f = A₀ := by
  choose g hg using hsurj
  set Ah : Matrix (Fin 2) (Fin 2) R := A₀.map g with hAhdef
  have hAh : Ah.map f = A₀ := by ext i j; simp [Ah, hg]
  have hdet : f Ah.det = 1 := by
    have h1 : f Ah.det = (Ah.map f).det := by
      have := RingHom.map_det f Ah
      simpa [RingHom.mapMatrix_apply] using this
    rw [h1, hAh, hA₀]
  obtain ⟨t, ht⟩ := hker (Ah.det - 1) (by rw [map_sub, hdet, map_one, sub_self])
  have hd : Ah.det = 1 + π * t := by rw [← ht]; ring
  let D : Matrix (Fin 2) (Fin 2) R := !![1 - π * t, 0; 0, 1]
  refine ⟨D * Ah, ?_, ?_⟩
  · rw [Matrix.det_mul, hd]
    have : D.det = 1 - π * t := by simp [D, Matrix.det_fin_two]
    rw [this]
    calc (1 - π * t) * (1 + π * t) = 1 - (π * π) * (t * t) := by ring
      _ = 1 := by rw [hπ]; ring
  · rw [Matrix.map_mul, hAh]
    have : D.map f = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [D, hfπ]
    rw [this, one_mul]

theorem sl2_lift_p_sq (p : ℕ) [Fact p.Prime]
    (A₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hA₀ : A₀.det = 1) :
    ∃ A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)), A.det = 1 ∧
      A.map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) = A₀ := by
  refine sl2_lift_general (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))
    (p : ZMod (p ^ 2)) ?_ ?_ ?_ (ZMod.ringHom_surjective _) A₀ hA₀
  · rw [← Nat.cast_mul, ← pow_two]; exact ZMod.natCast_self _
  · simp
  · intro z hz
    have hz' : (z.val : ZMod p) = 0 := by
      have := congrArg (fun w => w) hz
      rw [← ZMod.natCast_zmod_val z] at hz
      simpa using hz
    rw [ZMod.natCast_eq_zero_iff] at hz'
    obtain ⟨k, hk⟩ := hz'
    refine ⟨(k : ZMod (p ^ 2)), ?_⟩
    rw [← ZMod.natCast_zmod_val z, hk]; push_cast; rfl


end lift

end EulerP2

#print axioms EulerP2.splitting_lift_p_sq
#print axioms EulerP2.red_p_sq_mul
#print axioms EulerP2.red_p_sq_det
#print axioms EulerP2.red_p_sq_surj
#print axioms EulerP2.red_p_sq_ker
#print axioms EulerP2.red_p_sq_compat
#print axioms EulerP2.sl2_lift_general
#print axioms EulerP2.sl2_lift_p_sq
