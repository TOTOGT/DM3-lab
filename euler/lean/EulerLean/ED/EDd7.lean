import StageA4o
import EDd1

/-!
# EDd7.lean : Theorem Q (Hurwitz–Brandt orbit dictionary)

STATUS: compiled in the cloud with Lean v4.32.0 against the StageA4o / EDd1 oleans (NOT CI, no `sorry`);
`#print axioms` below reports only propext, Classical.choice, Quot.sound.
Algebraic statement only.  It does NOT prove or address the Ramanujan bound, RPEigenAt or RPEigenAll.

Contents: left-ideal principal-generator port (avoids Stage73d clash); Q3 explicit kernel generator of a
nonzero singular 2x2 matrix; Q5 J_v left ideal; Q2 norm-l elements reduce to nonzero singular matrices;
Q4 unit invariance of kernels; Q6 same kernel => differ by a left Hurwitz unit; `vec`/`Fib`: the normalized
parametrization of P^1(F_l) by `Option (ZMod l)`; Q7 each fibre has exactly 24 elements (= one unit orbit),
so every point is hit; Q8 shell sum = 24 * sum over P^1 of representatives, for unit-invariant F.
Q9 `Tl_eq_projective_sum`: for arbitrary f in EY and every vertex g, the actual `Tl p .. l` (Adm p l) equals
the sum over P^1(F_l) of f([rhoT(rep P) * g]), for ANY representatives rep P in the fibres.  The l-reduction
(xsl,ysl; kernel indexing) is kept distinct from the p-reduction (xsp,ysp; action on Y_p).
Q1 (O/lO = M_2(F_l)) is not restated: it is `DeuringHurwitzRho.redHom_surj / redHom_ker`.
-/

namespace EDd7
open Section71d

structure LIdeal (I : Set (Quaternion ℚ)) : Prop where
  all_H : ∀ x ∈ I, QH x
  sub_mem : ∀ x ∈ I, ∀ y ∈ I, x - y ∈ I
  mul_mem : ∀ x ∈ I, ∀ y, QH y → y * x ∈ I

theorem left_min_gen (I : Set (Quaternion ℚ)) (hI : LIdeal I) (hne : ∃ x ∈ I, x ≠ 0) :
    ∃ g ∈ I, g ≠ 0 ∧ ∀ x ∈ I, ∃ y, QH y ∧ x = y * g := by
  have hJ : Section73d.RIdeal {z : Quaternion ℚ | star z ∈ I} :=
    { all_H := fun z hz => by
        have h := Section73a.QH_star (hI.all_H _ hz); rwa [star_star] at h
      sub_mem := fun z hz w hw => by
        show star (z - w) ∈ I; rw [star_sub]; exact hI.sub_mem _ hz _ hw
      mul_mem := fun z hz y hy => by
        show star (z * y) ∈ I; rw [star_mul]
        exact hI.mul_mem _ hz _ (Section73a.QH_star hy) }
  have hneJ : ∃ z ∈ {z : Quaternion ℚ | star z ∈ I}, z ≠ 0 := by
    obtain ⟨x, hx, hx0⟩ := hne
    refine ⟨star x, by show star (star x) ∈ I; rwa [star_star], fun h => hx0 ?_⟩
    simpa using congrArg star h
  obtain ⟨g', hg', hg'0, hgen⟩ := Section73d.min_gen _ hJ hneJ
  refine ⟨star g', hg', fun h => hg'0 (by simpa using congrArg star h), fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hgen (star x) (by show star (star x) ∈ I; rwa [star_star])
  exact ⟨star y, Section73a.QH_star hy, by simpa [star_mul] using congrArg star hxy⟩



theorem line_core {K : Type*} [Field K] (p q : K) (h : p ≠ 0 ∨ q ≠ 0) (w : Fin 2 → K) :
    p * w 0 + q * w 1 = 0 ↔ ∃ t : K, w = t • ![-q, p] := by
  constructor
  · intro hw
    by_cases hp : p = 0
    · have hq : q ≠ 0 := h.resolve_left (not_not.2 hp)
      subst hp
      have h1 : w 1 = 0 := by
        have : q * w 1 = 0 := by simpa using hw
        exact (mul_eq_zero.1 this).resolve_left hq
      refine ⟨-w 0 / q, ?_⟩
      funext i; fin_cases i
      · simp; field_simp
      · simp [h1]
    · refine ⟨w 1 / p, ?_⟩
      funext i; fin_cases i
      · simp; field_simp; linear_combination hw
      · simp; field_simp
  · rintro ⟨t, rfl⟩
    simp; ring

theorem Q3_ker_line {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (h0 : M ≠ 0)
    (hd : M.det = 0) :
    ∃ v : Fin 2 → K, v ≠ 0 ∧ ∀ w, M.mulVec w = 0 ↔ ∃ t : K, w = t • v := by
  rw [Matrix.det_fin_two] at hd
  have hmv : ∀ w : Fin 2 → K, M.mulVec w = ![M 0 0 * w 0 + M 0 1 * w 1, M 1 0 * w 0 + M 1 1 * w 1] := by
    intro w; funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  by_cases hr : M 0 0 ≠ 0 ∨ M 0 1 ≠ 0
  · refine ⟨![-M 0 1, M 0 0], ?_, fun w => ?_⟩
    · intro h
      rcases hr with hr | hr
      · exact hr (by simpa using congrFun h 1)
      · exact hr (by simpa using congrFun h 0)
    · rw [hmv]
      constructor
      · intro hw
        have h1 : M 0 0 * w 0 + M 0 1 * w 1 = 0 := by simpa using congrFun hw 0
        exact (line_core _ _ hr w).1 h1
      · rintro ⟨t, rfl⟩
        funext i; fin_cases i
        · simp; ring
        · simp; linear_combination t * hd
  · push Not at hr
    obtain ⟨ha, hb⟩ := hr
    have hr2 : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply h0
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hcon.1, hcon.2]
    refine ⟨![-M 1 1, M 1 0], ?_, fun w => ?_⟩
    · intro h
      rcases hr2 with hr | hr
      · exact hr (by simpa using congrFun h 1)
      · exact hr (by simpa using congrFun h 0)
    · rw [hmv, ha, hb]
      constructor
      · intro hw
        have h1 : M 1 0 * w 0 + M 1 1 * w 1 = 0 := by simpa using congrFun hw 1
        exact (line_core _ _ hr2 w).1 h1
      · rintro ⟨t, rfl⟩
        funext i; fin_cases i
        · simp
        · simp; ring

section
variable (l : ℕ) [Fact l.Prime] (h2 : (2 : ZMod l) ≠ 0) (xs ys : ZMod l)
  (hxy : xs ^ 2 + ys ^ 2 = -1)

noncomputable abbrev ρ (x : Quaternion ℚ) := Section74b.red l xs ys x

include h2 hxy in
theorem Q5_ideal (v : Fin 2 → ZMod l) :
    LIdeal {x | QH x ∧ (ρ l xs ys x).mulVec v = 0} where
  all_H := fun x hx => hx.1
  sub_mem := fun x hx y hy => ⟨QH_sub hx.1 hy.1, by
    rw [ρ, Section75b.red_sub l xs ys hx.1 hy.1, Matrix.sub_mulVec]
    have h1 := hx.2; have h2' := hy.2; simp only [ρ] at h1 h2'
    rw [h1, h2', sub_zero]⟩
  mul_mem := fun x hx y hy => ⟨QH_mul hy hx.1, by
    rw [ρ, Section74b.red_mul l h2 xs ys hxy hy hx.1, ← Matrix.mulVec_mulVec]
    have h1 := hx.2; simp only [ρ] at h1
    rw [h1, Matrix.mulVec_zero]⟩

include h2 hxy in
theorem Q2_rank_one {x : Quaternion ℚ} (hx : x ∈ Section75a.Hn l) :
    ρ l xs ys x ≠ 0 ∧ (ρ l xs ys x).det = 0 := by
  obtain ⟨hQ, hn⟩ := hx
  refine ⟨fun h0 => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Section74b.red_ker l h2 xs ys hxy hQ h0
    obtain ⟨m, hm⟩ := Section73c.normSq_nat hy
    have e : Quaternion.normSq ((l : ℚ) • y) = (l : ℚ) ^ 2 * Quaternion.normSq y := by
      simp [Quaternion.normSq_def']; ring
    rw [e, hm] at hn
    have hl0 : (l : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
    have h3 : (l : ℚ) * m = 1 := by
      apply mul_left_cancel₀ hl0; linear_combination hn
    have h4 : l * m = 1 := by exact_mod_cast h3
    exact (Fact.out : l.Prime).one_lt.ne' (Nat.eq_one_of_mul_eq_one_right h4)
  · have := Section74c.det_red l h2 xs ys hxy hQ l hn
    simpa using this

include h2 hxy in
theorem Q4_ker_unit {u a : Quaternion ℚ} (hu : QH u) (hun : Quaternion.normSq u = 1)
    (ha : QH a) (w : Fin 2 → ZMod l) :
    (ρ l xs ys (u * a)).mulVec w = 0 ↔ (ρ l xs ys a).mulVec w = 0 := by
  have hd : (ρ l xs ys u).det ≠ 0 := by
    have := Section74c.det_red l h2 xs ys hxy hu 1 (by simpa using hun)
    simp only [ρ]; rw [this]; simp
  rw [ρ, Section74b.red_mul l h2 xs ys hxy hu ha, ← Matrix.mulVec_mulVec]
  constructor
  · intro h; exact Matrix.eq_zero_of_mulVec_eq_zero hd h
  · intro h; simp only [ρ] at h; rw [h, Matrix.mulVec_zero]

include h2 hxy in
theorem Q6_same_kernel {a a' : Quaternion ℚ} (ha : a ∈ Section75a.Hn l)
    (ha' : a' ∈ Section75a.Hn l) {v : Fin 2 → ZMod l} (hv : v ≠ 0)
    (h1 : (ρ l xs ys a).mulVec v = 0) (h1' : (ρ l xs ys a').mulVec v = 0) :
    ∃ u, QH u ∧ Quaternion.normSq u = 1 ∧ a' = u * a := by
  have hlp : l.Prime := Fact.out
  have hl0 : (l : ℚ) ≠ 0 := by exact_mod_cast hlp.ne_zero
  have hJ := Q5_ideal l h2 xs ys hxy v
  have ha0 : a ≠ 0 := by
    intro h; have := ha.2; rw [h] at this; simp at this; exact hl0 this.symm
  obtain ⟨c, hcJ, hc0, hgen⟩ := left_min_gen _ hJ ⟨a, ⟨ha.1, h1⟩, ha0⟩
  obtain ⟨y, hy, hay⟩ := hgen a ⟨ha.1, h1⟩
  obtain ⟨y', hy', hay'⟩ := hgen a' ⟨ha'.1, h1'⟩
  obtain ⟨n, hn⟩ := Section73c.normSq_nat hcJ.1
  obtain ⟨m, hm⟩ := Section73c.normSq_nat hy
  obtain ⟨m', hm'⟩ := Section73c.normSq_nat hy'
  have e1 : (l : ℚ) = m * n := by
    have := ha.2; rw [hay, map_mul, hm, hn] at this; exact this.symm
  have e2 : (l : ℚ) = m' * n := by
    have := ha'.2; rw [hay', map_mul, hm', hn] at this; exact this.symm
  have e1' : l = m * n := by exact_mod_cast e1
  have e2' : l = m' * n := by exact_mod_cast e2
  have hndvd : n ∣ l := ⟨m, by rw [e1']; ring⟩
  rcases hlp.eq_one_or_self_of_dvd n hndvd with h | h
  · exfalso
    subst h
    have hc1 : Quaternion.normSq c = 1 := by rw [hn]; simp
    have hsc : star c * c = 1 := by
      rw [Quaternion.star_mul_self, hc1]; simp
    have hmem := hJ.mul_mem c hcJ (star c) (Section73a.QH_star hcJ.1)
    rw [hsc] at hmem
    have := hmem.2
    simp only [ρ] at this
    rw [Section74b.red_one l h2 xs ys, Matrix.one_mulVec] at this
    exact hv this
  · subst h
    have hlpos : 0 < n := hlp.pos
    have hm1 : m = 1 := by
      have : m * n = 1 * n := by rw [← e1']; ring
      exact Nat.eq_of_mul_eq_mul_right hlpos this
    have hm1' : m' = 1 := by
      have : m' * n = 1 * n := by rw [← e2']; ring
      exact Nat.eq_of_mul_eq_mul_right hlpos this
    have hny : Quaternion.normSq y = 1 := by rw [hm, hm1]; simp
    have hny' : Quaternion.normSq y' = 1 := by rw [hm', hm1']; simp
    have hsy : star y * y = 1 := by
      rw [Quaternion.star_mul_self, hny]; simp
    refine ⟨y' * star y, QH_mul hy' (Section73a.QH_star hy), ?_, ?_⟩
    · rw [map_mul, hny']; simp [hny]
    · rw [hay', hay, mul_assoc, ← mul_assoc (star y), hsy, one_mul]

def vec : Option (ZMod l) → (Fin 2 → ZMod l)
  | none => ![0, 1]
  | some t => ![1, t]

theorem vec_ne_zero (P : Option (ZMod l)) : vec l P ≠ 0 := by
  intro h
  cases P with
  | none => simpa [vec] using congrFun h 1
  | some t => simpa [vec] using congrFun h 0

theorem vec_prop {P P' : Option (ZMod l)} {c : ZMod l} (h : vec l P = c • vec l P') : P = P' := by
  cases P with
  | none =>
    cases P' with
    | none => rfl
    | some t' =>
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [vec] at h0 h1
      subst h0; simp at h1
  | some t =>
    cases P' with
    | none =>
      have h0 := congrFun h 0
      simp [vec] at h0
    | some t' =>
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [vec] at h0 h1
      subst h0; simp at h1; rw [h1]

def Fib (P : Option (ZMod l)) : Set (Quaternion ℚ) :=
  {a | a ∈ Section75a.Hn l ∧ (ρ l xs ys a).mulVec (vec l P) = 0}

include h2 hxy in
theorem cover {a : Quaternion ℚ} (ha : a ∈ Section75a.Hn l) : ∃ P, a ∈ Fib l xs ys P := by
  obtain ⟨hne, hdet⟩ := Q2_rank_one l h2 xs ys hxy ha
  obtain ⟨v, hv, hker⟩ := Q3_ker_line (ρ l xs ys a) hne hdet
  have hMv : (ρ l xs ys a).mulVec v = 0 := (hker v).2 ⟨1, by simp⟩
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1; apply hv; funext i; fin_cases i <;> simp [h0, h1]
    refine ⟨none, ha, ?_⟩
    have : vec l none = (v 1)⁻¹ • v := by
      funext i; fin_cases i
      · simp [vec, h0]
      · simp [vec, h1]
    rw [this, Matrix.mulVec_smul, hMv, smul_zero]
  · refine ⟨some (v 1 / v 0), ha, ?_⟩
    have : vec l (some (v 1 / v 0)) = (v 0)⁻¹ • v := by
      funext i; fin_cases i
      · simp [vec, h0]
      · simp [vec]; field_simp
    rw [this, Matrix.mulVec_smul, hMv, smul_zero]

include h2 hxy in
theorem disjoint {a : Quaternion ℚ} {P P' : Option (ZMod l)} (h : a ∈ Fib l xs ys P)
    (h' : a ∈ Fib l xs ys P') : P = P' := by
  obtain ⟨hne, hdet⟩ := Q2_rank_one l h2 xs ys hxy h.1
  obtain ⟨v, hv, hker⟩ := Q3_ker_line (ρ l xs ys a) hne hdet
  obtain ⟨s, hs⟩ := (hker _).1 h.2
  obtain ⟨t, ht⟩ := (hker _).1 h'.2
  have ht0 : t ≠ 0 := by
    rintro rfl; apply vec_ne_zero l P'; rw [ht]; simp
  have hv' : v = t⁻¹ • vec l P' := by rw [ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  exact vec_prop l (c := s * t⁻¹) (by rw [hs, hv', smul_smul])

include h2 hxy in
theorem Fib_orbit {P : Option (ZMod l)} {a0 : Quaternion ℚ} (h0 : a0 ∈ Fib l xs ys P) :
    Fib l xs ys P = (fun u => u * a0) '' (Section75a.Hn 1) := by
  ext a
  constructor
  · intro ha
    obtain ⟨u, hu, hun, rfl⟩ := Q6_same_kernel l h2 xs ys hxy h0.1 ha.1 (vec_ne_zero l P) h0.2 ha.2
    exact ⟨u, ⟨hu, by simpa using hun⟩, rfl⟩
  · rintro ⟨u, ⟨hu, hun⟩, rfl⟩
    have hun' : Quaternion.normSq u = 1 := by simpa using hun
    refine ⟨⟨QH_mul hu h0.1.1, ?_⟩, ?_⟩
    · rw [map_mul, hun', h0.1.2, one_mul]
    · exact (Q4_ker_unit l h2 xs ys hxy hu hun' h0.1.1 _).2 h0.2

theorem Hn_finite (hodd : l % 2 = 1) : (Section75a.Hn l).Finite :=
  Set.finite_of_ncard_pos (by rw [EDd1.hn_prime_card l Fact.out hodd]; omega)

theorem Hn1_finite : (Section75a.Hn 1).Finite :=
  Set.finite_of_ncard_pos (by rw [Section79b.h_one]; omega)

open Classical in
include h2 hxy in
/-- Q7: every fibre of the kernel-line map has exactly 24 elements (one full unit orbit),
hence every point of P^1(F_l) = Option (ZMod l) is hit. -/
theorem Q7_fibre_card (hodd : l % 2 = 1) (P : Option (ZMod l)) :
    ((Hn_finite l hodd).toFinset.filter (fun a => a ∈ Fib l xs ys P)).card = 24 := by
  set Sf := (Hn_finite l hodd).toFinset with hSf
  have hcard : Sf.card = 24 * (l + 1) := by
    rw [hSf, ← Set.ncard_eq_toFinset_card _ (Hn_finite l hodd), EDd1.hn_prime_card l Fact.out hodd]
  -- κ : choice of the line of a
  let κ : Quaternion ℚ → Option (ZMod l) := fun a =>
    if h : a ∈ Section75a.Hn l then Classical.choose (cover l h2 xs ys hxy h) else none
  have hκ : ∀ a ∈ Sf, ∀ Q, κ a = Q ↔ a ∈ Fib l xs ys Q := by
    intro a ha Q
    have haH : a ∈ Section75a.Hn l := (Hn_finite l hodd).mem_toFinset.1 ha
    have hk : κ a = Classical.choose (cover l h2 xs ys hxy haH) := by simp [κ, haH]
    have hspec := Classical.choose_spec (cover l h2 xs ys hxy haH)
    rw [hk]
    constructor
    · rintro rfl; exact hspec
    · intro hQ; exact disjoint l h2 xs ys hxy hspec hQ
  have hfib : ∀ Q, Sf.filter (fun a => a ∈ Fib l xs ys Q) = Sf.filter (fun a => κ a = Q) := by
    intro Q; apply Finset.filter_congr; intro a ha; exact (hκ a ha Q).symm
  have hsum : Sf.card = ∑ Q : Option (ZMod l), (Sf.filter (fun a => a ∈ Fib l xs ys Q)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := κ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl (fun Q _ => by rw [hfib])
  have hle : ∀ Q, (Sf.filter (fun a => a ∈ Fib l xs ys Q)).card ≤ 24 := by
    intro Q
    by_cases hne : (Sf.filter (fun a => a ∈ Fib l xs ys Q)).Nonempty
    · obtain ⟨a0, ha0⟩ := hne
      have ha0F : a0 ∈ Fib l xs ys Q := (Finset.mem_filter.1 ha0).2
      have hsub : Sf.filter (fun a => a ∈ Fib l xs ys Q) ⊆
          (Hn1_finite.toFinset).image (fun u => u * a0) := by
        intro a ha
        have haF : a ∈ Fib l xs ys Q := (Finset.mem_filter.1 ha).2
        rw [Fib_orbit l h2 xs ys hxy ha0F] at haF
        obtain ⟨u, hu, rfl⟩ := haF
        exact Finset.mem_image.2 ⟨u, Hn1_finite.mem_toFinset.2 hu, rfl⟩
      calc _ ≤ ((Hn1_finite.toFinset).image (fun u => u * a0)).card := Finset.card_le_card hsub
        _ ≤ Hn1_finite.toFinset.card := Finset.card_image_le
        _ = 24 := by rw [← Set.ncard_eq_toFinset_card _ Hn1_finite, Section79b.h_one]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne]; simp
  by_contra hne24
  have hlt : ∑ Q : Option (ZMod l), (Sf.filter (fun a => a ∈ Fib l xs ys Q)).card
      < ∑ Q : Option (ZMod l), 24 :=
    Finset.sum_lt_sum (fun Q _ => hle Q) ⟨P, Finset.mem_univ _, lt_of_le_of_ne (hle P) hne24⟩
  rw [← hsum, hcard, Finset.sum_const, Finset.card_univ, Fintype.card_option, ZMod.card,
    smul_eq_mul] at hlt
  omega

include h2 hxy in
theorem Q7_exists (hodd : l % 2 = 1) (P : Option (ZMod l)) : ∃ a, a ∈ Fib l xs ys P := by
  classical
  have := Q7_fibre_card l h2 xs ys hxy hodd P
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by rw [this]; norm_num)
  exact ⟨a, (Finset.mem_filter.1 ha).2⟩

include h2 hxy in
/-- Q8: for F invariant under left multiplication by Hurwitz units,
sum over the norm-l shell = 24 * sum over P^1(F_l) of F(representative); independent of reps. -/
theorem Q8_sum {M : Type*} [AddCommMonoid M] (hodd : l % 2 = 1) (F : Quaternion ℚ → M)
    (hinv : ∀ u ∈ Section75a.Hn 1, ∀ a ∈ Section75a.Hn l, F (u * a) = F a)
    (rep : Option (ZMod l) → Quaternion ℚ) (hrep : ∀ P, rep P ∈ Fib l xs ys P) :
    ∑ a ∈ (Hn_finite l hodd).toFinset, F a = 24 • ∑ P, F (rep P) := by
  classical
  set Sf := (Hn_finite l hodd).toFinset
  have hcov : ∀ a ∈ Sf, ∃ P, a ∈ Fib l xs ys P := fun a ha =>
    cover l h2 xs ys hxy ((Hn_finite l hodd).mem_toFinset.1 ha)
  let κ : Quaternion ℚ → Option (ZMod l) := fun a =>
    if h : a ∈ Sf then Classical.choose (hcov a h) else none
  have hκ : ∀ a ∈ Sf, ∀ Q, κ a = Q ↔ a ∈ Fib l xs ys Q := by
    intro a ha Q
    have hk : κ a = Classical.choose (hcov a ha) := by simp [κ, ha]
    have hspec := Classical.choose_spec (hcov a ha)
    rw [hk]
    constructor
    · rintro rfl; exact hspec
    · intro hQ; exact disjoint l h2 xs ys hxy hspec hQ
  rw [← Finset.sum_fiberwise_of_maps_to (g := κ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun Q _ => ?_)
  have hconst : ∀ a ∈ Sf.filter (fun a => κ a = Q), F a = F (rep Q) := by
    intro a ha
    obtain ⟨haS, hk⟩ := Finset.mem_filter.1 ha
    have haF : a ∈ Fib l xs ys Q := (hκ a haS Q).1 hk
    rw [Fib_orbit l h2 xs ys hxy (hrep Q)] at haF
    obtain ⟨u, hu, rfl⟩ := haF
    exact hinv u hu _ (hrep Q).1
  rw [Finset.sum_congr rfl hconst, Finset.sum_const]
  have hc := Q7_fibre_card l h2 xs ys hxy hodd Q
  have : Sf.filter (fun a => κ a = Q) = Sf.filter (fun a => a ∈ Fib l xs ys Q) :=
    Finset.filter_congr (fun a ha => hκ a ha Q)
  rw [this, hc]

end

/-! ## Q9 : the actual Hecke operator `Tl` -/

section Q9
open SectionA4o SectionA4e SectionA4l SectionA4m2

variable (p : ℕ) [Fact p.Prime] (h2p : (2 : ZMod p) ≠ 0) (xsp ysp : ZMod p)
  (hxyp : xsp ^ 2 + ysp ^ 2 = -1)

/-- unit-left-invariance of `a ↦ [rhoT a * g]` on `Y_p` for `a` in the norm-l shell. -/
theorem mk_rhoT_unit_mul {l : ℕ} (hpl : ¬ p ∣ l) {u a : Quaternion ℚ}
    (hu : u ∈ Section75a.Hn 1) (ha : a ∈ Section75a.Hn l) (g : SectionA2.PGL2 p) :
    (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2p xsp ysp hxyp))
        (rhoT p xsp ysp (u * a) * g)) =
      Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2p xsp ysp hxyp))
        (rhoT p xsp ysp a * g) := by
  have hu1 : IsUnit (Section74b.red p xsp ysp u) :=
    isUnit_red_of_mem p h2p xsp ysp hxyp (SectionA3a.not_dvd_one_p p) hu
  have ha1 : IsUnit (Section74b.red p xsp ysp a) := isUnit_red_of_mem p h2p xsp ysp hxyp hpl ha
  have hγ : rhoT p xsp ysp u ∈ SectionA3b.Gam p h2p xsp ysp hxyp :=
    SectionA4h.rhoT_unit_mem p h2p xsp ysp hxyp hu
  rw [rhoT_mul p h2p xsp ysp hxyp hu.1 ha.1 hu1 ha1, mul_assoc]
  apply Quotient.sound
  refine QuotientGroup.rightRel_apply.2 ?_
  have : (rhoT p xsp ysp a * g) * (rhoT p xsp ysp u * (rhoT p xsp ysp a * g))⁻¹
      = (rhoT p xsp ysp u)⁻¹ := by group
  rw [this]; exact inv_mem hγ

include h2p hxyp in
/-- **Q9.**  The actual Hecke operator `Tl` at an admissible prime `l` is the sum over the
projective line `P^1(F_l) = Option (ZMod l)`, with representatives `rep P` of the unit-orbits
of norm-`l` Hurwitz quaternions (indexed by `l`-kernel lines).  Holds for arbitrary `f` and vertex `g`;
the `l`-reduction `(xsl,ysl)` (kernel indexing) is distinct from the `p`-reduction `(xsp,ysp)`
(action on `Y_p`). -/
theorem Tl_eq_projective_sum (l : ℕ) [Fact l.Prime] (hAdm : Adm p l)
    (h2l : (2 : ZMod l) ≠ 0) (xsl ysl : ZMod l) (hxyl : xsl ^ 2 + ysl ^ 2 = -1)
    (rep : Option (ZMod l) → Quaternion ℚ) (hrep : ∀ P, rep P ∈ Fib l xsl ysl P)
    (f : EY p h2p xsp ysp hxyp) (g : SectionA2.PGL2 p) :
    (Tl p h2p xsp ysp hxyp l f).ofLp
        (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2p xsp ysp hxyp)) g) =
      ∑ P : Option (ZMod l), f.ofLp
        (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2p xsp ysp hxyp))
          (rhoT p xsp ysp (rep P) * g)) := by
  have hodd : l % 2 = 1 := Nat.odd_iff.1 hAdm.1
  rw [Tl_apply p h2p xsp ysp hxyp l hAdm]
  show U p h2p xsp ysp hxyp l hAdm.2 f.ofLp _ / 24 = _
  rw [U_mk p h2p xsp ysp hxyp l hAdm.2 f.ofLp g]
  have hQ8 := Q8_sum l h2l xsl ysl hxyl hodd
    (fun a => f.ofLp (Quotient.mk (QuotientGroup.rightRel
      (SectionA3b.Gam p h2p xsp ysp hxyp)) (rhoT p xsp ysp a * g)))
    (fun u hu a ha => by
      simp only
      rw [mk_rhoT_unit_mul p h2p xsp ysp hxyp hAdm.2 hu ha g])
    rep hrep
  have e : ∑ x ∈ (Section77a.Hn_finite l).toFinset, f.ofLp (Quotient.mk (QuotientGroup.rightRel
      (SectionA3b.Gam p h2p xsp ysp hxyp)) (rhoT p xsp ysp x * g))
      = ∑ a ∈ (Hn_finite l hodd).toFinset, f.ofLp (Quotient.mk (QuotientGroup.rightRel
      (SectionA3b.Gam p h2p xsp ysp hxyp)) (rhoT p xsp ysp a * g)) := rfl
  rw [e, hQ8, nsmul_eq_mul]
  push_cast
  field_simp

end Q9

end EDd7

#print axioms EDd7.left_min_gen
#print axioms EDd7.Q3_ker_line
#print axioms EDd7.Q5_ideal
#print axioms EDd7.Q2_rank_one
#print axioms EDd7.Q4_ker_unit
#print axioms EDd7.Q6_same_kernel
#print axioms EDd7.disjoint
#print axioms EDd7.Fib_orbit
#print axioms EDd7.Q7_fibre_card
#print axioms EDd7.Q7_exists
#print axioms EDd7.Q8_sum
#print axioms EDd7.mk_rhoT_unit_mul
#print axioms EDd7.Tl_eq_projective_sum
