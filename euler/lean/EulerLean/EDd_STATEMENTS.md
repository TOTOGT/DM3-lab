# EDd1–EDd4: exact Lean statements and axiom reports

Branch euler-spectral-proof. CI run 46274987738 (commit 69c0ad9) gated EDd1, EDd2, EDd3 declarations: axioms exactly [propext, Classical.choice, Quot.sound], error null. EDd4 declarations: cloud-compiled, same axiom list in the local `#print axioms` report; NOT yet in an Actions run.

Context for every statement: `variable (p : ℕ) [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (xs ys : ZMod p) (hxy : xs ^ 2 + ys ^ 2 = -1)` where the file declares it; `open Classical in` where shown.


## EDd1 (CI green)

```lean
theorem below carries a `#print axioms`.
```

```lean
theorem hn_prime_card (l : ℕ) (hl : l.Prime) (hodd : l % 2 = 1) :
    (Section75a.Hn l).ncard = 24 * (l + 1)
```

```lean
theorem Tn_norm_le (n : ℕ) (hn : n % 2 = 1) (hpn : ¬ p ∣ n)
    (f : SectionA3b.Yp p h2 xs ys hxy → ℂ) (B : ℝ) (hB : ∀ z, ‖f z‖ ≤ B)
    (y : SectionA3b.Yp p h2 xs ys hxy) :
    ‖SectionA4g.Tn p h2 xs ys hxy n hpn f y‖ ≤ (Section79a.sg n : ℝ) * B
```

```lean
open Classical in
theorem Tl_eig_norm_le (l : ℕ) (hl : Adm p l) (μ : ℂ) (f : EY p h2 xs ys hxy) (hf : f ≠ 0)
    (hT : Tl p h2 xs ys hxy l f = μ • f) : ‖μ‖ ≤ (Section79a.sg l : ℝ)
```

```lean
open Classical in
theorem trivial_bound (l : ℕ) (hl : l.Prime) (hA : Adm p l) (μ : ℝ) (f : EY p h2 xs ys hxy)
    (hf : f ≠ 0) (hT : Tl p h2 xs ys hxy l f = (μ : ℂ) • f) : |μ| ≤ (l : ℝ) + 1
```


## EDd2 (CI green)

```lean
theorem eq_case_aux {ι : Type*} (s : Finset ι) (v : ι → ℂ) (M : ℝ) (a : ℂ)
    (hM : ∀ i ∈ s, ‖v i‖ ≤ M) (hsum : ∑ i ∈ s, v i = (s.card : ℂ) * a) (ha : ‖a‖ = M) :
    ∀ i ∈ s, v i = a
```

```lean
open Classical in
theorem eq_case_local (n : ℕ) (hA : Adm p n) (μ : ℂ) (f : EY p h2 xs ys hxy)
    (hT : Tl p h2 xs ys hxy n f = μ • f) (hμ : ‖μ‖ = (Section79a.sg n : ℝ))
    (y0 : SectionA3b.Yp p h2 xs ys hxy) (hy0 : ∀ y, ‖f.ofLp y‖ ≤ ‖f.ofLp y0‖)
    (g : SectionA2.PGL2 p)
    (hg : Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2 xs ys hxy)) g = y0) :
    ∀ x ∈ Section75a.Hn n,
      f.ofLp (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2 xs ys hxy))
        (SectionA4e.rhoT p xs ys x * g)) = (μ / (Section79a.sg n : ℝ)) * f.ofLp y0
```

```lean
open Classical in
theorem eq_case_neighbor_max (n : ℕ) (hA : Adm p n) (μ : ℂ) (f : EY p h2 xs ys hxy)
    (hT : Tl p h2 xs ys hxy n f = μ • f) (hμ : ‖μ‖ = (Section79a.sg n : ℝ))
    (y0 : SectionA3b.Yp p h2 xs ys hxy) (hy0 : ∀ y, ‖f.ofLp y‖ ≤ ‖f.ofLp y0‖)
    (g : SectionA2.PGL2 p)
    (hg : Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2 xs ys hxy)) g = y0) :
    ∀ x ∈ Section75a.Hn n,
      ‖f.ofLp (Quotient.mk (QuotientGroup.rightRel (SectionA3b.Gam p h2 xs ys hxy))
        (SectionA4e.rhoT p xs ys x * g))‖ = ‖f.ofLp y0‖
```


## EDd3 (CI green)

```lean
theorem has a `#print axioms`)
* `eq_case_nb` : the equality case of the trivial bound with only a LOCAL maximality hypothesis (the neighbours of `[g]`
  have `‖f‖ <= ‖f [g]‖`).  Then every neighbour carries the value `(mu / sg n) * f [g]`.
* `step_prop`, `step2_prop`, `reach_prop` : along Hecke edges from a vertex of maximal modulus the modulus stays maximal
  and the value is multiplied by `mu / sg n`; for real `mu` two steps multiply by `1`; so `f` is constant along
  `Step2`-reachable vertices.
* `strict_bound_of_evenConn` : IF `EvenConn n` holds (any two vertices with the same value of `chi` are joined by a chain
  of two-step Hecke moves), THEN every eigenfunction `Tl n f = mu f`, `f != 0`, `f ⟂ oneY`, `f ⟂ chiE`, real `mu`,
  satisfies `|mu| < sg n`.
```

```lean
theorem in this file or the
repository discharges it.  This file does NOT prove `RPEigenAt` (which needs `|mu| <= 2 * sqrt l`).
-/
```

```lean
noncomputable abbrev vtx (g : SectionA2.PGL2 p) : SectionA3b.Yp p h2 xs ys hxy
```

```lean
def Step (n : ℕ) (y y' : SectionA3b.Yp p h2 xs ys hxy) : Prop
```

```lean
def Step2 (n : ℕ) (y y'' : SectionA3b.Yp p h2 xs ys hxy) : Prop
```

```lean
def EvenConn (n : ℕ) : Prop
```

```lean
theorem sg_pos (n : ℕ) (hn : n % 2 = 1) : (0 : ℝ) < (Section79a.sg n : ℝ)
```

```lean
open Classical in
theorem eq_case_nb (n : ℕ) (hA : Adm p n) (μ : ℂ) (f : EY p h2 xs ys hxy)
    (hT : Tl p h2 xs ys hxy n f = μ • f) (hμ : ‖μ‖ = (Section79a.sg n : ℝ))
    (g : SectionA2.PGL2 p)
    (hnb : ∀ x ∈ Section75a.Hn n, ‖f.ofLp (vtx p h2 xs ys hxy (SectionA4e.rhoT p xs ys x * g))‖
        ≤ ‖f.ofLp (vtx p h2 xs ys hxy g)‖) :
    ∀ x ∈ Section75a.Hn n, f.ofLp (vtx p h2 xs ys hxy (SectionA4e.rhoT p xs ys x * g))
      = (μ / (Section79a.sg n : ℝ)) * f.ofLp (vtx p h2 xs ys hxy g)
```

```lean
open Classical in
theorem step_prop (n : ℕ) (hA : Adm p n) (μ : ℝ) (f : EY p h2 xs ys hxy)
    (hT : Tl p h2 xs ys hxy n f = (μ : ℂ) • f) (hμ : |μ| = (Section79a.sg n : ℝ)) (M0 : ℝ)
    (hmax : ∀ y, ‖f.ofLp y‖ ≤ M0) (y y' : SectionA3b.Yp p h2 xs ys hxy) (hy : ‖f.ofLp y‖ = M0)
    (hs : Step p h2 xs ys hxy n y y') :
    ‖f.ofLp y'‖ = M0 ∧ f.ofLp y' = ((μ : ℂ) / (Section79a.sg n : ℝ)) * f.ofLp y
```

```lean
open Classical in
theorem step2_prop (n : ℕ) (hA : Adm p n) (μ : ℝ) (f : EY p h2 xs ys hxy)
    (hT : Tl p h2 xs ys hxy n f = (μ : ℂ) • f) (hμ : |μ| = (Section79a.sg n : ℝ)) (M0 : ℝ)
    (hmax : ∀ y, ‖f.ofLp y‖ ≤ M0) (y y'' : SectionA3b.Yp p h2 xs ys hxy) (hy : ‖f.ofLp y‖ = M0)
    (hs : Step2 p h2 xs ys hxy n y y'') : ‖f.ofLp y''‖ = M0 ∧ f.ofLp y'' = f.ofLp y
```

```lean
open Classical in
theorem reach_prop (n : ℕ) (hA : Adm p n) (μ : ℝ) (f : EY p h2 xs ys hxy)
    (hT : Tl p h2 xs ys hxy n f = (μ : ℂ) • f) (hμ : |μ| = (Section79a.sg n : ℝ)) (M0 : ℝ)
    (hmax : ∀ y, ‖f.ofLp y‖ ≤ M0) (y0 y : SectionA3b.Yp p h2 xs ys hxy) (h0 : ‖f.ofLp y0‖ = M0)
    (hr : Relation.ReflTransGen (Step2 p h2 xs ys hxy n) y0 y) :
    ‖f.ofLp y‖ = M0 ∧ f.ofLp y = f.ofLp y0
```

```lean
open Classical in
theorem strict_bound_of_evenConn (n : ℕ) (hA : Adm p n)
    (hE : EvenConn p h2 xs ys hxy n) (μ : ℝ) (f : EY p h2 xs ys hxy) (hf : f ≠ 0)
    (h1 : inner ℂ (oneY p h2 xs ys hxy) f = 0) (hc : inner ℂ (chiE p h2 xs ys hxy) f = 0)
    (hT : Tl p h2 xs ys hxy n f = (μ : ℂ) • f) : |μ| < (Section79a.sg n : ℝ)
```


## EDd4 (cloud-compiled only)

```lean
theorem step_chi (n : ℕ) (hpn : ¬ p ∣ n) (y y' : SectionA3b.Yp p h2 xs ys hxy)
    (hs : EDd3.Step p h2 xs ys hxy n y y') :
    SectionA4k.chiY p h2 xs ys hxy y'
      = ((quadraticChar (ZMod p) (n : ZMod p) : ℤ) : ℂ) * SectionA4k.chiY p h2 xs ys hxy y
```

```lean
theorem chi_sq_one (n : ℕ) (hpn : ¬ p ∣ n) :
    ((quadraticChar (ZMod p) (n : ZMod p) : ℤ) : ℂ) * ((quadraticChar (ZMod p) (n : ZMod p) : ℤ) : ℂ) = 1
```

```lean
theorem step2_chi (n : ℕ) (hpn : ¬ p ∣ n) (y y'' : SectionA3b.Yp p h2 xs ys hxy)
    (hs : EDd3.Step2 p h2 xs ys hxy n y y'') :
    SectionA4k.chiY p h2 xs ys hxy y'' = SectionA4k.chiY p h2 xs ys hxy y
```

```lean
theorem reach_chi (n : ℕ) (hpn : ¬ p ∣ n) (y y' : SectionA3b.Yp p h2 xs ys hxy)
    (hr : Relation.ReflTransGen (EDd3.Step2 p h2 xs ys hxy n) y y') :
    SectionA4k.chiY p h2 xs ys hxy y' = SectionA4k.chiY p h2 xs ys hxy y
```

```lean
theorem evenConn_iff (n : ℕ) (hpn : ¬ p ∣ n) :
    EDd3.EvenConn p h2 xs ys hxy n ↔
      ∀ g g' : SectionA2.PGL2 p,
        Relation.ReflTransGen (EDd3.Step2 p h2 xs ys hxy n) (EDd3.vtx p h2 xs ys hxy g) (EDd3.vtx p h2 xs ys hxy g')
          ↔ SectionA4k.chiY p h2 xs ys hxy (EDd3.vtx p h2 xs ys hxy g)
              = SectionA4k.chiY p h2 xs ys hxy (EDd3.vtx p h2 xs ys hxy g')
```


## EDd5 (cloud-compiled; standard axioms; not yet in CI)
Context: `variable (p : ℕ) [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (xs ys : ZMod p) (hxy : xs ^ 2 + ys ^ 2 = -1)`; `include h2 hxy in` where needed.
```lean
theorem rightAct (u : SectionA3a2.HurU) (l : ℕ) (hpl : ¬ p ∣ l) {α : Quaternion ℚ}
    (hα : α ∈ Section75a.Hn l) :
    α * SectionA3a3.qv u ∈ Section75a.Hn l ∧
      rhoT p xs ys (α * SectionA3a3.qv u) = rhoT p xs ys α * SectionA3a2.rho p h2 xs ys hxy u
```
```lean
theorem rhoT_unit_mul_star (u : SectionA3a2.HurU) (l : ℕ) (hpl : ¬ p ∣ l) {x : Quaternion ℚ}
    (hx : x ∈ Section75a.Hn l) :
    rhoT p xs ys (SectionA3a3.qv u * x) * rhoT p xs ys (star x) = SectionA3a2.rho p h2 xs ys hxy u
```
```lean
def S (l : ℕ) : Set (SectionA2.PGL2 p)
```
```lean
def SS (l : ℕ) : Set (SectionA2.PGL2 p)
```
```lean
def Wsub (l : ℕ) : Subgroup (SectionA2.PGL2 p)
```
```lean
theorem Hn_nonempty (n : ℕ) (hn : n % 2 = 1) : ∃ x, x ∈ Section75a.Hn n
```
```lean
theorem S_inv (l : ℕ) (hpl : ¬ p ∣ l) {a : SectionA2.PGL2 p} (ha : a ∈ S p xs ys l) :
    a⁻¹ ∈ S p xs ys l
```
```lean
theorem S_mul_Gam (l : ℕ) (hpl : ¬ p ∣ l) {a γ : SectionA2.PGL2 p} (ha : a ∈ S p xs ys l)
    (hγ : γ ∈ SectionA3b.Gam p h2 xs ys hxy) : a * γ ∈ S p xs ys l
```
```lean
theorem Gam_subset_SS (l : ℕ) (hl : l % 2 = 1) (hpl : ¬ p ∣ l) {γ : SectionA2.PGL2 p}
    (hγ : γ ∈ SectionA3b.Gam p h2 xs ys hxy) : γ ∈ SS p xs ys l
```
```lean
theorem Gam_le_Wsub (l : ℕ) (hl : l % 2 = 1) (hpl : ¬ p ∣ l) :
    SectionA3b.Gam p h2 xs ys hxy ≤ Wsub p xs ys l
```
```lean
theorem eps_sq (n : ℕ) (hpn : ¬ p ∣ n) :
    quadraticChar (ZMod p) (n : ZMod p) * quadraticChar (ZMod p) (n : ZMod p) = 1
```
```lean
theorem chiP_S (l : ℕ) (hpl : ¬ p ∣ l) {a : SectionA2.PGL2 p} (ha : a ∈ S p xs ys l) :
    (((SectionA4k.chiP p a : ℤˣ)) : ℤ) = quadraticChar (ZMod p) (l : ZMod p)
```
```lean
theorem Wsub_le_ker (l : ℕ) (hpl : ¬ p ∣ l) :
    Wsub p xs ys l ≤ (SectionA4k.chiP p).ker
```
```lean
theorem step_vtx (n : ℕ) (g : SectionA2.PGL2 p) {x : Quaternion ℚ} (hx : x ∈ Section75a.Hn n) :
    Step p h2 xs ys hxy n (vtx p h2 xs ys hxy g) (vtx p h2 xs ys hxy (rhoT p xs ys x * g))
```
```lean
theorem step_symm (n : ℕ) (hpn : ¬ p ∣ n) {y y' : SectionA3b.Yp p h2 xs ys hxy}
    (h : Step p h2 xs ys hxy n y y') : Step p h2 xs ys hxy n y' y
```
```lean
theorem step2_symm (n : ℕ) (hpn : ¬ p ∣ n) {y y' : SectionA3b.Yp p h2 xs ys hxy}
    (h : Step2 p h2 xs ys hxy n y y') : Step2 p h2 xs ys hxy n y' y
```
```lean
theorem step2_vtx (n : ℕ) (g : SectionA2.PGL2 p) {a b : SectionA2.PGL2 p} (ha : a ∈ S p xs ys n)
    (hb : b ∈ S p xs ys n) :
    Step2 p h2 xs ys hxy n (vtx p h2 xs ys hxy g) (vtx p h2 xs ys hxy (a * b * g))
```
```lean
theorem reach_symm {α : Type*} (r : α → α → Prop) (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a
```
```lean
theorem evenConn_iff_gen (n : ℕ) (hn : n % 2 = 1) (hpn : ¬ p ∣ n) :
    EDd3.EvenConn p h2 xs ys hxy n ↔
      ∀ k : SectionA2.PGL2 p, SectionA4k.chiP p k = 1 → k ∈ Wsub p xs ys n
```
```lean
theorem evenConn_iff_eq_ker (n : ℕ) (hn : n % 2 = 1) (hpn : ¬ p ∣ n) :
    EDd3.EvenConn p h2 xs ys hxy n ↔ Wsub p xs ys n = (SectionA4k.chiP p).ker
```
```lean
theorem Tl_oneY_eq (n : ℕ) (h : Adm p n) :
    Tl p h2 xs ys hxy n (oneY p h2 xs ys hxy) = ((Section79a.sg n : ℝ) : ℂ) • oneY p h2 xs ys hxy
```
```lean
theorem Tl_chiE_eq (n : ℕ) (h : Adm p n) :
    Tl p h2 xs ys hxy n (chiE p h2 xs ys hxy)
      = (((Section79a.sg n : ℝ) * (quadraticChar (ZMod p) (n : ZMod p) : ℤ) : ℝ) : ℂ) • chiE p h2 xs ys hxy
```
```lean
theorem Tl_matrix [Fintype (Y p h2 xs ys hxy)] (n : ℕ) (h : Adm p n) (f : EY p h2 xs ys hxy)
    (i : Y p h2 xs ys hxy) :
    (Tl p h2 xs ys hxy n f).ofLp i = ∑ j, ((Tmat p h2 xs ys hxy n i j : ℚ) : ℂ) * f.ofLp j
```

## EDd6 (cloud-compiled, CI pending)
def RPEigenAll : Prop := forall p [Fact p.Prime], p % 4 = 3 -> 3 < p -> forall h2 xs ys hxy l, l.Prime -> Adm p l -> forall mu f, f != 0 -> <oneY,f> = 0 -> <chiE,f> = 0 -> Tl l f = mu f -> |mu| <= 2 sqrt l
theorem hprime_of_rpeigenAll : RPEigenAll -> EDb8.HPrime
theorem euler_1747_of_rpeigenAll : RPEigenAll -> forall n, n % 4 = 2 -> exists a b, EulerGood a /\ EulerGood b /\ a + b = n
