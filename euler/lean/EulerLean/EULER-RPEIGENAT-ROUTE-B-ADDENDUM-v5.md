# RPEigenAt — Route B addendum (v5): Codogni–Lido, plus the exact finite-group form of `EvenConn`

v3 and v4 are unchanged. This addendum adds a second classical route found today and the analysis of `EvenConn`.
Labels: [R-p] read today in the arXiv HTML rendering of arXiv:2308.13913 (version not recorded, no printed page numbers); [C] recalled, not read; [H] hand; [L] Lean.
Status: RPEigenAt OPEN; FullLevelBound OPEN; Euler 1747 CONDITIONAL. No public announcement.

## 1. The source

Giulio Codogni and Guido Lido, *Spectral theory of isogeny graphs*, arXiv:2308.13913 [R-p].

**Definitions read.** Def. 1.1 (level H structure on E: an isomorphism φ: (ℤ/N)² → E[N] modulo H ⊂ GL₂(ℤ/N)). Def. 1.3: for distinct primes p, ℓ not dividing N, G(p,ℓ,H) has vertices the isomorphism classes of supersingular (E,φ) over F̄_p, and edges the degree-ℓ morphisms modulo postcomposition by Aut(E,φ); every vertex has ℓ+1 outgoing edges. Def. 1.5 (Weil invariant, valued in R_H = μ_N^×(F̄_p)/det H). Prop. 2.2.2: A* = ⟨ℓ⁻¹⟩A, A diagonalizable; if ℓ·Id ∈ H the spectrum is real.

**Theorem 1.4** (H ∋ scalars, det H = (ℤ/N)^×): G(p,ℓ,H) is connected, A is diagonalizable over ℝ, ℓ+1 has multiplicity one, and every other eigenvalue has absolute value below 2√ℓ − (4ℓ)^{−2|V|+3}; in particular it lies in the open Hasse interval (−2√ℓ, 2√ℓ). The authors say this recovers Pizer's theorem [Pizer, Thm 1].

**Theorem 1.6** (H any subgroup): the graph has n connected components G_i, one per orbit of ℓ on R_H; each G_i is connected. With k = order of ℓ in (ℤ/N)^×/det H and k′ least with ℓ^{k′}·Id ∈ H, A_i is diagonalizable, (ℓ+1)ζ is a simple eigenvalue for each k-th root of unity ζ, and every other eigenvalue has absolute value below 2√ℓ − (4ℓ)^{−2(d−k)k′+1} (d = |V(G_i)|), with angle in (π/k′)ℤ.

**Remark 1.16** (p = 2, H = scalars, N prime) [R-p]: the unique supersingular curve over F̄₂ has End(E) a quaternion order between ℤ[i,j,k] and ½ℤ[i,j,k]; ℓ-isogenies are elements of norm ℓ; H-structures on E correspond to PGL₂(F_N); vertices are PGL₂(F_N) modulo the image of Aut(E); each component is a quotient of the Lubotzky–Phillips–Sarnak–type Cayley graph (Davidoff–Sarnak–Valette book, ch. 4 [C]).

**Proof route of the source** [R-p, §1.4]: Deligne's theorem (Weil conjectures) applied to the cohomology of the moduli space over F_ℓ; the authors state that quaternion algebras, Deuring and Jacquet–Langlands are not used. They also cite Page–Wesolowski (adelic Deuring + Jacquet–Langlands + Deligne) as an independent proof of a variant, and Pizer for the case without level. Neither of those two was read.

## 2. How RPEigenAt follows (classical, from an established theorem), and what is not yet verified

Take (their p, ℓ, N, H) = (2, ℓ, p_ours, scalars). Hypotheses to check:
- distinct primes 2 and ℓ, both not dividing N = p_ours: holds for ℓ odd, ℓ ≠ p_ours (`Adm p ℓ`). [H]
- H = scalar matrices: contains scalars; ℓ·Id ∈ H so k′ = 1 and the spectrum is real. det H = squares, so R_H has two elements (N prime). [H]
- ℓ a square mod N: ℓ acts trivially on R_H, n = 2 components, k = 1; non-square: ℓ swaps, n = 1, k = 2. These are exactly the two cases of §3. [H]
- Trivial eigenvalues. (ℓ+1)ζ with ζ a k-th root: for k = 1, two components each give ℓ+1, spanning {1_A, 1_B} = span{1, χ}; for k = 2, ±(ℓ+1) spans {1, χ}. Every other eigenvalue has |λ| < 2√ℓ. [R-p statement, H identification]
- Symmetry: Aut(E,φ) is {±1} at every vertex (PGL₂ acts freely, Lean `free_left`), so the Hermitian form of Prop. 2.2.2 is a constant multiple of the counting form and A is symmetric, so our T_ℓ (functions) and their A (formal sums) have the same spectrum. [H, Prop. 2.2.2 R-p]
- Orthogonality: f ⟂ {1, χ}, T_ℓ f = μ f with μ real, f ≠ 0 forces μ to be one of the nontrivial eigenvalues, so |μ| < 2√ℓ ≤ 2√ℓ as RPEigenAt requires. [H]

**Identification to verify (NOT done here):** our Lean objects (`Gam`, `Yp`, `rhoT`, `Tn = U/24`, vertices Γg, edges Γg → Γρ(x)g for x ∈ Hn ℓ) are the authors' G(2,ℓ,scalars) via the Deuring correspondence in characteristic 2. The authors assert this in Remark 1.16 and cite the Davidoff–Sarnak–Valette book for the splitting F_N[i,j,k] ≅ M₂(F_N) that tracks the action on E[N]. I checked the combinatorics (24 units ↔ Aut(E), 12 in PGL₂, 24(ℓ+1) elements of norm ℓ ↔ ℓ+1 edges, vertices Γ∖PGL₂) but not the Deuring correspondence itself, nor the source's proof of Theorem 1.6. The choice of splitting (xs, ys) is immaterial by Skolem–Noether (Lean `rpeigenAt_transport`, EDc7).

**Status of Route B:** RPEigenAt classically follows from [Codogni–Lido, Thm 1.6] once the Deuring identification is accepted. This is a complete classical argument modulo (a) that external theorem, whose own proof uses Deligne; (b) the char-2 Deuring identification; (c) the arXiv version and publication status of the paper, which I did not check. It does not give a Lean proof: nothing from Deligne or the Weil conjectures is in Mathlib.

Route A (v3/v4, JL + newform + Eichler–Shimura–Weil) is kept as the parallel route.

## 3. `EvenConn` as a finite-group problem; the square/non-square cases

Lean statement (`EDd3.EvenConn`): for all g, g′ ∈ PGL₂(F_p) with χ(Γg) = χ(Γg′), the vertex Γg′ is reachable from Γg by a chain of two-step Hecke moves. Let S = ρT(Hn ℓ) ⊂ PGL₂(F_p), Γ the image of the 24 units (12 elements).
- S is stable under right multiplication by Γ and under conjugation by Γ; S = S⁻¹ in PGL₂ (x ↦ x̄, ρ(x̄)ρ(x) scalar). [H]
- Vertices reachable in two steps from Γg: Γ·(S·S)·g. So `EvenConn` ⇔ ⟨Γ, S·S⟩ ⊇ ker χ, i.e. the even-word subgroup contains PSL₂(F_p). [H, with Lean `EDd4.evenConn_iff` for the graph form]
- χ(ρ(x)) = (ℓ/p) for every x ∈ Hn ℓ, and Γ ⊂ ker χ ([L] `chiP_rhoT`, `chiP_Gam`). If (ℓ/p) = +1, all of S lies in ker χ, the generated group lies in PSL₂, two components, and S·S ≠ the whole even group needs non-bipartiteness of each. If (ℓ/p) = −1, S lies outside ker χ, the graph is bipartite between the two χ-classes, and the even words lie in ker χ. [H]
- Both signs occur for p, ℓ ≡ 3 (mod 4): (ℓ/p) = −(p/ℓ) by reciprocity. [H]
- Unconditional half, in Lean: `EDd4.reach_chi` (reachable ⇒ same χ) and `EDd4.evenConn_iff`. CI status: cloud-compiled only; not in an Actions run.

**Dickson route.** A subgroup of PSL₂(F_p) (p ≥ 5) containing Γ ≅ A₄ is A₄, S₄ (needs p ≡ ±1 mod 8), A₅ (needs p ≡ ±1 mod 10), or PSL₂(F_p); the Borel and dihedral families do not contain A₄. [C, Dickson, not read] So `EvenConn` ⇔ the even-word group is not contained in A₄, S₄ or A₅ and contains PSL₂ otherwise.
- Small ℓ relative to p (4ℓ < p²): elements of norm ℓ are distinct mod p up to sign, so |S| = 12(ℓ+1) > 60 for ℓ ≥ 5, which excludes A₄, S₄, A₅. [H, a counting sketch; not formalized]
- Large ℓ relative to p: excluding the small subgroups needs equidistribution of norm-ℓ elements among residue classes mod p, which for ℓ large is a Fourier-coefficient statement about a weight-2 theta series of level ~p²: the cusp-form part is again controlled by Deligne. [H, reasoning only]
- Formalizing either regime needs Dickson's classification of subgroups of PSL₂(F_p), which I did not find in Mathlib (searched names only).
**Conclusion.** I could not prove `EvenConn`. The unproved part is exactly: the even-word group ⟨Γ, S·S⟩ is not a proper subgroup of PSL₂(F_p) for every admissible (p, ℓ). It is a consequence of Codogni–Lido Thm 1.6 (connectedness of each G_i, plus the absence of eigenvalue −(ℓ+1) when k = 1), which I take as a cited result, not a Lean theorem.

## 4. Register updates

| Item | Update |
|---|---|
| U2–U5 (JL, weight 2, newform, ESW) | Not needed on Route B; remain open on Route A. |
| U6 | Corrected: `Section79b.h_eq` proves ncard (Hn m) = 24 σ(m), m odd. |
| New B1 | Deuring correspondence in characteristic 2 identifies G(2,ℓ,scalars) with our Hecke graph. Source: Remark 1.16 [R-p], citing DSV [C]. Not verified. |
| New B2 | Source theorem (Thm 1.6) and its proof by Deligne: external, accepted as an established result. Version/publication not checked. |
| New B3 | Page–Wesolowski and Pizer: cited by the source, not read. |
