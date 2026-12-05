# RPEigenAt — Route B (Codogni–Lido) as a classical derivation — v7

Date: 2026-11-29. Branch `euler-spectral-proof`. Attribution: sluhcdf@gmail.com + Sonnet 5.5.
Status line (preserved): RPEigenAt OPEN in Lean. RPEigen OPEN. FullLevelBound OPEN. Euler 1747 CONDITIONAL.
Nothing merged to main. This document claims a classical derivation modulo the listed external inputs; it claims no Lean closure.

Two separate statuses are kept throughout:
- **[CL] classical closure**: derivation on paper from cited theorems.
- **[LK] Lean kernel closure**: a declaration compiled with only propext, Classical.choice, Quot.sound.

---------------------------------------------------------------------------------------------------

## 0. What was actually read, and what was not

Source: G. Codogni, G. M. Lido, *Spectral theory of isogeny graphs*, arXiv:2308.13913.
- Version read: **v5 (7 Apr 2026)**, HTML rendering at arxiv.org/html/2308.13913v5. Abstract page: "Accepted for publication in the Journal of Number Theory", **J. Number Theory 286 (September 2026), pp. 131–184**, doi 10.1016/j.jnt.2026.02.006.
- Passages read in full this session: Introduction §1.1 (Definitions 1.1, 1.3, 1.5; Theorems 1.4, 1.6; Remark 1.7), §1.2 (Corollary 1.8 and following), §1.4 (relation with other works), **Remark 1.16**, §2.1 (Definitions 2.1.1, 2.1.2, Proposition 2.1.3), §2.2 (Proposition 2.2.2, Remark 2.2.4), Definition 2.3.1.
- The tool returned the first 50 000 of 142 032 characters of the page. **Not read**: the rest of §2.3 (including Theorem 2.3.8), §2.4, §§3–5 (the proof, via Theorem 4.18, which the paper says "rel[ies] on more advanced algebraic geometry"; §1.4 says the argument "still boils down to Deligne's Theorem"), appendices.
- **Printed page numbers are not available from the HTML.** The statements below are cited by theorem number and arXiv version. A page number for Theorem 1.6 in the JNT pagination (131–184) has NOT been verified.
- Not read at all: Pizer, Page–Wesolowski, Davidoff–Sarnak–Valette. Nothing below depends on them; they are cited by CL as parallel proofs.

Correction to my v5 addendum: Remark 1.16 states only that, for p = 2 and H = scalar matrices mod a prime level N, the graphs are "closely related" to the Cayley graphs X_{ℓ,N} of Davidoff–Sarnak–Valette and that a connected component of G(2,ℓ,H) is a **quotient** of X_{ℓ,N}. It does not state the identification with our Lean operator. The identification in §2 below is derived by me from Definition 1.3, using Remark 1.16 only as a consistency check.

---------------------------------------------------------------------------------------------------

## 1. Theorem 1.6 of Codogni–Lido, quoted, and its hypotheses matched

### 1.1 Definitions (as printed, v5)

- Def 1.1: for N ≥ 1 and H ≤ GL₂(Z/N), a level-H structure on E/k (N invertible in k) is an isomorphism φ: (Z/N)² → E[N] taken up to φ ~ φ∘h, h ∈ H.
- Def 1.3: p, ℓ **distinct primes not dividing N**. Vertices: representatives of isomorphism classes of supersingular (E,φ), E/F̄_p. Edges (E_i,φ_i) → (E_j,φ_j): degree-ℓ morphisms (isogenies α with α∘φ_i = φ_j∘h for some h ∈ H), **modulo postcomposition by Aut(E_j,φ_j)**. A = (a_ij), a_ij = number of edges (E_j,φ_j) → (E_i,φ_i). A acts on C^V by v ↦ Σ v_i over edges v → v_i (§2). Out-degree ℓ+1.
- Aut(E,φ) = {u ∈ Aut E : φ⁻¹uφ ∈ H} (Remark 1.2).
- Def 1.5: Weil invariant w(φ) = w(φ(1,0), φ(0,1)) ∈ R_H := μ_N^×(F̄_p)/det(H); R_H is acted on by ℓ (ζ ↦ ζ^ℓ); orbits C_1..C_n; G_i := w⁻¹(C_i).

### 1.2 Theorem 1.6 (verbatim content)

"With the notation of Definition 1.3, let G = G(p,ℓ,H) with **H any subgroup of GL₂(Z/N)**, and let G_1,…,G_n be the subgraphs defined above.
(Connected components) Each G_i is connected, i.e. G has n connected components. [isomorphism of the G_i under a normalizer-determinant condition.]
(Spectrum) Denote by k the order of ℓ in (Z/N)^×/det(H), and by k′ the smallest positive integer such that ℓ^{k′}·Id ∈ H. The adjacency matrix A_i of G_i is **diagonalizable over C** and, for each k-th root of unity ζ, the number (ℓ+1)ζ is an eigenvalue of A_i of **multiplicity one**. The other eigenvalues of A_i are complex numbers with angle in (π/k′)Z and absolute value **smaller than** 2√ℓ − (4√ℓ)^{−2(d−k)k′+1} [exponent and base confirmed from the LaTeX alttext; v6 had 4ℓ in error], where d is the number of vertices of G_i."

Theorem 1.4 (H ∋ scalars, det H = (Z/N)^×) is **not** applicable to us: with H = scalars, det H = squares ≠ (Z/N)^×. Theorem 1.6 is the one used.

### 1.3 Instantiation: (p_CL, ℓ, N, H) = (2, ℓ, p, Z), Z = all scalar matrices mod p

Here p is our Lean level (prime, p ≡ 3 mod 4, p > 3), ℓ our prime (ℓ ≡ 3 mod 4, ℓ ≠ p).

| Hypothesis of Def 1.3 / Thm 1.6 | Our situation | Matched? |
|---|---|---|
| p_CL prime | 2 | yes |
| ℓ prime, ℓ ≠ p_CL | ℓ odd prime | yes (Adm: Odd ℓ) |
| N positive integer coprime to p_CL·ℓ | N = p odd prime, p ∤ ℓ | yes (Adm: ¬ p ∣ ℓ) |
| H ≤ GL₂(Z/N) arbitrary | H = Z(scalars) | yes |
| characteristic restriction | none stated in Thm 1.6; Prop 1.12 treats p = 2 separately, so p = 2 is a contemplated case | yes (stated generality; proof not read) |
| ℓ ≡ 3 mod 4, p ≡ 3 mod 4, p > 3 | not hypotheses of the theorem | extra, harmless |

Computed quantities (N = p odd prime, H = Z):
- det H = (Z/p)^{×2}, index 2. R_H = μ_p^× / squares has 2 elements.
- ε := (ℓ/p) Legendre symbol. ℓ acts on R_H trivially iff ε = +1.
- **ε = +1**: n = 2 components, k = 1.
- **ε = −1**: n = 1 component, k = 2 (eigenvalues +(ℓ+1) and −(ℓ+1) each of multiplicity one, bipartite structure, Remark 1.7).
- k′ = 1 (Z ∋ ℓ·Id). So the "other" eigenvalues have angle in πZ, i.e. are **real**.
- Exponent RESOLVED (LaTeX `alttext` of the v5 HTML): Theorem 1.4 reads `2\sqrt{\ell}-\left(4\sqrt{\ell}\right)^{-2|V|+3}`; Theorem 1.6 reads `2\sqrt{\ell}-\left(4\sqrt{\ell}\right)^{-2(d-k)k'+1}`. So the correct base is **4√ℓ, not 4ℓ** (my v6 transcription was wrong), and the exponent is literally −2(d−k)k′+1. For d > k, k′ ≥ 1 it is ≤ −1, so the subtracted term is positive and every other eigenvalue satisfies |λ| < 2√ℓ strictly. (If d = k there are no other eigenvalues.) The quantitative bound is derived from the strict statement by Lemma 2.3.10 (monic integral polynomial, phases in (π/k′)Z ⇒ |λ| < 2√ℓ − (4√ℓ)^{−2dk′+1}), an algebraic-integer argument; the inequality we need is the strict one.
- Since 2√ℓ < ℓ+1 for all ℓ ≥ 2, the "other" eigenvalues never coincide with (ℓ+1)ζ.

---------------------------------------------------------------------------------------------------

## 2. The identification: CL graph G(2,ℓ,Z) = our Lean operator Tl

Notation: O = End(E₀), E₀: y²+y = x³ over F̄₂. Hur = Hurwitz order. Γ = SectionA3b.Gam (12 elements). Y = SectionA3b.Yp = Γ\PGL₂(F_p) (cosets Γg). S = ρT(Hn ℓ) ⊂ PGL₂(F_p).

Each step is labelled **[classical input X#]** (external, with the status of my reading) or **[derived]** (checked here by algebra from the preceding).

**Step 1 (one vertex curve).** Up to isomorphism E₀ is the unique supersingular curve over F̄₂ **[X1: classical; asserted in CL Remark 1.16; primary source passage NOT read by me]**.

**Step 2 (endomorphism ring).** O = End(E₀) is a maximal order in the quaternion algebra ramified at {2,∞}, isomorphic to Hur; Aut(E₀) = O^× has 24 elements **[X2: Deuring; classical; primary passage NOT read]**. CL Remark 1.16 states Z[i,j,k] ⊂ O ⊂ ½Z[i,j,k], consistent with Hur.
 - [LK, partial, not CI'd for the general statement] Corpus: `DeuringAut` (group of 24 admissible parameters over F4, card 24, decided in kernel), `DeuringHurwitzAction.hurAct` (Hur → AddMonoid.End of Mathlib's `(E K).Point` for K ⊃ F4, a ring homomorphism). **Not** proved: that this action is faithful on F̄₂-points, that End(E₀) is exactly Hur (the file states these are not proved), degree = reduced norm, completeness of the list of 24 automorphisms (cited, Silverman App. A).

**Step 3 (action on torsion).** E₀[p] ≅ (Z/p)² and the ring map O/pO → End(E₀[p]) is an isomorphism onto M₂(F_p) **[X3: classical (injectivity: an endomorphism killing E[p] is divisible by p; dimension count 4 = 4); source theorem numbers NOT verified by me]**. Fix φ₀: (Z/p)² ≅ E₀[p]; write ρ_{φ₀}(α) = φ₀⁻¹ α|_{E₀[p]} φ₀ ∈ M₂(F_p).

**Step 4 (rhoT versus ρ_{φ₀}).** Both ρ_{φ₀}∘(Hur ≅ O) and rhoT are ring isomorphisms Hur/p → M₂(F_p) (a ring map out of the central simple algebra Hur/p is injective; dimensions match). By Skolem–Noether they differ by conjugation by some c ∈ GL₂(F_p). Replace φ₀ by φ₀∘c to get ρ_{φ₀} = rhoT on Hur.
 - [LK] `DeuringSkolemNoether.exists_conj_two` (compiled in the corpus per its own header; the header says CI is the only compiler — compile status to be re-confirmed before citing). `EDc7.Conj`/`transport` and the draft `EDcSplitTransport.rpeigenAt_all` show RPEigenAt at one splitting (xs,ys) implies it at every splitting. The draft `splitting_transport.lean` is **never compiled** per its own header.

**Step 5 (vertices).** Pairs (E,φ) up to isomorphism, mod H = Z: E ≅ E₀ (Step 1). An isomorphism class is an Aut(E₀)-orbit of φ in Iso((Z/p)²,E₀[p])/Z. Writing φ = φ₀∘g, g ∈ GL₂(F_p), a unit u acts by φ ↦ uφ = φ₀·ρ(u)·g: **left multiplication** by ρ(u). So vertices ↔ Γ\PGL₂(F_p) where Γ = image of O^× in PGL₂. **[derived]** Γ has 12 elements: ρ(u) scalar ⇒ u = ±1 because the coordinates (±1/2 or ±1) of the imaginary part of a unit ≠ ±1 are not divisible by an odd p in the basis of ½Z[i,j,k] **[derived]**. Hence |Aut(E,φ)| = 2 at every vertex (= {±1}, as −1 ∈ Z).

**Step 6 (edges).** Out-edges of (E₀,φ₀g) ↔ degree-ℓ isogenies E₀ → E₀ up to Aut(E₀) ↔ O^×\{x ∈ O : N(x) = ℓ} = O^×\Hn ℓ **[X5: degree = reduced norm; ℓ+1 cyclic subgroups of E[ℓ]; consistent with CL Remark 1.16 "elements of norm ℓ ... up to postcomposition by automorphisms"; source passages NOT read]**. For x of norm ℓ, α∘φ₀ = φ₀∘ρ(α) with ρ(α) ∈ GL₂(F_p) (ℓ prime to p). The target of α from φ₀g is φ₀ρ(α)g, i.e. the PGL-class [ρ(x)g].

**Step 7 (multiplicity and the factor 24 — derived, this is the point to check).**
- CL multiplicity of the edge v_i → v_j (reps g_i, g_j): m_ij/|Aut(E_j,φ_j)| = m_ij/2, with m_ij := #{x ∈ Hn ℓ : [ρ(x)g_i] = [g_j]} (exact equality with the chosen representative, because a morphism is required to land on (E_j,φ_j) itself).
- Lean multiplicity: Tl f(Γg_i) = (1/24) Σ_{x ∈ Hn ℓ} f(Γρ(x)g_i) (`Tn = U/24`, `SectionA4e.U_mk`). The coefficient of f(Γg_j) is #{x : [ρ(x)g_i] ∈ Γ[g_j]}/24.
- Left multiplication by u ∈ O^× permutes Hn ℓ and, on classes, multiplies by ρ(u). Γ acts freely on the left of PGL₂, so the Γ-orbit of [g_j] has 12 elements and the fibres over the 12 elements have equal size m_ij. Hence the coefficient is 12·m_ij/24 = m_ij/2. **Equal to CL's.** [derived]
- Sanity: Σ_j m_ij/2 = (1/2)#{x : [ρ(x)g_i] is a chosen representative} = (1/2)·|Hn ℓ|/12 = (1/2)·2(ℓ+1) = ℓ+1 ✓ (using |Hn ℓ| = 24(ℓ+1), `Section79b.h_eq`, `EDd1.hn_prime_card`).
- Conclusion: **Lean's Tl on EY = Cᵛ equals Aᵀ**, where A is the CL adjacency matrix of G(2,ℓ,Z). (Tl f)(v) = Σ_{edges v→w} f(w) = Σ_w a_{wv} f(w).
 - Aᵀ has the same spectrum as A, the same algebraic and geometric multiplicities of every eigenvalue, and is diagonalizable iff A is. [derived, linear algebra]

**Step 8 (Weil invariant versus chiY).** Weil pairing bilinear alternating nondegenerate, degree law e(αP,αQ) = e(P,Q)^{deg α} (CL cite [57, Ch. III, Prop. 8.2] = Silverman AEC III.8.2 for this; the text of CL quotes it verbatim as their source). Then w(φ₀g) = w(φ₀)^{det g}; automorphisms of E₀ have det ρ = 1; and in R_H = μ_p^×/squares the class is determined by the quadratic character of det g up to a global sign (the sign of w(φ₀)). So the components G_i are the level sets of chiY, and Weil-invariant component index = (sign)·chiY.
 - [LK, conditional] `WeilBridge.levelLabel_eq_or_neg_chiY`, `bool_label_dichotomy`, `orth_iff_ker_of_pairing_label`: from an abstract pairing with the stated properties, the label equals chiY up to a global sign and orthogonality to {1, chiE} is equivalent in both cases. These are conditional on the abstract hypotheses of the file (PairingV, and for the Hecke statement the intertwining hypothesis `hint`); the file's own header says it was UNTESTED until CI, so I record it as "claimed in header, not re-verified this session".

Under Steps 1–8, G(2,ℓ,Z) with the identifications above is, as a directed multigraph with the operator Tl, exactly the graph on Y with Tl. ε = chiP(ρT x) for all x ∈ Hn ℓ (`SectionA4k.chiP_rhoT`) matches the ε of §1.3 (Legendre symbol of ℓ mod p).

---------------------------------------------------------------------------------------------------

## 3. Derivation of RPEigenAt from Theorem 1.6

**Claim.** Let p ≡ 3 (4), p > 3, ℓ prime ≡ 3 (4), Adm p ℓ, f ≠ 0 in EY, ⟨oneY,f⟩ = ⟨chiE,f⟩ = 0, Tl f = μ f with μ ∈ R. Then |μ| < 2√ℓ (in particular ≤ 2√ℓ).

Proof (given the identification of §2 and Theorem 1.6 with k′ = 1).
1. The exceptional vectors. Tl·oneY = (ℓ+1)·oneY and Tl·chiE = ε(ℓ+1)·chiE (each of the 24(ℓ+1) terms of U contributes chiY(ρ(x)g) = ε·chiY(g); [LK: `Tn_const`, `Tl_one_eig` exist; the chiE eigen-identity is not in a compiled declaration I have confirmed this session]).
2. Case ε = +1. Two components G_±, the level sets of chiY. oneY = 1_{G₊}+1_{G₋}, chiE = 1_{G₊}−1_{G₋}, so span{oneY,chiE} = span{1_{G₊},1_{G₋}}. By Theorem 1.6 each A_i has (ℓ+1) with multiplicity one, so the (ℓ+1)-eigenspace of Aᵀ = Tl is exactly span{1_{G₊},1_{G₋}} (dimension 2 = number of components; both vectors lie in it by step 1).
   Suppose μ = ℓ+1. Then f lies in that eigenspace and is orthogonal to it, so f = 0: contradiction. Suppose μ ≠ ℓ+1. Since μ is an eigenvalue of some A_i and (ℓ+1) is a simple eigenvalue of A_i, μ is one of the "other" eigenvalues, so |μ| < 2√ℓ.
3. Case ε = −1. One component, k = 2, k′ = 1. Eigenvalues +(ℓ+1) and −(ℓ+1) each of multiplicity one, eigenvectors oneY and chiE (step 1). If μ = ±(ℓ+1), f is a multiple of oneY or chiE and orthogonality forces f = 0. Otherwise μ is an "other" eigenvalue: |μ| < 2√ℓ.
4. In both cases μ is real: the theorem says the other eigenvalues have angle in πZ (k′ = 1); in any case the hypothesis μ ∈ R is given.
5. Remark: the hypotheses p ≡ 3 mod 4, ℓ ≡ 3 mod 4 are not used by Theorem 1.6; the statement obtained is for all odd primes ℓ ≠ p and all primes p > 3 (a strictly stronger statement than RPEigenAt).

Status:
- **[CL] closed modulo**: (i) Theorem 1.6 of Codogni–Lido as published (whose proof I have not read; it rests on Deligne's theorem per the authors); (ii) inputs X1, X2, X3, X5 (classical Deuring/Silverman facts whose primary theorem numbers I have **not** read and therefore do not state); (iii) the Weil-pairing input of Step 8; (iv) Steps 4–8 as derived above. Not yet checked by a specialist (cf. v4 items U7, U9).
- **[LK] not closed.** No declaration in the corpus proves any part of Theorem 1.6, and none can, as the proof needs the Weil conjectures for modular curves in characteristic ℓ. No axiom has been introduced and none will be.

What would falsify the derivation: (a) Theorem 1.6 failing at p_CL = 2; (b) |Aut(E,φ)| ≠ 2 for some vertex (excluded for odd p in Step 5); (c) Step 7 factor mismatch (checked above); (d) chiY not matching the Weil invariant (Step 8).

---------------------------------------------------------------------------------------------------

## 3A. The same conclusion from Theorem 2.3.8 directly (preferred form; no multiplicity discussion needed)

Statements read in v5 (innerText offsets in the HTML; printed pages unavailable):
- **Remark 2.3.6**: ker(w_{i,*}) = span of combinations of vertices with the same Weil invariant whose coefficients sum to zero; ker(w_*) = ⊕_{ξ∈R_H} {x ∈ Q^{V_ξ} : Σ x_v = 0}. It is stable under the adjacency matrix A_i.
- **Proposition 2.3.7**: spec(A_i) = (ℓ+1)μ_k(C) ∪ spec(A_i | ker(w_{i,*})⊗C).
- **Theorem 2.3.8 (= Theorem 4.18)**: "Let G be as in Definition 1.3 ... the absolute values of the eigenvalues of A_i restricted to ker(w_{i,*})⊗C are strictly smaller than 2√ℓ." Definition 1.3 is the only hypothesis block (distinct primes p, ℓ not dividing N, H any subgroup). No restriction on the characteristic p appears in Theorem 2.3.8, 4.17 or 4.18 as printed.
- **Corollary 2.3.9**: each G_i is connected (deduced from Theorem 2.3.8).
- **Theorem 4.17** (summing up Thm 4.6, Lemmas 4.14, 4.15): for primes ℓ′ ∤ pℓN there is a non-canonical isomorphism H¹_ét(A_{F̄_ℓ}, Q_ℓ′) ≅ (ker(w_{i,*})⊗Q_ℓ′)^{⊕2} conjugating T_ℓ to the adjacency matrix. Proof of the bound (end of §4, read): Eichler–Shimura relation plus Weil conjectures (their Theorems 3.7, 3.8) give |eigenvalue| ≤ 2√ℓ; equality is excluded by a contradiction argument "in the spirit of [16, Theorem 2.1]" (Frobenius/Verschiebung, good reduction, determinant of T_ℓ on a Z_ℓ-lattice). I did not read Theorems 3.7, 3.8, 4.6, Lemmas 4.14, 4.15 or the proofs.
- Their method works directly with elliptic curves and moduli spaces; §1.4 says it "does not involve quaternion algebras, the Deuring and the Jacquet–Langlands correspondences". So Deuring enters only in OUR identification (§2), never in their theorem.

**Derivation.** Let f ∈ EY, f ≠ 0, ⟨oneY,f⟩ = ⟨chiE,f⟩ = 0, Tl f = μ f, μ ∈ R.
1. [LK] `EDc6.orth_iff_fibre_sums`: ⟨1,f⟩ = ⟨χ,f⟩ = 0 ⇔ Σ_{χ=1} f = 0 = Σ_{χ=−1} f.
2. [LK conditional on abstract pairing, plus classical Step 8] the level sets of χ are the Weil-invariant fibres V_ξ (ξ ∈ R_H, two elements). So f ∈ ker(w_*)⊗C.
3. [LK] Intertwining (explicit, not by spectra alone): `EDd5.Tl_matrix` + `EdgeCount.Tn_matrix`: (Tl f)(i) = Σ_j Tmat(i,j) f(j), with Tmat(i,j) = N_ij/2 and N_ij = #{x ∈ Hn ℓ : rhoT x · rep i = rep j}. `EdgeCount.Tmat_symm` and `Tl_symm`: Tmat is symmetric. By Step 7 (classical, with the Lean fibre bijection `EdgeCount.cosMap`) Tmat(i,j) = a_ij, the CL adjacency entry. Since symmetric, A = Aᵀ and the coordinate vector of f satisfies A f = μ f. So f is an eigenvector of A_i inside ker(w_{i,*})⊗C (each G_i is invariant; some component of f is nonzero and is an eigenvector of that A_i).
4. Theorem 2.3.8 ⇒ |μ| < 2√ℓ.
This proves the exact RPEigenAt inequality (non-strict form |μ| ≤ 2√ℓ is implied), without using multiplicities, diagonalizability, or Theorem 1.6's spectrum clause. The §3 argument via Theorem 1.6 gives the same conclusion and remains as a cross-check.

**Where connectivity enters:** only for EvenConn (§4), not for RPEigenAt.

**Composition with the Euler conclusion (classical).** The ledger chain is FullLevelBound ⇒ RPEigenAt ⇒ RPEigen ⇒ H31gt3 ⇒ `euler_1747_of_rpeigen`. The derivation above gives RPEigenAt for every prime p ≡ 3 mod 4, p > 3 and every admissible splitting (xs,ys) (the splitting enters only through the choice of φ₀ in Step 4, via Skolem–Noether). Hence RPEigen for all such p, and the existing conditional composition applies: classically, under the classical status of this document, the Euler 1747 conclusion follows. I have not re-audited the statement of `euler_1747_of_rpeigen` and `H31gt3` in this session; the previously recorded ledger status for them is "conditional on RPEigen" and is unchanged.

---------------------------------------------------------------------------------------------------

## 4. EvenConn, made precise

Let S = ρT(Hn ℓ) ⊂ G := PGL₂(F_p), χ = quadratic character of det (kernel K = PSL₂(F_p), index 2).

**Lemma 4.1 (facts about S).** For prime ℓ ∤ p:
(a) S = S⁻¹ (x̄ ∈ Hn ℓ and ρ(x)ρ(x̄) = ℓ is scalar).
(b) ΓS = S = SΓ (units multiply Hn ℓ to itself on either side).
(c) **Γ ⊂ S·S**: for u ∈ O^× and x ∈ Hn ℓ, ρ(ux)ρ(x̄) = ρ(u)·ℓ = ρ(u) in PGL.
(d) S·S ⊂ K (χ(ρ(x)) = ε ∀x).
**Consequence.** Let W := ⟨S·S⟩. By (c), Γ ⊂ W. So "the even-word subgroup" and "the subgroup generated jointly with Γ" **coincide**; there is no extra generator to add. W is a subgroup of K containing the A₄ = Γ.

**Lemma 4.2 (reformulation, exact).** Vertex Γg reaches Γg′ by Step2 iff g′g⁻¹ ∈ W (because ΓWg = Wg). Hence

  EvenConn ⇔ W = K = PSL₂(F_p).

(This is the content of the Lean definition `EDd3.EvenConn` read at the level of the quotient; the Lean proof of this equivalence has not been written. `EDd4.evenConn_iff` proves only the weaker reformulation EvenConn ⇔ (Step2-reachability ⇔ equal chiY).)

**Dickson (not in Mathlib; statement recalled, source not read).** For p ≥ 5 prime, a subgroup of PSL₂(F_p) containing A₄ is A₄, S₄ (p ≡ ±1 mod 8), A₅ (p ≡ ±1 mod 10) or PSL₂(F_p). (A Borel subgroup contains no A₄ for p > 3: its p′-subgroups are cyclic; dihedral groups contain no A₄.) The containment A₄ = Γ ⊂ W is Lemma 4.1(c), not a consequence of Dickson. So the exact unproved subgroup exclusion is: **W ≠ A₄, S₄, A₅.**

**Counting exclusion (derived).** If 4ℓ < p², then x ↦ ρ(x) is injective on Hn ℓ modulo ±1: ρ(x) = λρ(x′) ⇒ λ² = N(x)/N(x′) = 1 ⇒ λ = ±1 ⇒ x ∓ x′ = p·y with y ∈ Hur, N(x ∓ x′) = p²N(y) ≤ 4ℓ < p² ⇒ y = 0. So |S| = 12(ℓ+1) and |W| ≥ |S·s| = |S| = 12(ℓ+1) > 60 for ℓ ≥ 5. For ℓ = 3 (|S| = 48) the counting does not exclude A₅; this occurs only for p ≡ ±1 mod 10, p ≡ 3 mod 4 with 12 < p² (e.g. p = 11, 19, 31, …) and requires the separate finite check below (done for p = 11, 19, 23; general p not done).
**Not covered by counting**: all ℓ ≥ p²/4.

**Numerical check (this session, `/tmp/num/evenconn.py`, Python, exact group closure).** For 28 pairs (p,ℓ) with p ∈ {7,11,19,23}, ℓ ∈ {3,7,11,19,23,31,43,47,59}, ℓ ≡ 3 mod 4, ℓ ≠ p: W = PSL₂(F_p) in all 28 cases, including p = 11, ℓ = 3 (the A₅ candidate), and 12 cases with 4ℓ ≥ p² (where |S| < 12(ℓ+1) because of collisions, confirming the counting hypothesis is the right one). Both signs ε occurred. The run was cut at the time limit after p = 23, ℓ = 19; p = 31, 43, 47 not run. This is evidence, not proof.

**What closes it.**
- Route B: Theorem 1.6 gives connectivity of each G_i. If ε = −1: G connected, bipartite with parts the level sets of chiY (Remark 1.7), so two vertices with equal chiY are joined by an even-length path ⇒ Step2-reachable. If ε = +1: each G_i is connected and non-bipartite (−(ℓ+1) is not an eigenvalue, as all other eigenvalues have modulus < 2√ℓ < ℓ+1; a connected regular bipartite graph has eigenvalue −degree), so within G_i there are walks of every sufficiently large length between any two vertices, in particular even ones. Therefore **EvenConn holds, classically, as a corollary of Theorem 1.6** (same external dependency; no separate strong-approximation argument is needed).
- A route avoiding Deligne is not excluded: for fixed p, a Rankin-type bound a(n) = O(n^{k/2−1/5}) (recalled, not verified) on cusp-form coefficients would give equidistribution of Hn ℓ mod p for ℓ ≥ ℓ₀(p), hence EvenConn for large ℓ, without Deligne; the intermediate range p²/4 ≤ ℓ < ℓ₀(p) would remain. This is an observation about a possible argument, not a result. My earlier phrase "large ℓ needs Deligne-strength input" described the limit of the elementary counting argument only, and should not be read as an impossibility claim.

---------------------------------------------------------------------------------------------------

## 5. Lean status after this session (what exists, what does not)

[LK] verified (CI run 46274987738, commit 69c0ad9): EDd1–EDd3 (12 declarations): shell count 24(ℓ+1), trivial bound |μ| ≤ ℓ+1, equality-case propagation, conditional strict bound given `EvenConn`.
[LK] cloud-compiled only, committed e279e76, not yet in CI: EDd4 (`step_chi`, `step2_chi`, `reach_chi`, `evenConn_iff`), standard axioms.
[LK] in corpus, status per file headers (re-confirmation of compile status needed before citing): DeuringSkolemNoether, DeuringAut (24 automorphisms over F4), DeuringHurwitzAction, DeuringE4Link, WeilBridge (conditional), EDc7 (Conj/transport).
NEW this session: **EDd5** (cloud-compiled, standard axioms, 10 declarations, not yet in CI; see `euler/lean/EulerLean/ED/EDd5.lean`): `rightAct`, `rhoT_unit_mul_star`, `Gam_subset_SS`, `Gam_le_Wsub`, `Wsub_le_ker`, `evenConn_iff_gen`, `evenConn_iff_eq_ker`, `Tl_oneY_eq`, `Tl_chiE_eq`, `Tl_matrix`. Already CI-verified in the corpus and reused: `EdgeCount.leftAct` (shell invariance under left unit multiplication), `cosMap` bijection / `card_cos_eq` (factor 24 = 2 x 12, fibre bijection Gam x NEnd ≅ NCos), `Tn_matrix`, `Tmat_symm`, `Tl_symm`, `EDc10.unit_stabilizer_iff` (uniform stabiliser ±1), `EDc6.orth_iff_fibre_sums`. Items formerly listed as remaining and now done: (i), (ii) (as eigenvalue identities, not as a reduction), (iii).\nRemaining finite-algebra items still NOT done: (i) Lemma 4.1(a)–(c) and Lemma 4.2 (group-theoretic EvenConn reformulation); (ii) Tl chiE = ε(ℓ+1) chiE and the orthogonality bookkeeping of §3 steps 1–3 as a conditional theorem "if a statement SpecGap(ℓ) about all eigenvalues of Tl other than the exceptional ones holds then RPEigenAt" (this is a reformulation, not a proof, and must not be stated as closing anything); (iii) Step 7 counting identity Σ over classes = m/2 (needs the free action of Γ on PGL₂, available).
What cannot be done in Lean now and will not be axiomatised: Theorem 1.6 (Deligne), End(E₀) = Hur over F̄₂ with faithfulness, the Weil pairing on E₀[p] for general p, E[p] structure, degree = norm.

## 6. Obligations list (specific, with owner of the check)

| # | Obligation | Status |
|---|---|---|
| R1 | Theorem 1.6 statement as published in JNT 286 matches v5 arXiv; printed page | NOT checked (page numbers unavailable) |
| R2 | Any hidden p ≠ 2 assumption | statements of Thm 2.3.8, 4.17, 4.18 checked: none printed; proofs of Thms 3.7, 3.8, 4.6, Lemmas 4.14/4.15 NOT read |
| R3 | X1/X2/X3/X5 primary theorem numbers (Silverman AEC, Deuring/Waterhouse/Voight) | NOT read; cited generically only |
| R4 | Step 8 Weil pairing: AEC III.8.2 as quoted by CL | quoted from CL's text, AEC not read |
| R5 | Exponent in the eigenvalue bound | RESOLVED: base 4√ℓ, exponent −2(d−k)k′+1 (LaTeX alttext of v5 HTML) |
| R6 | Specialist review of Steps 4–8 | not done |
| R7 | Compile status | EDc11 recompiled in the cloud (standard axioms) and CI-verified earlier; EDd4, EDd5 cloud-compiled; DeuringSkolemNoether, WeilBridge, EDc7 not re-run this session |
| R8 | arXiv PDF / JNT printed pages | PDF has 45 pages (fetched, 923 652 bytes); text extraction was NOT performed (loading a PDF parser into the page was refused by the session's permission classifier and I did not work around it); JNT pagination 131–184 is only the page range from the arXiv listing |

---

# §7. R3/R4 discharge (v7 final): classical bridge lemmas, with source status

Four classes are kept apart throughout: [EXT] external theorem (cited, statement not re-derived), [DED] original deduction from [EXT], [LEAN] kernel-verified declaration (CI run 46299959650), [OPEN] unresolved.

## 7.0 What was actually read
Read (Goren–Love, arXiv:2410.06123, HTML, section 3.2.7 "The Deuring correspondence" and neighbouring text; theorem numbers NOT recorded): deg is a quadratic form on Hom(E1,E2); for p = 2, 3 there is a single supersingular j-invariant, j = 0; End(E1) is a maximal order O in B_{p,inf}; Hom(E1,Ei) is a right O-module isomorphic to an ideal; the number of edges j1 -> ji in G(p,l) is the number of representations of l by the norm form of Ii (scaled) divided by #O_i^x; Brandt matrix B(l) = adjacency matrix. Not read: Silverman AEC, Waterhouse 1969, Deuring 1941, Pizer 1990 (not freely accessible here; nothing below is cited from them as read). Silverman's Weil-pairing degree law is used on the strength of Codogni-Lido's citation of it (AEC III.8.2), not on my own reading. CL printed pages: only the range 131-184 is confirmed; the page of Theorem 1.6 / 2.3.8 is not inspected. CL Theorems 3.7, 3.8, 4.6 and Lemmas 4.14/4.15 not read.

## 7.1 Classical inputs used (all [EXT])
E1. Supersingular curves over k = F2-bar: one isomorphism class, E: y^2+y=x^3 (j = 0) [survey, p=2,3 statement].
E2. End(E) is a free Z-module of rank 4 and an order in the definite quaternion algebra End^0(E) = B_{2,inf}; deg is the quadratic form with alpha^2 - t alpha + deg(alpha) = 0, alpha + dual = t, alpha*dual = deg [survey; standard].
E3. The Hurwitz order is a maximal order of B = (-1,-1)_Q, which is ramified exactly at 2 and inf, so B = B_{2,inf}.
E4. Quotient-isogeny factorization: an isogeny vanishing on the kernel of a separable isogeny factors through it.
E5. Weil pairing: alternating, bilinear, nondegenerate on E[p] (p odd), e_p(alpha P, alpha Q) = e_p(P,Q)^{deg alpha}.
E6. #Aut(E) = 24 for p = 2 (survey: division by #O_i^x with O = Hurwitz; also decided in Lean for the explicit parameters, DeuringAut over F4).

## 7.2 Bridge lemmas [DED] (checked line by line; they follow the sketch the user supplied, with the gaps below closed)
Lemma A (faithfulness). A unital ring map iota: O -> End(E) is injective: iota(a) = 0 gives [N(a)] = iota(conj a) iota(a) = 0, but [n] has degree n^2 > 0. [Correct as stated. Needs only that iota is unital and Z-linear.]
Lemma B (surjectivity). iota(O) is an order in End^0(E) (dimension 4 = 4), O is maximal, End(E) is an order containing iota(O); hence iota(O) = End(E). [Correct; uses E2, E3 only.]
Lemma C (degree = norm; duals). For a not scalar, alpha = iota(a) is not scalar, 1 and alpha are Q-independent, and subtracting the two characteristic equations gives t = Tr(a), deg = N(a). Scalars: deg[n] = n^2. Dual = [Tr] - alpha = iota(conj a). [Correct.]
Lemma D (reduction mod p, p odd). The restriction map End(E) -> End(E[p]) = M2(F_p) has kernel p End(E): [p] is separable, E4 gives alpha = beta [p]. So End(E)/p injects into M2(F_p); both have F_p-dimension 4, so O/pO = M2(F_p). [Correct. This replaces my earlier Tate-module/maximal-order argument for X3 with a shorter one using only E2, E4.]
Lemma W (determinant). Writing A_alpha for the matrix of alpha on a basis P,Q of E[p], E5 plus alternation give e(alpha P, alpha Q) = e(P,Q)^{det A}, so det A = deg alpha mod p = N(a) mod p. Hence chi(A g) = (l/p) chi(g) for N(a) = l. [Correct given E5.]
Lemma K (shell count and the factor 24, kernel argument). For an odd prime l, S_l = {a in O : N(a) = l}. Deg l is odd so iota(a) is separable and ker iota(a) is a subgroup of order l in E[l] = (Z/l)^2, i.e. one of l+1 cyclic subgroups. Conversely every such C gives E/C supersingular, so E/C is isomorphic to E (E1), so some endomorphism has kernel C. Endomorphisms with kernel C are u o pi_C with u: E/C -> E an isomorphism, a torsor under Aut(E), 24 elements; left multiplication by units acts simply transitively on them. So U\S_l = P^1(F_l) and |S_l| = 24(l+1). [Correct. It agrees with the Lean theorem |Hn l| = 24(l+1) and gives it geometric meaning. Note it counts kernels, i.e. edges of the quotient graph, so the CL multiplicity bookkeeping m_ij/2 from §2 of v7 is the same count seen on level structures; it does not replace the Step-by-Step vertex bijection Gamma\PGL2(F_p), which is still needed to identify the CL vertex set (E, level structure) with Yp.]

## 7.3 Audit notes on the user-supplied derivation
(a) It presupposes a unital ring map iota: O -> End(E). That map is the one genuinely constructive step. Two routes: (i) explicit: send i, j to automorphisms of order 4 in Aut(E) = SL2(F3) with square [-1] (Q8 inside the 24 automorphisms), where relations ij = -ji must be checked on the curve; the Lean object hurAct (Worker B's files) only acts on finite point groups and its faithfulness is NOT proved; (ii) abstract: by E2, E3 End(E) is a maximal order of B_{2,inf}, and the Hurwitz order has class number one, so every maximal order of B_{2,inf} is conjugate to Hurwitz (Eichler). Route (ii) needs the class-number-one statement [EXT, not read]. Either way Lemma A/B then fix everything else. Status: [OPEN] pending one of them.
(b) The survey says E: y^2+y=x^3 is the supersingular curve and h = 1 for p = 2 indirectly via the unique j; the explicit equation is not stated in the passages I read.
(c) The shell formula (1/24) sum over S_l is the Lean Tl (EdgeCount.Tn_matrix + EDd5.Tl_matrix, [LEAN]); that Tl is symmetric is Tmat_symm [LEAN].
(d) The quoted Weil-pairing law E5 and E4 are textbook but not read by me in primary source.

## 7.4 Status after R3/R4
R3 (X1, X2, X5): X1 from the survey; X5 as Lemma K; X2 reduced to the single [OPEN] item iota (7.3a). R4 (X3, Weil pairing): Lemma D and Lemma W are proved from E2, E4, E5. The remaining open classical items: construction of iota (or class number one), the CL vertex-set identification Step 1 (E, phi) <-> Gamma\PGL2(F_p) (uses Lemma D to get the matrix action and Lemma K for edges), and CL Theorem 2.3.8 as published (T1). RPEigenAt, RPEigen, FullLevelBound remain OPEN in Lean; Euler 1747 remains CONDITIONAL.

---

# §8. Class-number-one route to the ring isomorphism, and vertex identification (replaces the open item 7.3a)

## 8.1 Class number one is already kernel-verified [LEAN]
Euclidean division in the Hurwitz order: Section71b.hur_div_approx (N(a - q b) < N(b)), Section71d.hurwitz_euclid, Section73a.hurwitz_euclid_right (right-sided, with Hurwitz coordinates), and Stage73d: a nonzero right ideal of H is gH for a minimum-norm g (ledger lines 30, 32, 35, 38; standard axioms, no sorry, CI runs #12/#15/#19/#25 of the earlier stage workflow). The pasted hand proof (min(A,B) <= 1/2 since t^2 + (1/2 - t)^2 <= 1/4 on [0,1/2]; minimal-norm element of an integral right ideal; r = x - aq has N(r) <= N(a)/2) was checked and matches those declarations. Not re-verified here: the Stage73d statement is about integral right ideals with Hurwitz coordinates; the extension to fractional ideals is by clearing denominators (hand argument, not in Lean).

## 8.2 Ring isomorphism O = Hurwitz -> End(E) [DED from EXT]
Inputs [EXT, not read in primary form]: (i) End(E) is a MAXIMAL order in End^0(E) = B_{2,inf} (Deuring; stated in the Goren-Love survey, sec 3.2.7, which I read) and B_{2,inf} = (-1,-1)_Q; (ii) for maximal orders O, O' of B there is a right O-ideal I (the connecting ideal) with left order O' and right order O (local conjugacy of maximal orders; textbook, Voight/Vigneras, not read). Then class number one (8.1) gives I = bO, so O' = b O b^-1 (computation: x b O <= bO iff b^-1 x b in O). Hence a ring isomorphism iota: O -> End(E), a |-> b a b^-1, which is unital; Lemmas A, C, D, W, K of §7 now apply to it with no further input. Note this route uses maximality of End(E) (Deuring), whereas Lemma B of §7 used only maximality of O plus a given ring map; the two routes are alternatives, this one removes the need for the Q8-in-Aut(E) construction. Aut(E) = iota(O^x), #Aut = 24 since #O^x = 24 (norm-one Hurwitz quaternions: 8 + 16; Lean: |Hn 1| = 24). Status of the former [OPEN] item (7.3a): closed, conditional on (i), (ii).

## 8.3 Vertex bijection Psi: Gamma\PGL2(F_p) -> {(E, [phi])} [DED]
Fix phi_0: F_p^2 -> E[p]; every level structure is phi_0 g, g in GL2(F_p); scalar level structure = class mod scalars (central, so left/right immaterial); u in Aut(E): u phi_g = phi_0 (A_u g), A_u = phi_0^-1 u phi_0. Psi(Gamma g) = [E, phi_0 g], Gamma = image of Aut(E) in PGL2 (12 elements). Well defined (replace g by A_u g); injective (an isomorphism of scalar-level structures is some u in Aut(E) with u phi_g = phi_{g'} h, so g' in Gamma g in PGL2); surjective (E1: only one supersingular curve; every level structure is some phi_0 g). Relation to the Lean rho: by Lemma D, geometric and Lean (rhoT) reductions O -> M2(F_p) are two isomorphisms O/pO -> M2(F_p), so differ by an inner automorphism c (Skolem-Noether; Lean has DeuringSkolemNoether.exists_conj_two); g -> c^-1 g maps Gamma_geom\PGL2 onto Gamma\PGL2 and commutes with left multiplication by rho(a). Level sets of chi change only by the constant chi(det c). CAVEAT [OPEN until CL Def 1.3 re-read in the PDF]: this assumes CL's scalar-level equivalence is phi ~ phi h with h scalar and that edges transport the structure by phi' = alpha o phi (alpha induces an isomorphism on E[p] because p does not divide l).

## 8.4 Edge count and exact intertwining PA = TP [DED]
CL edge set: degree-l morphisms modulo Aut of the target with level structure, and Aut(E', [phi']) = ker(Aut -> PGL2) = {+-1} (Lean EDc10). For fixed source (E, phi_g) and cyclic C of order l in E[l], the morphisms with kernel C are u o pi_C (u in Iso(E/C, E), 24 of them); their images in PGL2 are Gamma rho(alpha_C) g, one vertex w_C independent of the choice; modulo +-1 and over all targets the pairs (C, vertex) give exactly one edge per C. Hence (A_l F)(Psi(Gamma g)) = sum over the l+1 cyclic C of F(Psi(Gamma rho(alpha_C) g)) = (1/24) sum_{a in S_l} F(Psi(Gamma rho(a) g)) since each C has 24 generators. Consistency with the CL multiplicity m_ij/2 (§2 of v7): sum over gamma in Gamma of #{x: rho(x) g_i = gamma g_j} = 12 m_ij, divided by 24 gives m_ij/2. So with P(F) = F o Psi: P A_l = T_l P (exact transport of eigenfunctions; T_l = Lean Tl, symmetric by Tmat_symm [LEAN]; the convention incoming/outgoing is immaterial for a symmetric matrix, CL Prop 2.2.2).

## 8.5 Exceptional eigenspaces [LEAN + DED]
T_l 1 = (l+1) 1 and T_l chi = eps (l+1) chi, eps = (l/p): Lean Tl_oneY_eq, Tl_chiE_eq (EDd5), Tl_one_eig, Tl_chi_eig; these hold for the stated Lean sign conventions (sg l) and are not re-derived here. For eps = +1 two components, eigenvalue l+1 of multiplicity 2, for eps = -1 one bipartite component with +-(l+1) simple: this needs CL connectivity (Cor 2.3.9) and parity (EvenConn, EDd4/EDd5 give the group-theoretic equivalence, EvenConn itself NOT proved in Lean). Then {1, chi}-orthogonality is exactly the kernel of the Weil-invariant pushforward (v7 §2 Steps 7-8), so CL Thm 2.3.8 gives |mu| < 2 sqrt(l) <= 2 sqrt(l).

## 8.6 Remaining obligations (classical Route B)
(R-a) CL Def 1.3 / Def 1.5 / Thm 2.3.8 against the actual PDF (PDF page and JNT page numbers; the pasted pointer to the Torvergata copy is a candidate, not inspected; the CL proofs of Thms 3.7, 3.8, 4.6 not read). (R-b) EXT inputs (i), (ii) of 8.2 and E4, E5 of §7 from primary texts (Silverman, Waterhouse, Voight) not read. (R-c) 8.3 caveat on CL's scalar-level conventions. (R-d) fractional-ideal clearing in 8.1. None of these is a Lean obligation; Lean: RPEigenAt, RPEigen, FullLevelBound OPEN; Euler 1747 CONDITIONAL.

---

# §9. Re-read of Codogni-Lido (arXiv:2308.13913v5 HTML), determinant without the Weil degree law, and Theorem 1.6 suffices

## 9.1 Statements re-read directly this session (arXiv HTML; PDF/JNT page numbers still NOT inspected)
- Def 1.1: level H structure = isomorphism phi: (Z/N)^2 -> E[N] up to phi = phi' o h, h in H. Matches the scalar-level convention assumed in §8.3 (obligation R-c closed for this convention).
- Remark 1.2: u in Aut(E) gives (E,phi) ~ (E,u o phi); u is an automorphism of (E,phi) iff phi^-1 u phi in H. For H = scalars: Aut(E,phi) = ker(Aut(E) -> PGL2) = {+-1}, as used in §8.4.
- Def 1.3: p, l distinct primes not dividing N; no restriction on the characteristic p other than p != l, p not dividing N (p = 2 allowed with N = our odd prime). Text immediately after Def 1.3: taking kernels gives a bijection between cyclic subgroups of order l of E_i[l] and the edges out of (E_i,phi_i), "since edges correspond to isogenies up to postcomposition by automorphisms"; exactly l+1 edges out of each vertex. (This is stated in the remark following the definition, not inside the definition itself.) Also: for every component G_i the vector v_i (sum of its vertices) satisfies A^t v_i = (l+1) v_i. Also stated: A is not symmetric when some (E,phi) has automorphisms not induced by +-1; for H = scalars there are none, so A is symmetric (consistent with Tmat_symm).
- Def 1.5: Weil invariant w(phi) = w(phi(e1), phi(e2)) in R_H (primitive N-th roots of unity modulo det H); w(v2) = w(v1)^l along a degree-l isogeny (cited from Silverman III.8.2, not read by me); G_i = w^-1(C_i) for the orbits C_i of l on R_H.
- Theorem 1.6 (any H): each G_i is connected (n components); A_i diagonalizable; with k = order of l in (Z/N)^x / det H and k' least with l^{k'} Id in H, (l+1) zeta is a simple eigenvalue of A_i for each k-th root of unity zeta; the other eigenvalues have angle in (pi/k')Z and absolute value < 2 sqrt(l) - (4 sqrt(l))^(-2(d-k)k'+1), d = number of vertices of G_i. Exponent and base resolved from the source text (base 4 sqrt(l), exponent -2(d-k)k'+1).
- Remark 1.7: the Weil invariant gives a k-multipartition of G_i, producing the eigenvalues (l+1) zeta.

## 9.2 The determinant identity without the Weil degree law [DED]
Let rho_geom: O/pO -> M2(F_p) be the isomorphism of Lemma D. Claim det rho_geom(a) = N(a) mod p. If rho_geom(a) is not scalar, its minimal polynomial has degree 2 and equals its characteristic polynomial; reducing a^2 - Tr(a) a + N(a) = 0 mod p gives a monic quadratic annihilator, hence equal to x^2 - tr x + det, so det = N(a) mod p. If rho_geom(a) = c I, then a = c + p b in O/pO-lifts, N(a) = c^2 + p c Tr(b) + p^2 N(b) = c^2 mod p = det(cI). (The pasted argument is correct; the scalar case needs this one-line lifting remark because reduced norm on O/pO is only defined through lifts.) Consequence: with e_0 = w(phi_0), bilinearity, alternation and nondegeneracy of the Weil pairing alone give w(phi_0 g) = e_0^{det g}; hence w(Psi(Gamma g)) = e_0^{det g} mod squares, well defined because det of a unit is N(u) = 1. So the fibres of w are the level sets of chi o det, and w(alpha_C phi_g) = w(phi_g)^{N(a)} follows without the degree law (E5 is reduced to the basic properties of the pairing; the degree law is used only inside CL's own statement, Def 1.5).

## 9.3 RPEigenAt from Theorem 1.6 alone [DED from EXT]
Setting: N = p (odd, p = 3 mod 4, p > 3), characteristic 2, H = scalars, ell prime = 3 mod 4, ell != p. Then det H = squares, R_H has two elements, ell acts trivially iff (ell/p) = +1. Case (ell/p) = +1: n = 2 components G_+, G_- = chi-level sets, k = 1; case -1: n = 1, k = 2. In both cases k' = 1. Let f be nonzero with <1,f> = <chi,f> = 0, T_ell f = mu f, mu real (Lean: Tl = symmetric Tmat; vertex pullback P intertwines, §8.4). On each component, f|G_i is an eigenvector of A_i with eigenvalue mu if nonzero. If mu were exceptional, (l+1) zeta with zeta a k-th root of unity, then by simplicity f|G_i would be a multiple of the unique eigenvector: for k = 1 it is 1_{G_i}, orthogonal to f since f is orthogonal to 1 +- chi; for k = 2 the exceptional eigenvectors for +-(l+1) are 1 and chi (Lean Tl_oneY_eq, Tl_chiE_eq), orthogonal to f. So f|G_i = 0, a contradiction for the component(s) where f is nonzero. Hence mu is non-exceptional on each component where f lives, and Theorem 1.6 gives |mu| < 2 sqrt(l) - (4 sqrt(l))^(-2(d-k)+1) < 2 sqrt(l), which is RPEigenAt (strictly stronger). CL Theorem 2.3.8 / Cor 2.3.9 and EvenConn are not needed separately: connectivity of each G_i is part of Theorem 1.6, and EvenConn (W = ker chi) is equivalent to connectivity of the chi-level-set graphs (EDd4/EDd5, [LEAN]).

## 9.4 Revised register (classical Route B)
Closed or reduced: CL definitions (read, §9.1); CL statement of Thm 1.6 incl. exponent; use of Thm 2.3.8 (no longer needed; T1 is now CL Thm 1.6 as published); Weil degree law (not needed beyond CL Def 1.5); EvenConn classically (Thm 1.6 connectivity). Still EXT and not read in primary source: Deuring maximality of End(E), connecting-ideal fact, factorization through separable isogeny (Silverman III.4.11), basic Weil pairing properties (III.8.1), unique supersingular curve in char 2 (survey statement read). Not done: PDF page of Thm 1.6 / JNT pagination (only range 131-184 known); proof-level audit of Thm 1.6 itself (separate task per instruction); exact Lean interface audit (statement-level check that the Lean RPEigenAt hypotheses are exactly those used in 9.3: p = 3 mod 4, p > 3, ell prime = 3 mod 4, Odd ell, p not dividing ell, f in EY nonzero, orthogonality, mu real). RPEigenAt, RPEigen, FullLevelBound OPEN in Lean; Euler 1747 CONDITIONAL.

## 9.5 Lean interface audit (statement level) [checked by reading ED/EDc8.lean]
RPEigenAt p h2 xs ys hxy := for every prime l with l % 4 = 3 and Adm p l, every real mu and every nonzero f in EY with <oneY,f> = 0, <chiE,f> = 0 and Tl l f = mu f: |mu| <= 2 sqrt l. The classical argument of 9.3 uses only: p odd prime (h2: 2 != 0 in ZMod p), l prime with p not dividing l and l odd (Adm), f orthogonal to oneY and chiE, mu real. The hypotheses l % 4 = 3 (and p % 4 = 3, p > 3 where imposed elsewhere in the chain) are not needed by the classical proof, so the classical statement is at least as strong. The choice of (xs, ys) is immaterial by the Skolem-Noether step of 8.3 (Lean counterpart: EDc8.rpeigenAt_transport). Not audited here: the identification of the Lean vertex space Yp/EY inner product with the unweighted l^2(V) of CL (uniform weights: |Gamma| = 12 on every vertex, so the standard inner product agrees up to a constant), and the definition of Adm beyond its use above.
