# Book VI — G6 Crystal / resonant-network programme: Phase 1 source audit (report only)
DRAFT for independent review. No Lean module written, no commit/push/publication, Euler untouched. The demonstrator (Phase 6) is NOT built: you asked for this audit first.

## 0. Bottom line
1. **None of the nine sources contains a coupled-resonator network, a Hamiltonian, a spectrum of an N×N matrix, a qubit network or a Green's-function coupling.** What the Lean files prove is arithmetic and real-number inequalities about closed-form expressions, plus Pauli identities and a no-cloning inner-product lemma.
2. The "G6 Crystal" is, in the sources, a **15 km hexagonal tower** (an architectural form) derived from the dm³ constants. "Chambers" in the sources are **layers of the Earth–ionosphere Schumann cavity** (D, F, plasmasphere), not fabricated cavities. Generalising to programmable N-chamber networks is therefore a **new hypothesis**, not an extension of anything proved.
3. The Schumann-coupling claim attached to the G6 Crystal was **withdrawn by the author on 2026-09-11** (units, wrong mode, back-fitted constant, no cavity on the Moon). The sources are unusually candid; I rely on those retractions.
4. The CatGT DNLS file (previous turn) is the only nonlinear-lattice dynamics in the corpus. It is a deterministic chain with a *defined* critical radius; connecting it to the chamber model is new work.

## 1. Sources read (Desktop--geometry copies; a second copy in pablogrossi--geometry differs for G6Crystal, QubitAlgebra, ch-schumann-dual, g6-crystal.html, wp54, and was not diffed)
| Source | bytes / sha256[:12] | Read |
|---|---|---|
| Orthogenesis/Architecture/G6Crystal.lean | 29173 / 183ebd7b95f4 | in full |
| Orthogenesis/Resonance/TripleChamber.lean | 9758 / 81f81c334674 | in full |
| Orthogenesis/Resonance/ResonanceModes.lean | 5051 / 901da7d23052 | in full |
| Orthogenesis/Quantum/QubitAlgebra.lean | 4881 / cd137ed84bf0 | in full |
| Orthogenesis/Crystal/CrystallineReturn.lean | 4863 / a36b2313319f | in full |
| g6-crystal.js | 9519 / cb3f350494c0 | in full: a canvas **chapter navigator** (28 nodes coloured by operator C/K/F/U/G); contains no physics |
| book6/g6-crystal.html | 48431 / db9d66ff74b1 | visible text ~12k of 18.6k chars (first two-thirds, incl. the correction note and corrected-Lean section) |
| ch-schumann-dual.html | 43524 / 20a48e537735 | visible text ~13.5k of 24.1k chars (through §7 correction) |
| book6/wp54-quantum-weave.html | 80470 / 2f44778b3063 | **partial**: title, §1–§4 and a keyword scan of 46k chars of text; not read in full |
Not read: AXLE `MultiChamber.lean`, `Examples.lean`, dual-cavity package (cited as "never built"), `ZeoliteCommutation.lean`, Orthogenesis/Tribonacci, wp-pages other than 54.

## 2. Axiom receipts (tools/verify-audit)
G6Crystal (2026-11-14, 34 entries), TripleChamber (2026-09-27, 11), ResonanceModes (2026-09-25, 16), CrystallineReturn (2026-09-25, 30): in every line I could scan, axioms are propext / Classical.choice / Quot.sound only (no `sorryAx`, no `Lean.ofReduceBool`). **QubitAlgebra: no receipt file found**; its header says it was built 2026-11-09 and edited afterwards, "not re-run since". I did not check that receipts correspond to the current file hashes, and did not recompile anything.

## 3. What each file establishes (mathematical content only)
**G6Crystal.lean.** Definitions: T*=2π, μ_max=−2, τ=2, ε₀=1/3 (a hard-coded constant), g6_cycles=33, height 33000 cubits, base 500, 6 layers, cubit 0.4572 m. Theorems: positivity facts; τ=|μ_max|; 66=33·2; height 15087.6 m; hexagon isoperimetric ratio √3/24 > 1/16 (and >15% better); planetary scaling arithmetic (g_Earth/g_Moon etc.); payload ratio 15; hex colony counts (7, 19, 26 by `decide`). **Open discrepancy recorded by the author:** the formula ε₀(H)=|μ_max|/(2(1+H)) gives 1/3 only for Hessian bound H=2, while the docstring said H=1 (→1/2); `epsilon0_of_eq_third_iff` proves the equivalence; whether the toy model has H=2 is unsettled. §4 (Schumann) deleted; two vacuous `True` theorems deleted. Nothing about modes, damping, coupling or dynamics.
**TripleChamber.lean.** Defines λ_triple(A,γ,κ)=A/(1+γκ)² (an *assumed* formula, no derivation), κ₁₂=ε₀, κ₂₃=ε₀². Proved: the published T1 (strict antitone on ℝ) is **false** and the corrected statement holds on κ≥0; T3 (λ₀−κA<λ₀, pure arithmetic, header concedes the eigenvalue reading is "the reader's assumption"); T5 (ω₀√(1−κδ)<ω₀<ω₀√(1+κδ) for κδ<1, a consequence of an assumed mode-splitting form); T6 (identity λ(·,·,0)=A); T7–T8 (Bessel-zero ratio 7.016/3.832 lies in (1.8,1.9), and is **below** 1.83928, hence ≠ tribonacci η); T9 κ₂₃=κ₁₂². **No theorem about the triple-chamber determinant, its roots, or any matrix.** Its own OPEN list: κ₁₂=ε₀ is a definition, the plasmapause-as-Whitney-A₁-fold claim has no statement.
**ResonanceModes.lean.** c/(2πR) ∈ (7.47,7.50) Hz and (c/2πR)√2 ∈ (10.5,10.7) Hz for a *lossless* sphere (observed 7.83 Hz is ~26% off the ideal value); Chladni modes sin(nπx)sin(mπy): (1,1) has no interior nodal line, (2,2) has the cross, (1,2) and (2,1) are degenerate but give different patterns; sphere ratio √3 ≠ square ratio √(5/2). Membrane modes only (not free-edge plates); no coupling.
**CrystallineReturn.lean.** n-bonacci rows by `decide`; root brackets for xⁿ−…−1; hexagon has least squared perimeter among the three regular tilings; |D₆|=12; the printed Monster order factorisation; the two moonshine sums. Number theory, nothing about resonance.
**QubitAlgebra.lean.** Pauli X,Y,Z squares and products, XZ anticommutation, (X+Z)X(X+Z)=2Z, c=c²⇒c∈{0,1}, and an abstract no-cloning lemma over inner-product spaces with a hypothesised pairing. **Not claimed in the file:** unitarity of the matrices, Bloch sphere, any tensor-product construction, any dynamics.
**ch-schumann-dual.html (preprint, 23 Jun 2026).** Models the ionosphere as stacked cavities with dual-cavity splitting ω±=ω_n√(1±κ·ε(n)), ε(n)=(h₂−h₁)/(a+h₁)/√(n(n+1)), κ=ε₀. The author's own table: the lower-branch correction (−0.5% to −0.7%) leaves residuals up to 2.7% against measurements at n=5; triple-cavity (Eq. 5, a 3×3 determinant with off-diagonals −κω_iω_j, ω₂ unspecified) and **Claim 5.1** (ω₊/ω₋→φ_{n+1}) are conjectures "numerically supported", not proved, and **ω₂ is not specified, so the claim is not checkable as stated**. The 7.016/3.832≈η coincidence and "shifts exactly to η" were corrected by the author on 2026-09-26 (ratio ≠ η; the shift is a fit). The Lean for the dual-cavity package is stated as never built.
**wp54 (Quantum Weave Topology).** Berry phase gauge invariance, holonomy, Ambrose–Singer (labelled [Verified], textbook); Theorem 2 (gate/fold non-commutation under curvature) labelled [Model]; "philosophical reading" labelled Lens. It is exposition of standard differential geometry plus the dm³ gate/fold language; I saw no Hamiltonian network or computation claim in the portion read.
**g6-crystal.html.** Separates two works sharing the name (a deposited tower, DOI 10.5281/zenodo.19162012, and an open conjecture χ(H*(X⁶))=33 with no deposit), states the Schumann withdrawal and lists 20 facts / 3 open obligations at a past state (the Lean file now differs).

## 4. Evidence classes for the proposed programme
| Claim | Status |
|---|---|
| dm³ constants, tower dimensions, hexagon isoperimetry, colony counts | **Proved in Lean** (arithmetic; axiom receipts standard) |
| Coupled-oscillator network ẍ+2Γẋ+Ω²x=Kx+F: spectrum, stability, modes | **Established mathematics/physics**, not in the corpus |
| Single-excitation sector of a passive bosonic network is the classical coupled-mode matrix; Gaussian input stays Gaussian | **Established** (to be cited with sources) — not in the corpus |
| DNLS as mean-field limit of Bose–Hubbard | **Established physics** — not in the corpus; CatGT `DNLSChain` is a deterministic chain with a defined r*, not derived from it |
| Green's-function field-mediated coupling needs coherent coupling + collective dissipation (master equation), not just a non-Hermitian H_eff | **Established** (your correction accepted) |
| G6 Crystal tower as a resonant node; chambers as programmable fabricated cavities | **Hypothesis, no support in the corpus** |
| Schumann coupling of the tower | **Withdrawn by the author** |
| n-bonacci splitting law (Claim 5.1) | **Conjecture, unverified and under-specified** |
| Computation distributed over atmospheric/EM modes | **Hypothesis**; Schumann coherence, bandwidth and power are not established |

## 5. Your three qualifications — accepted
(a) Non-normal dynamics from unequal damping does not by itself imply transient amplification (non-normality is necessary, not sufficient). (b) The static-instability ceiling needs reciprocal coupling with a symmetric stiffness matrix; non-reciprocal or active networks have no such universal ceiling. (c) Green's-function coupling gives coherent exchange *and* collective decay; a complete description is a Lindblad-type master equation (or input–output theory), not a non-Hermitian effective Hamiltonian alone.

## 6. What the demonstrator can and cannot claim (plan, not run)
Can: classical N-chamber coupled-mode and graph-DNLS simulation (Phase 6) with exact linear spectra, non-normality and transient-growth diagnostics, energy accounting, Gramian-based controllability/observability, noise-driven covariance and the existing Gaussian-supremum bounds; Bose–Hubbard small-N exact diagonalisation to compare with mean-field DNLS; delay-differential coupling.
Cannot: validate anything about the G6 tower, Schumann cavities or atmospheric computation; no claim of quantum advantage; no Gaussian chaining on non-Gaussian quantum observables.
Proposed order: (1) classical linear network + noise, (2) graph-DNLS with CatGT chain as the 1D special case (check self-trapping threshold against `criticalRadiusNorm`), (3) small Bose–Hubbard, (4) delayed/Green's-function coupling with a toy free-space dipole model, (5) Claim 5.1 test once ω₂ is specified. Each output labelled simulated.
Decisions needed: specify ω₂ (and ω₃/ω₁) for Claim 5.1; confirm which geometry copy is canonical; supply AXLE MultiChamber.lean / ZeoliteCommutation.lean if they should be audited; say whether the demonstrator may be built now.
