# G6 Crystal Phase 2 — Multi-Chamber Spectral Architecture
Report-only. No Lean modules, commits, pushes, expenditure or publication. Euler1747 untouched. Zeolite repairs on HOLD.
Scripts/output: /home/claude/phase2/phase2.py, phase2_out.txt (all numbers below come from that run).

## 1. Source audit
| File | What it actually proves | Imports | Receipt |
|---|---|---|---|
| AXLE/MultiChamber.lean (6054 B) | `perturbation_term := fun _ => 1` and `λ_coupled = λ_single − strength·1`. "Coupled eigenvalue decreases" is linear arithmetic on an imposed formula. No matrix, spectrum, min–max principle. Two further lemmas lean on Monotonicity.lean. | Mathlib, `«dm3-dual-cavity».Monotonicity` | none found; page says "never built" |
| AXLE/Examples.lean | Two numeric instances (Hypogeum, Schumann) of antitonicity from Monotonicity.lean | same | none |
| AXLE/Monotonicity.lean (9898 B) | `λ3D = π²Σ nᵢ²/Lκᵢ²`, antitone/strictAnti in κ, `f_schumann_monotone_in_κ`, `S_negative`. Real-analysis lemmas on an imposed dispersion formula; not read line-by-line beyond the declarations | Mathlib | none (never built) |
| geometry/Orthogenesis/Resonance/TripleChamber.lean | λ_triple = A/(1+γκ)². **Corrects its own published T1** (`published_T1_is_false`: strict antitonicity fails on ℝ, valid on κ ≥ 0). Splitting ω± = ω₀√(1±κδ) brackets ω₀. | Mathlib | 2026-09-27, standard axioms (11) |
| io/zeolite_operator_order/ZeoliteCommutation.lean (49 lines) | 3-site toy: K3 adjacency coupling vs pointwise cube. `gate_commutes`, `coupling_not_commute` (site 2: 2 vs 8, commutator −6), `gate_fold_not_commute` (one witness). A concrete algebraic fact: linear coupling does not commute with a pointwise nonlinearity (the DNLS structure). | Mathlib | each theorem on [propext, Classical.choice, Quot.sound]; kernel-verified 2026-07-18 online; not in a lakefile |

Conclusion: the AXLE multi-chamber layer formalises sign statements about hand-imposed formulas. Nothing in it derives a spectrum from a coupling matrix. ZeoliteCommutation is relevant only as an algebraic non-commutation example, not a physical result.

## 2. Two geometry copies
`Desktop/geometry` ≡ `Desktop--geometry` (same repo, HEAD 9252aa3, 2026-11-28, 50 dirty entries). `pablogrossi--geometry` HEAD a76ba0c (2026-11-20, 12 dirty). Neither HEAD exists in the other's object database, so the histories are not ancestor-related in what is available here. Of the nine audited files, five differ: G6Crystal.lean (Desktop copy adds `colony_depth2_cells`, commit dffe527f), QubitAlgebra.lean (Desktop: built clean 2026-11-09; other: UNTESTED), ch-schumann-dual.html (34 lines, 7c5bf8cb), g6-crystal.html (4), wp54 (2). TripleChamber, ResonanceModes, CrystallineReturn, g6-crystal.js identical. Desktop copy is later by date. **Not yet done:** comparison to the published GitHub commit — needs `git fetch`/`ls-remote` (alters remote-tracking refs, network). Nothing merged or modified. `geometry-probe` worktree has a broken gitdir path.

## 3. Claim 5.1 — recovered statement and test
Source: ch-schumann-dual.html §5, Eq. 5: tridiagonal 3×3 with diagonal ω_i², off-diagonals −κ12 ω1ω2, −κ23 ω2ω3, κ12 = 1/9, κ23 = 1/27 (page text: "ε₀/3, ε₀²/3"; TripleChamber.lean uses ε₀, ε₀² — **the two sources disagree by a factor 3**). Claim: ω₊(n)/ω₋(n) → φ_{n+1} as ω₃/ω₁ → φ_n. Self-labelled "to be formally proved", "numerically supported". **No derivation exists**; ω₂ is never given a value. Parametric form: R(ρ₂,ρ₃)=ω₊/ω₋ with ρ_i=ω_i/ω₁.

Findings (derived/simulated):
- With ρ₃=φ_n, R ≈ ρ₃ plus a 1–2% level-repulsion shift (e.g. ρ₃=1.618 → R = 1.643–1.651 for ρ₂ ∈ {1.2…1.5}; target φ₂→φ₃ is 1.839). Weak coupling means R≈ρ₃, not φ_{n+1}.
- R ranges continuously from ≈ρ₃ up to ≈10ρ₃ as ρ₂ is lowered (scan ρ₂∈[0.1,10]); by the intermediate value theorem any target in that range is hit for some ρ₂ (best |dev| ≤ 0.015, ρ₂ = 1.81, 1.03, 1.20, 1.65, 1.66 for n=1..5 — non-monotone). So the claim is only true if ρ₂(n) is fitted; as stated it is **vacuous without a law for ω₂**. Not asserted to be false for a specific ω₂ law, because none is given.
- Parametric statement worth keeping: Conjecture C(n): there is a physically motivated ω₂(n) such that R=φ_{n+1} when ρ₃=φ_n. Open; nothing here supports it. A cleaner alternative: take ρ₃=φ_{n+1} directly (then R≈φ_{n+1}(1+O(κ²)) with no new content).

## 4. Spectral recurrence (Objective 1)
- Verified: for tridiagonal D=Ω²−K, P_N(s)=(s−d_N)P_{N−1}−k_{N−1}²P_{N−2} (coefficient error 5e-13 vs numeric poly, N=6). This is a recurrence **in N for polynomials at fixed s**, not a recurrence of eigenvalues or frequency ratios.
- Fibonacci numbers appear as P_N(1) of d=0 chain only if k_{i,i+1}k_{i+1,i} = −1 (non-reciprocal / gain–loss coupling), not for a Hermitian chain. Hermitian uniform chain gives 2cos(jπ/(N+1)) (N=4: ±1.618, ±0.618: golden ratio appears from N=4 only as a trigonometric coincidence of 2cos(π/5)).
- n-bonacci polynomial xᵏ−xᵏ⁻¹−…−1 has complex roots for k≥3 (2,2,4,4 complex roots for k=3..6). So **it cannot be the characteristic polynomial of any real-symmetric (Jacobi) matrix**; only k=2 can. Statement is a derived fact (roots from numerical computation, matches the known Perron/Pisot structure).
- Inverse problem: *frequency ratios* φ_k ladder (real, distinct) are realisable. Lanczos recovers a Jacobi matrix with unit weights: N=3,4,6,8 spectral error ≤1.3e-15, but the couplings decay (min b: 0.575, 0.334, 0.081, 0.020), i.e. clustering toward τ=2 forces exponentially weak last couplings; that is the physical cost. For N=6, a 1% perturbation of spectral weights changes couplings by ≤0.3%. Realisation is mathematically possible, unique given weights; not evidence the physical atmosphere does it.
- Not examined: banded/hierarchical graph inverse problems beyond Jacobi (non-unique; open).

## 5. Demonstrators (Objective 2) — simulated
Classical resonators (ẍ+2γẋ+(Ω²−K)x=F, γ=0.01, k=0.1): max Re pole −0.01 in all cases (stable). Controllability/observability rank (drive site 0, observe last): chain full (N=2,3,4: 2N/2N; N=8: 14/16 — nearly degenerate modes), ring/complete/star rank-deficient from symmetry (N=4 ring 6/8; N=8 star 4/16 ctrl, 6/16 obs). Undamped N=4 energy ratio 1.0000000000. Peak transfer fraction falls with N (0.74, 0.65, 0.57, 0.35 for chain N=2,3,4,8).
Programmed couplings: Krawczyk k_j=½√(j(N−j)) gives equally spaced spectrum and |U_{N,1}|=1 to 1e-12 at t=π for N=3,4,6,10, versus uniform chain best 1.000, 0.996, 0.954, 0.896 over t≤60. That is a real, known programmable-coupling transformation (perfect state transfer); it applies to single-excitation/linear coupled-mode dynamics.
Graph DNLS (RK4): norm drift ≤7e-11, Hamiltonian drift ≤1e-9 at λ up to 8; time-averaged IPR rises with λ (N=4 chain 0.57→0.90: self-trapping), N=16 chain 0.24→0.89. Not yet checked against CatGT `criticalRadiusNorm` formula (pending).
Bose–Hubbard exact (dim 5–35, N=2–5, M=3–6): particle number conserved to 1e-14; mean-field DNLS (coherent start with |ψ0|²=M) differs from exact by up to 2.4 bosons in ⟨n0⟩ at small M — an observation of Fock-vs-coherent mismatch and finite-M effects, not a bug claim; mean-field is not a faithful model at these sizes. Information-transfer, damping and noise for the quantum case not simulated.
Not done: delayed/Green's-function coupling, noise robustness sweeps, measurement/control synthesis.

## 6. Physical architecture (Objective 3) — hypotheses only
Withdrawn Schumann coupling remains withdrawn: nothing above supports usable coherence, bandwidth or power in the Earth–ionosphere cavity (Q ~ 5–10, wavelength ~ 40,000 km). A distributed solar-powered resonant-node network with a chosen coupling matrix is a conventional coupled-resonator/RF mesh design problem; the supportable claim is that programmable couplings give controlled mode structure and transfer (§5), with EM space as a candidate classical communication medium, not an established quantum memory or processor. No power, range, or bandwidth budget was computed.

## 7. Evidence ledger
| Status | Item |
|---|---|
| Lean, standard axioms | TripleChamber.lean theorems incl. corrected T1′; ZeoliteCommutation (3 theorems); G6Crystal/ResonanceModes/CrystallineReturn receipts (Phase 1) |
| Lean written, unbuilt | AXLE MultiChamber, Examples, Monotonicity (no receipt) |
| Derived (this run, numerical + elementary) | tridiagonal recurrence; n-bonacci k≥3 not Jacobi-realisable; Lanczos realisation with decaying couplings; Claim 5.1 vacuous without ω₂ law |
| Simulated | classical network ranks/transfer; Krawczyk PST; DNLS conservation/IPR; BH vs MF |
| Hypothesis | n-bonacci ladder from stratified cavity; ω₂(n) law; EM-space architecture |
| Experimental | none |
| Negative/open | MultiChamber content-free; κ values differ (1/9,1/27 vs ε₀,ε₀²); Claim 5.1 unproved; published-commit comparison not done; BH information-transfer not simulated |

## Addendum (same GO, completing items listed as "not done")
Script/output: phase2/phase2b.py, phase2b_out.txt.
- **Published-commit comparison (read-only `git ls-remote`, no fetch, nothing modified):** origin/main = 9252aa379f2f… = HEAD of `Desktop/geometry` = `Desktop--geometry`. So the Desktop copy matches the published commit (it also has 50 uncommitted entries; none affect the nine audited files). `pablogrossi--geometry` HEAD a76ba0c37a75… is not the published tip; its stored origin/main ref (94d7dcb…) is stale. Whether a76ba0c is an ancestor of the published history was not checked (needs a fetch).
- **DNLS dimer threshold (simulated):** full transfer for λP/J ≤ 4.0, self-trapping (min n0/P = 0.61) at 4.1 → threshold λP/J = 4, consistent with the 4J/(λP) form of `criticalRadiusNorm`. Not a check of CatGT's definitions of a and P.
- **Robustness of programmed transfer (N=6, 200 trials):** 5% random coupling error → mean fidelity 0.979 (min 0.897); 5% detuning → 0.997; both → 0.975. 1% each → 0.999. Loss: amplitude factor e^{−γπ} = 0.97, 0.86, 0.53 for γ = 0.01, 0.05, 0.2.
- **Bose–Hubbard transfer, N=4 (exact):** all-M-bosons site 0 → site 4 at t=π with Krawczyk couplings: fidelity 1.000 at U=0 for M=1–3; with interaction it degrades (M=2: 0.974 at U=0.2, 0.499 at U=1; M=3: 0.923, 0.120). Best uniform chain over t≤30 is lower in every row with U>0 or M>1 (e.g. M=3 U=0.2: 0.717). The linear PST design is exact only for non-interacting transfer; interaction needs retuned couplings (not attempted).
- **Delay toy (heuristic, numerical root search, not a proof):** for x1''+2γx1'+ω²x1 = ±k x2(t−τ), γ=0.02, k=0.3, one coupled-mode branch crosses Re s>0 for some delays (e.g. τ=4 symmetric branch +0.073; τ≥0.5 antisymmetric branch +0.05…+0.10). Delay can destabilise a stable network; root search covers only a window of roots, so no stability map is claimed. No Green's-function/radiative model built.
- Still not done: noise sensitivity of the inverse (Lanczos) design beyond weights; hierarchical/banded inverse problems; solar-node power/range budget.
