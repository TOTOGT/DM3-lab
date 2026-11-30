# Book VI — Industrial Application Arc: real-structure zeolite track + general programme (ledger v2)
DRAFT for independent review. No commit, push, CI dispatch, purchase or publication. Euler untouched. No novelty, patentability or industrial-performance claim. Supersedes the synthetic parts of v1 (the v1 6-site ring is a mathematical test only).

## 0. Headline
1. Real structures for MFI, CHA, FAU, MOR were acquired and their composition and Si–O geometry checked (§1–2).
2. A methane–framework energy landscape was computed from the **published ZeoDiff force-field inputs** (§3).
3. **The dynamical results are NOT validated and must not be quoted as zeolite predictions** (§4). The pipeline is a working scaffold, not a result.
4. CatGT definitions were recovered verbatim from `io/CatGT/CatGT_Main.lean` (§6). They concern a **deterministic DNLS self-trapping model**; no rigorous link to the stochastic generator exists yet. "RR dispersal" was not found.
5. The general industrial programme (§7) is a literature-lead map at search-hit level, not a study of Talagrand or Gallager.

## 1. Acquisition and provenance
| Item | Route | Provenance / hash | Licence & caveats |
|---|---|---|---|
| MFI, CHA, FAU, MOR CIFs | `git clone` morazov/Zeolite_CIF_Parser @ `ff247206…` (10 Nov 2022) | MFI `ab7320e3…3032`; CHA `abe820a1…96a8`; FAU `b7b9606c…e277`; MOR `02414bab…d702` | CIF header: IZA-SC (Baerlocher & McCusker), **idealised**, atom coordinates and cell optimised with DLS76 assuming pure SiO2. Repo has **no licence file**. IZA terms (as you reported): research use ok, no resale/commercial packaging without written consent. I did not read the IZA terms myself. Keep CIFs out of any distributed product. |
| ZeoDiff_HTP | `git clone` @ `ea7e3d16…` (27 Apr 2026) | weights `22800559…aa46`; scaler `6952d99f…b3bf`; dataset xlsx `95b61988…8089`; Zeolites.rar `6eb93c07…4404`; force-field file `8e763b68…a970` | **No licence file** → treat as all rights reserved; cite, do not redistribute. |
| Zenodo 10.5281/zenodo.18858951 | fetch tool: robots-disallowed | not read | Please download in a browser if wanted; I did not bypass. |
| Erlebach et al. Zenodo 5827897 and npj Comput. Mater. 8, 174 (2022) | not accessed | — | pending |
Software safety: `ann_final_model.pth` and `scaler.pkl` were inspected **without loading** (pickle opcode scan). Globals seen: torch/numpy/sklearn only; no os/subprocess/builtins. I have **not executed** them. They need a pinned old stack (torch 1.7.1, sklearn 0.22.1). Executing is a separate decision.

## 2. Structure checks (computed)
Composition after applying the CIF symmetry operations: MFI Si96 O192; CHA (hexagonal setting) Si36 O72; FAU Si192 O384; MOR Si48 O96 — all SiO2. Shortest/longest of the four nearest O per Si: 1.608–1.612 Å in all four. Cells: MFI 20.090×19.738×13.142 Å (Pnma); CHA 13.675×13.675×14.767 Å, γ=120° (R-3m); FAU 24.345 Å cubic (Fd-3m); MOR 18.256×20.534×7.542 Å (Cmcm). Geometry type: **idealised (DLS76)**, not experimental, not NNP-optimised.

## 3. Force field and landscape
Parameters, verbatim from `force_field_mixing_rules.def`: O 53.2 K / 3.304 Å; Si 22.2 K / 2.31 Å (cited there to Bai, Tsapatsis, Siepmann, JPCC 2013); CH4 148.0 K / 3.73 Å (Martin et al. 2001); Lorentz–Berthelot; "shifted"; tail corrections "no". **Cutoff is not stated in the repository; 12 Å is my assumption.** Rigid host, united-atom methane, no charges, infinite dilution.
Energy grids were computed at 0.30 and 0.20 Å. Minimum grid energies at 0.20 Å: MFI −19.6, CHA −15.0, FAU −23.5, MOR −22.8 kJ/mol. **Unresolved discrepancy:** Newton refinement from grid minima reaches deeper values in CHA (about −19.7 to −21 kJ/mol) than the 0.20 Å grid minimum (−15.0), so the grid under-resolves narrow wells there. Barriers derived from the grid are therefore uncertain. I did not compare against published isosteric heats.

## 4. Dynamical pipeline: what was run and why it is not trustworthy yet
Pipeline: steepest-descent basins (periodic, with unwrapped cell offsets) → merge basins whose barrier from the shallower side is < threshold → saddles (grid pass energy; Newton refinement accepted only when index-1 and close) → TST rates with Vineyard prefactors where valid, else a fallback median prefactor → lumped periodic generator → Bloch eigenvalue for D → finite-horizon Gaussian supremum bounds with the existing chaining code.
Sensitivity run (merge threshold 0.25 / 1 / 3 kJ/mol), D_avg in m²/s:
| | 0.25 | 1.0 | 3.0 | sites | components |
|---|---|---|---|---|---|
| CHA | 2.1e-11 | 2.1e-11 | 1.8e-12 | 6/6/3 | 1 |
| MFI | 5.6e-8 | 3.0e-7 | 5.8e-7 | 20/6/1 | 1 |
| MOR | 5.8e-9 | 5.8e-9 | 1.6e-9 | 16/16/6 | **2 (disconnected)** |
| FAU | 0 | 0 | 0 | 112/112/40 | **9 (disconnected)** |
Failures found: (i) D changes by up to ~10× with the arbitrary merge threshold (MFI, CHA); (ii) MOR and FAU graphs are disconnected, so MOR has a negative "stationary" vector and FAU gives D = 0 — missing saddles, not physics; (iii) 40–75% of saddles failed Newton refinement and use the fallback prefactor; (iv) TST is not valid when barriers approach a few k_BT (MFI methane is nearly flat) — hops there are not rare events; (v) a KMC trajectory on the lumped MFI graph gave D 2.5× the Bloch value (one short run, inconclusive); (vi) the downstream Gaussian-supremum numbers inherit all of this and, for MOR, a non-positive-definite covariance. **No D, gap, residence time, or supremum number from these runs should be used.** Nothing was compared with published methane diffusivities, and none of the four frameworks is in the 4,194-row ZeoDiff dataset (its 48 three-letter IZA entries do not include MFI, CHA, FAU or MOR), so there is no MD reference here.
Required fixes before any claim: cell-centred finer grid or analytic minimisation for all minima; a connectivity check with a saddle search (NEB or MEP) that guarantees the periodic graph is connected; replace TST by MD/KMC-validated rates where barriers < ~3 k_BT; threshold-independence (or use Markov state model lumping by spectral clustering); validate D against RASPA/MD on one framework with an affordable run.

## 5. Temporal-covariance statement (mathematics, established)
For N independent molecules in the large-N Gaussian limit, stationary covariance C∞ = diag(π) − ππᵀ (checked numerically to 2e-16 on a test graph) and C(t) = e^{tQᵀ}C∞. Two networks with the same π and different barriers share C∞ and differ in C(t). This is standard Markov-chain/linear-noise theory. The research hypothesis γ₂(T,d₁) ≪ γ₂(T,d₂) at equal D is **not tested**: I have no validated D for any pair.

## 6. CatGT definitions recovered (source: `~/Desktop/io/CatGT/CatGT_Main.lean`, sha256 152449cd…257c1, 779 lines; copies exist in dnls/catgt/lean, AXLE/CatGT, geometry-probe/catgt/lean, Claude outputs/V5·V6_deposit_pack — I did not diff them)
```
structure DNLSChain (N : ℕ) where ψ : Fin N → ℂ; J : ℝ; lam : ℝ; hJ : 0 < J; hlam : 0 < lam
noncomputable def IPR (c) : ℝ := (∑ n, ‖c.ψ n‖^4) / (∑ n, ‖c.ψ n‖^2)^2
noncomputable def criticalRadius (a J lam) ... : ℝ := a * Real.sqrt (J / lam)      -- fixed-amplitude branch A=√2
noncomputable def criticalRadiusNorm (a J lam P : ℝ) : ℝ := 4 * a * J / (lam * P)   -- fixed-norm, paper's primary convention
def withinAttractor ... := ∀ t, γ.r t ≤ criticalRadius a J lam ...
def alphaCat (p v : ℝ×ℝ×ℝ) : ℝ := v.2.2 - p.1^2 * v.2.1          -- α_cat = dz − r² dθ
def reebR := (0,0,1)   -- theorem reeb_alpha_eq_one
```
The file's own header says that r* being the physically correct DNLS self-trapping width is "a separate claim". The Lean axiom report lists only propext, Classical.choice, Quot.sound for the 28 theorems (per `CatGT_Main.axioms.txt`; I did not recompile).
"Curvature drive" appears in `~/Desktop/DM3-lab/README2.md` line 32 as the operator **K (Curvature): "Riemannian curvature drives orbit toward critical threshold κ*"** — a verbal description, not a formal definition in what I searched. **"RR dispersal" was not found** in io/, V6_deposit_pack or DM3-lab/README2.md; Principia Orthogona chapter files were not located (my grep was limited to three folders and time-boxed). Integration with the stochastic generator is not attempted: criticalRadius/self-trapping belongs to a nonlinear deterministic lattice; the stochastic model here is linear.

## 7. General industrial programme (leads only; Talagrand and Gallager NOT read beyond search hits)
Evidence level for everything below: HIT (title seen in search), not read.
| Domain | Geometry → process → quantity | Literature leads found | Open |
|---|---|---|---|
| Zeolites (priority 1) | site/pore graph → hopping → peak occupancy/flux | §1 references; kMC/MD/Maxwell–Stefan; Cai 2019 graph models | validated data and dynamics (§4) |
| Acoustic/photonic lattices (priority 2) | resonant lattice → random excitation → peak response | robust topology optimisation of phononic and photonic band-gap structures (arXiv 1405.4350; PRApplied 2018; random-field uncertainty paper); OSTI "robust band gaps" | no quantitative Gaussian-supremum link found yet |
| Reliability and design | geometry design variable, chance constraint | RBDO state-of-the-art review; reliability-based topology optimisation (arXiv 2103.08830, 2201.00004) | RBDO normally uses first/second-order reliability methods, not γ₂ |
| Sensor placement / experimental design | choose points to control a Gaussian process | Krause, Singh, Guestrin, JMLR 9 (2008), near-optimal placements | mutual-information criterion, a different objective from γ₂ |
| Talagrand-type optimisation | functionals of γ₂ | arXiv 2012.13306 "Majorizing Measures for the Optimizer"; 1508.05906; 2309.05498; "Cover times and generic chaining" 1207.1024 | contents not read |
| Queues, traffic, loads, semiconductors, materials, industrial AI | per your table | Gallager (Cambridge UP) located, not read | no domain search done |
**Novelty assessment: undetermined.** What exists: Gaussian-process sensor placement, RBDO/chance constraints, and Talagrand theory on bounding suprema. The unverified candidate is minimising a chaining functional (γ₂ or an entropy integral) over a *design* parameter with a Borell–TIS reliability constraint. Because γ₂ is equivalent to E sup only up to universal constants, any claim must be stated for a surrogate. A real test: on a case with known suprema, does the γ₂-surrogate ranking of designs agree with the Monte Carlo ranking? Not done.

## 8. What I need from you / next steps
1. Decide whether to execute the ZeoDiff weights (needs pinned old stack; low risk per pickle scan).
2. Download the Zenodo archive in a browser if you want it checked.
3. Approve a stricter fix of the site-network pipeline (§4 list) and a small RASPA/MD validation budget on one framework (e.g., a few CPU-hours); none has been spent.
4. Point me to the Principia Orthogona chapters containing "RR dispersal".
5. Authorise reading Talagrand (2nd ed.) and Gallager chapters; I will mark each theorem with page and level.
