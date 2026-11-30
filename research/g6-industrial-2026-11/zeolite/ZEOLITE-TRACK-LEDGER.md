# Book VI — Zeolite research track (CatGT-SGL): first-pass ledger
Status: DRAFT for independent review. Nothing committed, pushed, dispatched or published. Euler untouched. No novelty, patentability or industrial-performance claim is made anywhere below.

## 0. Verification levels used
- **FT-partial**: first ~40% of the page text read verbatim; remainder only via an automated page summary (not trusted).
- **META**: Crossref bibliographic metadata (and abstract if the record had one). No article text read.
- **HIT**: appeared in a search result list; title only, not opened.
- **BLOCKED**: could not be read from this session.

## 1. The seven supplied references
| # | Reference (as supplied) | DOI | Verified | Result of the check |
|---|---|---|---|---|
| 1 | Cai, Xiong, Zhang, Wei, *Small* | 10.1002/smll.201901979 | META + abstract | Real. Small 16(15), 1901979, online 29 Aug 2019, issue April 2020 (supplied "2020" is the issue year). A **review** of discrete / graph / small-world models of zeolite transport and pseudo-phase transitions. The abstract names no framework, graph model or parameter values; PubMed and Europe PMC pages were unreadable. |
| 2 | Wang et al., *Nat. Commun.* | 10.1038/s41467-026-71698-0 | FT-partial | Real. Nat. Commun. 17, 5414, online 18 Apr 2026; Wuhan Univ. of Science and Technology (corresponding author Anmin Zheng). |
| 3 | Zhao et al., *Chem. Soc. Rev.* | 10.1039/D5CS00613A | FT-partial | Real; authors Zhao, Yuan, Xing, Qi, Peng, Liu, Zheng. Page prints "Received 31 May 2025, first published 3 Nov 2025". Your "2026, 55, 210–253" is **not confirmed** from the page (journal name, volume, pages not printed). |
| 4 | Liu et al., *Chem. Soc. Rev.* | 10.1039/D2CS00079B | META | Matches: CSR 51(19), 8174–8200, 2022 (Liu, Wang, Zhou, … Xie). Abstract is one sentence. |
| 5 | Kellouai et al., *Micropor. Mesopor. Mater.* | 10.1016/j.micromeso.2024.113305 | META | Matches: vol. 381, art. 113305; online Aug 2024, issue Jan 2025. That it concerns MFI, methane and neutron scattering is **inferred from its reference list only**, not read. |
| 6 | Iyengar & Coppens, *Chem. Eng. Sci.* | 10.1016/j.ces.2004.07.033 | META | Matches: 59(22–23), 4747–4753, 2004. |
| 7 | Liu, Newsome, Coppens, *Micropor. Mesopor. Mater.* | 10.1016/j.micromeso.2009.03.034 | META | Matches: 125(1–2), 149–159, 2009. |

Two corrections to the supplied text: (a) the paper calls item 2 "alkane diffusion" but its primary guest is **methane** at infinite dilution, with ethane, ethene, methanol by transfer learning; (b) "4,194 frameworks" is the number retained after screening (1-D, pure-silica, PLD ≥ 3.5 Å); the abstract speaks of ~100,000 simulated frameworks. The 4,194/100,000 mismatch is the paper's own and is unresolved by me.

## 2. Nature Communications 2026: what it contains (FT-partial; methods/data lines from page summary, UNVERIFIED verbatim)
- Pipeline: Monte Carlo configurations then NVT MD (Nosé–Hoover), TraPPE-UA guest, TraPPE-zeo host, Lorentz–Berthelot; 298 K; 100 methane molecules; supercells > 40 Å; 1 fs; 2×10⁷ steps; three runs per framework; RASPA, Zeo++, scikit-learn, PyTorch.
- Frameworks: 256 IZA + ~100,000 PCOD, screened to 4,194.
- Model: ANN (also RF, LightGBM, XGBoost). Verbatim: baseline 4-input ANN R² 0.78 train/test, ~10% of predictions off by 1–2 orders of magnitude, D spans ~10⁻¹²–10⁻⁷ m²/s, BOF over-predicted ~13×, EWO ~51×. Page-summary only: enhanced 9-feature ANN test R² 0.91, RMSE 0.34; ethane transfer R² 0.81; barriers ≈ 5.2 k_BT (NPO), 9.5 k_BT (EWO).
- **Important for us:** the paper contains *self-diffusion coefficients*, not site graphs, barriers or fluctuation data. It is a benchmark for a mean transport coefficient only.

## 3. Reproducibility without laboratory expenditure
| Item | Finding | Level |
|---|---|---|
| Data | Stated: Zenodo 10.5281/zenodo.18858951 (descriptors and diffusion data) | Statement from page summary; **Zenodo record BLOCKED (robots)**, contents, licence, file list unknown |
| Code | Stated: same Zenodo + GitHub WangXiaobao-j/ZeoDiff_HTP | Repo landing page and README read |
| Repo contents | Folders: Dataset/, MD_Simulation_Inputs/, ZeoDiff_HTP_master/, Demo_Videos/; README lists models/ann_final_model.pth, scaler.pkl, zeo++ descriptor xlsx | Top level only; folder contents NOT opened |
| Licence | **None stated** in the repository. Reuse rights are therefore unclear; ask the authors before redistributing anything | Read |
| Predict step | `python zeo_diff_predict.py` on CIF(s), needs Zeo++ and an old stack (python ≥ 3.7, torch 1.7.1, pymatgen 2022.0.0, ase 3.22.0, scikit-learn 0.22.1) | README |
| Retraining/validation | README does not describe it | README |
Assessment: **a reproduction of the ANN's methane predictions is plausible at zero lab cost and low compute cost** (inference on CIFs). **A reproduction of the MD ground truth** (RASPA/LAMMPS, 2×10⁷ steps × 3 runs × thousands of frameworks) is a substantial compute job, not free. Neither is done. The first needed actions are: obtain the Zenodo file list from a browser, check the licence, and run inference on MFI/CHA/FAU/MOR CIFs.

**IZA CIFs:** the four URLs (…/IZA-SC/cif/{MFI,CHA,FAU,MOR}.cif) returned HTTP 200 but my fetch tool delivered only a 13-character "[binary data]" placeholder. No structure data was read. The IZA reuse terms ("Terms & Credits") were not read. I did not work around the tool. **Please supply the four CIFs** (or confirm I may retrieve them another way).

## 4. Prior-art matrix
| Topic | Prior art found | Level | What it implies for CatGT |
|---|---|---|---|
| Graph/network models of zeolite transport | Cai et al. 2019/20 (review, graph + small-world + pseudo-phase transition) | META | Graph-based transport is **existing prior art**; any CatGT lattice claim must be positioned against it |
| Topological/spectral descriptors of zeolites | Frontiers Chem. 2025 "topological and spectral entropies of zeolite AWW"; graph-similarity work on zeolite transformations; pore-geometry recognition / persistent-homology screening of nanoporous materials (PMC and arXiv hits) | HIT | Spectral/topological descriptors of zeolites exist; read before claiming spectral geometry is new here |
| kMC / TST / MD / Maxwell–Stefan | Extensive: Dubbeldam, Krishna and co-workers; kMC loading-dependent and binary-mixture diffusion in zeolites; MD vs kMC comparisons | HIT | Markov generators on site graphs with TST rates are **standard**; CatGT adds nothing at the mean-transport level |
| Dynamic Monte Carlo with heterogeneous sites | Iyengar–Coppens 2004; Liu–Newsome–Coppens 2009 | META | Strong-site heterogeneity is already modelled by lattice DMC |
| Confinement effects (MD-centred) | Zhao et al. (MD is the main method; TST appears in a figure; Maxwell–Stefan named as a coefficient class; kMC and graph models not in the portion read) | FT-partial | The review is not a graph-theory source |
| Free-volume theory | Kellouai et al. 2025 | META | Different (continuum/free-volume) route to D |
| Contact-geometry thermodynamics | Contact Hamiltonian dynamics and thermodynamic-friction papers (arXiv 1409.7340, 2004.01989, MDPI Entropy 19, 535) | HIT | A contact-geometric treatment of dissipation exists; whether it applies to adsorption/hopping is **unexamined**; CatGT's specific realisation needs a head-to-head comparison |
| Stochastic homogenization / lattice random walks | arXiv 1806.04013, 1810.08890, 1501.06549 etc. | HIT | Effective-diffusivity theory for periodic media is established |
| Inverse design of porous materials | "Inverse design of porous materials: a diffusion-model approach" (J. Mater. Chem. A 2024) | HIT | Generative inverse design exists. (Name clash: the Nat. Commun. repo is also called "ZeoDiff"; the two are different things.) |
| Talagrand / chaining for confined-transport extremes | **No hit found** in these searches | not an absence proof | Candidate gap only; search was shallow |
| Reliability-constrained design with Gaussian-supremum certificates | no hit found | not an absence proof | same |

## 5. Mathematical model (physically anchored)
1. **Sites and barriers (inputs, not assumed):** adsorption sites = minima of the host–guest potential from the IZA CIF + a stated force field (TraPPE-zeo is what the benchmark paper uses; parameters to be checked against the source, not recalled). Edges and saddle free energies from a minimum-energy path or PMF. Prefactor ν_ij from harmonic TST or MD; kept as an explicit input.
2. **Generator:** k_ij = ν_ij exp(−ΔG‡_ij/k_BT), Q as in your paste. If dG_ij = F_saddle − F_i, detailed balance with π ∝ exp(−F/k_BT) holds by construction (`reversible_edges`).
3. **Neutral mode:** Q^T has eigenvalue 0 (mass conservation). Stability is assessed on the sum-zero subspace, where Q^T is Hurwitz iff the graph is connected.
4. **Linear-noise OU (N non-interacting molecules):** dξ = Q^Tξ dt + B dW with BBᵀ = diag(K1+Kᵀ1) − (K+Kᵀ), K_ij = π_i k_ij. Valid as a large-N Gaussian limit, not for single-molecule extremes.
5. **Computed fact (synthetic 6-site ring, `zeo_generator.py`):** the stationary covariance from the Lyapunov equation equals diag(π) − ππᵀ to 2e-16, the symmetrisation asymmetry is 2e-7 (float rounding), Q^T has one neutral mode and Hurwitz Jr. Consequence: **for independent molecules the stationary fluctuation covariance depends only on the Boltzmann weights π, not on barriers.** Barriers enter only dynamically (spectral gap, MFPT, time-correlation, a sup over a time window). This is an elementary property of the multinomial limit, not a CatGT discovery.
6. **Where Talagrand enters:** sup over a finite sensor–time set of linear observables of ξ_t (flux through a chosen cross-section, occupancy of a bottleneck cage). Dudley/chaining/Sudakov/Borell–TIS bounds from the existing SGL code apply to this Gaussian process on the constrained subspace. Discretisation bounds are required before any continuous-time claim, and the Gaussian approximation validity (N, loading, interaction) is a separate unproven assumption.
7. **Not yet connected:** the CatGT contact-geometric curvature / RR dispersal constructs have no definition in the project; no rigorous link to this generator exists. Do not assert one.

## 6. What CatGT adds beyond kMC / MD / Maxwell–Stefan / free volume
From what is established so far: **nothing demonstrated.** The means (D, selectivity) are fully covered by kMC/MD/MS. The only candidate additions are (a) a *certified* tail bound on the extremes of Gaussian-approximated flux/occupancy fluctuations, (b) a design problem with that certificate as a constraint. Both are only candidates; (a) needs a head-to-head against direct MC quantiles on a real framework; (b) needs the physical model (site graph) first. A contact-geometric reading adds nothing quantitative until the CatGT objects are defined and mapped.

## 7. Prioritised gaps
1. Obtain the four IZA CIFs and their terms of use. Build sites/saddles (energy grid or Zeo++ + MEP) for MFI, CHA, FAU, MOR with a verified force field.
2. Read the Zenodo record (file list, licence); inspect repo folders; run ZeoDiff inference on the four CIFs; compare with published MD values for methane at 298 K.
3. Read the Cai review in full; read Dubbeldam/Krishna kMC and Coppens DMC papers in full for rate conventions.
4. Validate the linear-noise approximation against direct kMC for N molecules (coverage, N dependence); add interaction (loading) before any claim at industrial loadings.
5. Head-to-head: certified chaining bound vs simulated quantiles of the extremes.
6. Obtain CatGT curvature / RR dispersal definitions; decide whether a rigorous map exists.
7. Targeted prior-art search on rows marked "no hit" (shallow so far).

## 8. Limits of this note
Abstract/metadata-level verification for 5 of 7 references. Nature Comms methods and numbers marked as summary-derived are unverified. The generator test is a synthetic ring, not a zeolite. No rate, barrier or ν has been assigned to MFI/CHA/FAU/MOR. The earlier generic four-node run (`run_demonstrator.py`) was stopped mid-run; its outputs were not used here and the four-node geometry is superseded for the industrial arc.

Script: `zeo_generator.py` (generator, detailed-balance edges, spectral gap, MFPT, constrained OU Lyapunov).
