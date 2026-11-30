# G6 / industrial-application research archive (Nov 2026)
Preservation archive of research notes, scripts and raw outputs from the Book VI industrial-application arc. Archive only: nothing here is integrated, certified or published. Euler1747 modules are NOT included.
Status labels used throughout: proved (Lean receipt) / derived / simulated / hypothesized / experimental. No experimental evidence exists in this archive.

## Contents
- g6-crystal-phase1/ — source audit of G6Crystal, TripleChamber, ResonanceModes, QubitAlgebra, CrystallineReturn (axiom receipts, hashes).
- phase2-spectral-networks/ — Phase 2 audit + addendum; phase2.py, phase2b.py and raw outputs (Claim 5.1 test, tridiagonal recurrence, inverse spectral, classical/DNLS/Bose–Hubbard demos, PST robustness).
- phase3-programmable-nodes/ — IN PROGRESS: p3a.py and output (PST derivation checks, fractional-revival search, control-routing test). Remaining Phase 3 items not done.
- stochastic-lattice-sgl/ — CatGT-SGL stochastic lattice library and numerics. run_demonstrator.py was interrupted and never completed.
- zeolite/ — ledgers v1/v2, pipeline code, results JSON. Results are UNVALIDATED (see ledger). Large grid .npy files, third-party CIFs, ZeoDiff weights/dataset and clones are deliberately excluded (regenerable; licences absent/unclear).
- local-coherence-energy/ — LCE ledger, Lean scratch (LCE_*.lean with .out receipts), checking scripts, hashes. Scratch, not integrated.

## Negative / unresolved results (preserved on purpose)
- MultiChamber.lean (AXLE) is content-free: perturbation_term := 1; never built.
- Claim 5.1 (n-bonacci splitting) is underdetermined: omega_2 has no stated law; R=omega+/omega- is within 1–2% of omega3/omega1 for the stated couplings; any target is reachable by tuning omega_2. kappa values differ between page (1/9,1/27) and TripleChamber.lean (eps0, eps0^2).
- n-bonacci polynomials (k>=3) have complex roots: not characteristic polynomials of real-symmetric matrices (this specific family only).
- Zeolite: D depends on merge threshold up to ~10x; MOR/FAU graphs disconnected; saddle refinement fails 40–75%; LJ grid misses narrow wells; no downstream reliability numbers are valid.
- Programmed-coupling transfer degrades with Bose–Hubbard interaction (M=3: 0.92 at U=0.2, 0.12 at U=1).
- Pure Krawtchouk chain has no fractional revival for N>=3.
- Not done: Talagrand/Gallager page-level reading; recovery of the "RR dispersal" definition (not found in searched locations); published-commit comparison beyond ls-remote; solar-node power/range budget; delay/Green's-function model beyond toy.
- Phase 2 dimer remark "lambda*P/J=4 matches criticalRadiusNorm" is a coincidence of form until derived under the CatGT conventions (criticalRadiusNorm = 4aJ/(lam P) is a continuum sech WIDTH in a quasi-1D ansatz, not a dimer threshold).

## Literature actually read (Phase 3, full text unless stated)
Christandl–Datta–Ekert–Landahl, quant-ph/0309131 (full text); Burgarth–Bose–Bruder–Giovannetti, arXiv:0805.3975 (full text); Hartmann–Brandão–Plenio, quant-ph/0606097 (full text). Bose quant-ph/0212041 and Fujii–Nakajima arXiv:1602.08159: located only, not read.
