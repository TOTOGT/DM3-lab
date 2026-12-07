# DM3-lab

Public repository of dm3-lab, an independent laboratory for computational mathematics, formal verification and applied artificial intelligence, operated by G6 LLC (Newark, New Jersey). Website: https://totogt.github.io/DM3-lab/

Status labels used below: *checked* means a program or the Lean kernel accepted it, with the limits stated in the record; *unaudited* means stated but not independently checked; *prospective* means not implemented. The authoritative status ledger is `integrity.html` on the website.

## What is in this repository

| Path | What it is | Status |
|---|---|---|
| `euler/`, `euler/lean/`, `f8-final/`, `rp-cert/` | Lean 4 formalization of Euler's 1747 statement (`F8Final.euler_1747_unconditional`), the pinned Ramanujan–Petersson certificate component, and referee briefs | The final theorem passed every gate of the CI workflow in run 10 (7 December 2026), with only the standard axioms (propext, Classical.choice, Quot.sound). Fidelity to the source theorem is checked by reading; independent external review is outstanding. The source preprint (Howe, Huffman, Kohlmeyer, Kruer, hexagonmath.org, November 2026) is unrefereed |
| `.github/workflows/` | CI workflows, including `f8-unconditional-euler.yml` (the Euler verification workflow, guarded to run only on its CI branch) | Receipts and logs are on the Actions page |
| `AXLE/`, `lean/`, `scripts/` | The AXLE Lean 4 corpus, scripts, and the axiom-census tools | Theorem counts are the founder's figures and are unaudited |
| `referee/` | Referee briefs and ledgers of other authors' papers, with scripts | Internal review notes, not endorsements |
| `DNLS/`, `Gravity/`, `NS/`, `Lexicon/`, `TOGT/`, `Catalyst TOD/`, `Docs/`, `docs/` | Research drafts, code and notes for the Principia Orthogona series and applied lines | Drafts. See the ledger for what has been checked |
| `index.html` and the other `*.html` pages in the root, `assets/`, `tools/build_site.py`, `check_site.py` | The public website | See below |

Not here: the zeolite selectivity model's Lean sources and paper live in TOTOGT/io; the PHAT page and the Principia Orthogona series live in TOTOGT/geometry.

## Website

The site is static HTML served by GitHub Pages from branch `main`, folder `/ (root)`. The committed HTML is what is served; there is no build step at deploy time.

- Pages are generated from content in `tools/build_site.py` (`python3 tools/build_site.py` from the repository root) with the shared stylesheet `assets/site.css`.
- Current pages: `index.html`, `research.html`, `infrastructure.html`, `products.html`, `ai4.html`, `euler.html`, `reproducibility.html`, `phat.html`, `integrity.html`, `publications.html`, `founder.html`, `collaborate.html`, `archive.html`.
- Archive: `index-2026-10-30.html` is the October 2026 homepage, unchanged; `index-legacy.html` is the April 2026 homepage. The 30 October 2026 status ledger is preserved unchanged in `assets/ledger_table.html` and shown on `integrity.html`.
- `python3 check_site.py` checks the pages against rules (status labels, links, privacy and wording rules, archive and ledger byte-identity). Its source checks need sibling clones of TOTOGT/io and TOTOGT/geometry and are skipped with a notice when they are missing. It checks the pages; it does not re-run any Lean or any experiment.

## Reproducing the Euler verification

The Euler CI build restores a certified checkpoint of the dependency closure instead of rebuilding it, so it is not expected to run on a laptop. The record is the workflow run and its receipt artifacts. Pins: Lean v4.35.0 (`euler/lean/lean-toolchain`), Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679, the Ramanujan–Petersson development dd91d581966c5c49e9b1221afe2530e326718dba, Stacks c496df0d9beea9deaeabcea8492605f9a0a2313b. The full run history, including the failed runs, is on `reproducibility.html`. The root `lean-toolchain` and `lakefile.toml` belong to the older AXLE project, not to the Euler build.

A passing check shows that the kernel accepted the statement as written. It does not show that the statement says what its name says; every theorem is read for what it states.

## Contributing and contact

See `CONTRIBUTING.md`. Questions, review and collaboration: g6llc@proton.me.

## Licence

Code and Lean sources: MIT (`LICENSE`), unless a directory states otherwise. Text on the website: CC BY-NC-ND 4.0, as the papers.
