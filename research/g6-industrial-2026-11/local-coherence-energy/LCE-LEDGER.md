# Local Coherence Energy (LCE) — research ledger and scratch formalization plan

Book IV / AXLE track. Separate from the Euler F7–F8 pipeline (not touched). No GRH claim is made anywhere in this document. No commit, push or CI dispatch.

Status vocabulary used in every table: **PROVED-LEAN** (compiled, only propext/Classical.choice/Quot.sound) · **ABSTRACT-CONDITIONAL** (statement written, not proved) · **ANALYTIC-INPUT** (established result from the literature, imported, reference given) · **NUMERICAL** (computed evidence, not proof) · **OPEN** (unresolved).

---

## 1. Attribution and what was reconstructed

Source: the one-page paper "The Local Coherence Energy of Automorphic L-Functions", supplied as a page image. The author and any venue or date do **not** appear on the supplied page; attribution must be completed from the original. Everything below that is called "the paper's theorem" is read from that page only.

**Setting (paper).** K number field, π unitary cuspidal automorphic representation of GL_m(A_K). Fix a > 1, d = 2a − 1, A = a + iτ, I = [s,t] with s < t. ρ = β + iγ runs over the distinct zeros of F = P_π Λ_π (P_π clears the poles), with multiplicities m_ρ. Mode factor and coefficients:

w_ρ(τ) = 1 − d/(A − ρ),  C_n(τ) = −d² Σ_ρ m_ρ w_ρ(τ)^{n−1}/(A − ρ)²,  E_n(I) = ∫_I |C_n|² dτ.

**Theorem (paper).** lim_n E_n(I)^{1/n} = 1 + sup_ρ d(2β−1)_+ /((a−β)² + dist(γ,I)²). If every zero has β = 1/2, E_n(I) → d⁴ Σ_ρ m_ρ² ∫_I |A−ρ|⁻⁴ dτ (finite, positive); otherwise E_n grows exponentially on every I.

**Corollary (paper).** GRH for π ⇔ E_n(I) = O(1) on some (equivalently every) such I.

Reviewer's reformulation (agreed): with K_I = lim (1/n) log E_n(I), K_I = log(1 + sup_ρ d(2β−1)_+/((a−β)² + dist(γ,I)²)), so GRH ⇒ K_I = 0 and the energy converges. Note K_I = 0 alone does not give boundedness; the paper's stronger statement under GRH comes from the oscillatory theorem (LC6), not from the growth-rate theorem.

## 2. Layers

| Layer | Content | Where it lives |
|---|---|---|
| L1 elementary algebra | Möbius norm identity, three regimes, reflection, binomial resummation, Laguerre normalisation | `LCE_Basic.lean`, `LCE_Coeff.lean` |
| L2 abstract spectral dynamics | finite and countable dominant-mode energy theorem; oscillatory mean-square limit; no L-functions | `LCE_Statements.lean` |
| L3 infinite-series analysis | Hadamard expansion of g^{(k)}(A), absolute convergence, uniform summability | to be formalised after L2 |
| L4 automorphic foundations | entire of order one, zeros in 0 ≤ Re s ≤ 1, ρ ↦ 1−ρ̄ symmetry, Γ-factor bounds | ANALYTIC-INPUT (not formalised) |

## 3. Ledger

| Stage | Objective | Status | Notes |
|---|---|---|---|
| LC1 | \|w\|² = 1 + (2a−1)(2β−1)/((a−β)²+(τ−γ)²) | PROVED-LEAN | `normSq_wmap`, `norm_sq_wmap`; hypothesis: denominator ≠ 0 |
| LC2 | β<1/2 ⇔ \|w\|<1; β=1/2 ⇔ \|w\|=1; β>1/2 ⇔ \|w\|>1 (a > 1/2) | PROVED-LEAN | `norm_lt_one_iff`, `norm_eq_one_iff'`, `one_lt_norm_iff'` |
| LC3 | w_{1−ρ̄} = 1/conj(w_ρ); κ_{1−ρ̄} = −κ_ρ; critical line = fixed locus of reflection = zero locus of κ | PROVED-LEAN | `wmap_reflect`, `norm_wmap_reflect`, `kappa_reflect`, `reflect_eq_self_iff`, `kappa_eq_zero_iff`, `kappa_pos_iff`; explicit hypotheses `a+iτ−ρ ≠ 0`, `1−a+iτ−ρ ≠ 0` (⇔ w_ρ ≠ 0) |
| LC4 | finite dominant-mode energy theorem, independent of L-functions | ABSTRACT-CONDITIONAL | `finite_dominant_mode` (sorry). Proof plan in §5 |
| LC5 | countable extension: uniform summability + w_k → 1 uniformly | ABSTRACT-CONDITIONAL | `countable_dominant_mode` (sorry) |
| LC6 | critical-line mean-square limit (oscillatory integral, Riemann–Lebesgue + dominated convergence) | ABSTRACT-CONDITIONAL | `critical_line_mean_square` (sorry). Mathematically distinct from LC4/5, as the reviewer notes |
| LC7a | binomial resummation turning g^{(j+1)}(A) into w^{n−1}/(A−ρ)² | PROVED-LEAN | `binom_resum` |
| LC7b | (1/(m+1))·L^{(1)}_m(x) = Σ_j C(m,j)(−x)^j/(j+1)! | PROVED-LEAN | `laguerre1_div` |
| LC7c | Hadamard factorisation and the expression of g^{(k)}(A) through zeros | ANALYTIC-INPUT | needs order-one Hadamard theorem; not in this track yet |
| LC8 | automorphic analytic foundations | ANALYTIC-INPUT | substantial; imported, never assumed silently |
| LC9 | GRH ⇔ bounded energy | conditional on LC4–LC8 | an equivalence, not a proof of GRH |
| LC10 | independent arithmetic bound sup_n E_n(I) < ∞ | OPEN | the research objective; see §7 |

Receipts: LC1–LC3 and LC7a/b give 14 declarations with receipts (12 in `LCE_Basic.lean`, 2 in `LCE_Coeff.lean`), each reported with `[propext, Classical.choice, Quot.sound]`; no `sorry` in `LCE_Basic.lean` or `LCE_Coeff.lean`. `LCE_Statements.lean` has three `sorry` and is a scaffold, not a receipt.

## 4. Proposed Lean statements (as compiled)

Full text is in `LCE_Statements.lean`. In words:

* **LC4.** ι finite; c_k, w_k continuous on [s,t]; c_k nowhere zero; for j ≠ k, |w_j| ≠ |w_k| somewhere in every subinterval; some mode has sup|w_k| > 1. Then (∫|Σ_k c_k w_k^{n−1}|²)^{1/n} → (sup_k sup_I |w_k|)².
* **LC5.** As LC4 with ι countable, Σ_k sup_I |c_k| < ∞, and {k : sup_I|w_k| > 1+ε} finite for every ε > 0; series C_n = Σ' c_k w_k^{n−1}.
* **LC6.** w_k = e^{iθ_k}, θ_k ∈ C¹, θ_j' = θ_k' at finitely many points of [s,t] for j ≠ k, c_k continuous and uniformly summable. Then E_n → Σ_k ∫_s^t |c_k|².

Why the LC4 hypotheses are the right ones (my reading, to be checked in the formalisation): "moduli differ somewhere on every subinterval" makes the set where two moduli differ open and dense, so on some subinterval all pairwise orderings are strict and one mode dominates; a uniform gap η < 1 then follows from compactness. The paper obtains the same from rational-function identities, which is stronger than needed in the abstract setting.

## 5. Dependency graph

```mermaid
graph TD
  LC1[LC1 norm identity] --> LC2[LC2 three regimes]
  LC1 --> LC3[LC3 reflection / antisymmetry]
  LC2 --> LC4[LC4 finite dominant mode]
  LC4 --> LC5[LC5 countable extension]
  LC7a[LC7a binomial resummation] --> LC9
  LC7b[LC7b Laguerre normalisation] --> LC9
  LC7c[LC7c Hadamard + zero expansion] --> LC9
  LC8[LC8 automorphic inputs] --> LC7c
  LC5 --> LC9[LC9 GRH equivalence]
  LC6[LC6 oscillatory mean-square limit] --> LC9
  LC3 --> LC6
  LC9 --> LC10[LC10 independent arithmetic bound: OPEN]
```

Proof plan for LC4: upper bound E_n ≤ (t−s)·(Σ_k sup|c_k|)² R^{2(n−1)}; lower bound: pick r < R, find a subinterval J on which one mode strictly dominates with |w_{k0}| ≥ r' > r, then |C_n| ≥ |c_{k0}||w_{k0}|^{n−1} − (Σ_{k≠k0} sup|c_k|)·η^{n−1}|w_{k0}|^{n−1}, hence E_n ≥ c·r^{2(n−1)} for large n; let r ↑ R. LC5 adds a tail argument using w_k → 1. LC6 splits |C_n|² into diagonal and off-diagonal parts; each off-diagonal integral → 0 by Riemann–Lebesgue after the substitution u = θ_j − θ_k on monotone pieces; dominated convergence over pairs.

## 6. Numerical evidence (corrected)

All for ζ (m = 1, trivial π, so P = s(s−1), Q = 1, one Γ-factor with μ = 0, b_N = Λ(N)), a = 2, τ = 0.7. Scripts: `certC.py`, `rigC.py`, `trunc.py`, `turning.py`.

**Correction to my earlier report.** The reviewer is right: the earlier n = 4 comparison was 0.36936 − 0.01411i (arithmetic, PNT-tail corrected) against 0.36924 − 0.01418i (zeros, 500 pairs plus density tail), a difference of about 1.4×10⁻⁴, so three significant digits, not five.

**Better experiment (three independent routes).**

1. *Certified*, from the first line of the paper's §2 (C_n = d² Σ_j C(n−1,j) d^j/(j+1)! · g^{(j+1)}(A)) using ball arithmetic (python-flint, acb_series: zeta, lgamma, log). It uses neither zeros nor primes: n = 2: 0.4034047347 − 0.0080021648i; n = 3: 0.3888613278 − 0.0114208602i; n = 4: 0.3692222022 − 0.0141785981i, ball radii ≤ 3×10⁻¹¹.
2. *Arithmetic formula (paper §1)*, all primes powers up to 10⁸, Γ-sum via Hurwitz zeta in ball arithmetic.
   * Truncated at 10⁸ with no tail: error 3.9×10⁻⁵ (n=2), 6.9×10⁻⁴ (n=3), 8.9×10⁻³ (n=4).
   * Absolute-value tail bound from a Chebyshev-type bound: 5.3×10⁻⁵, 1.1×10⁻³, 1.8×10⁻² — consistent but too weak to certify more than about 2 digits at n = 4. The prime sum's absolute tail cannot be controlled much better without using oscillation.
   * Adding the signed prime-number-theorem integral for N > 10⁸: residuals 8.7×10⁻¹⁰, 1.5×10⁻⁸, 1.8×10⁻⁷. These agree with the certified values to 7–9 digits.
3. *Zero side*, 500 zero pairs plus density tail: agrees to about 2×10⁻⁵ at n = 4.

**What this does and does not establish.** It strongly confirms the displayed arithmetic formula (signs, 1/n factor, Laguerre normalisation) for ζ at n = 2,3,4. The residuals in route 2's last bullet use a numerical PNT integral and are not interval-certified; per the instruction, density/PNT tails are not counted as rigorous error bounds. A fully certified version would need an explicit error term for ψ(x) (for instance a partial-RH-based bound of Büthe type up to 10¹⁹; **citation not verified**), a bound on the derivative of the summand, and interval quadrature. Not done. Not checked: any case other than ζ, any n > 4 against certified values, other a or τ.

## 7. Arithmetic obstruction (item 10): NUMERICALLY SUPPORTED TRUNCATION HEURISTIC

**Label.** Everything in this section about the scale N ≈ exp(4n/(2a−1)) is a *numerically supported truncation heuristic*, not a theorem. As the reviewer notes, an asymptotic for individual Laguerre polynomials is not an asymptotic for the signed arithmetic tail: the tail also depends on the weighted envelope N^{−1/2}, the distribution of prime powers (including the oscillating part of ψ(x) − x), and cancellation against the pole and Γ terms. None of those interactions is controlled here. A rigorous signed-tail estimate is required before this scale can be called anything more; until then it must not be cited as a derived truncation bound.


**Derived (elementary).** The Dirichlet term in C_n is (1/n)Σ_N Λ(N) log N · N^{−A} · L^{(1)}_{n−1}(d log N). Put x = d log N. Since N^{−a} = e^{−ax/d} and a/d − 1/2 = 1/(2d), we have |N^{−A}| e^{x/2} = N^{−1/2}, independent of a. So the summand is N^{−1/2} times the normalised Laguerre quantity e^{−x/2}L^{(1)}_{n−1}(x)/n.

**Asymptotic input (from memory of Szegő, Orthogonal Polynomials, §8.22; to be verified against the text).** For 0 < x < 4n the quantity e^{−x/2}L^{(1)}_{n−1}(x) oscillates with envelope ≈ n^{1/4}x^{−3/4}/√π; the turning point is at x ≈ 4n, beyond which it decays. *Numerical check:* at n = 40 and n = 80 the measured envelope is within a factor 1.0–1.4 of that formula for x ≤ 3n, and the point where it falls below 10⁻³ of its plateau is at x/n = 5.65, 5.05, 4.65, 4.45 for n = 10, 20, 40, 80, decreasing toward 4 (`turning.py`).

**Consequence (heuristic: the asymptotic input plus the numerics; not a proof).** The relevant primes satisfy log N ≲ 4n/d, i.e. N ≲ e^{4n/d}; their absolute contribution is of size about e^{2n/d} (up to powers of n), while |C_n| itself is O(R^n), and O(1) under GRH. The Γ-factor and pole terms are not small either: S_n(A−1) has modulus |w|^n with |w|² = 1 + d/((a−1)²+τ²), which is exponentially large, and must be cancelled by the prime sum.

**Numerical test of the scale** (`trunc.py`, a = 10, d = 19; zero-side value with density tail, so approximate). Truncating the prime sum at log X = m·(n/d):

| n | m | error |
|---|---|---|
| 30 | 1 | 92 |
| 30 | 2 | 93 |
| 30 | 3 | 90 |
| 30 | 4 | 39 |
| 30 | 5 | 0.32 |
| 30 | 6 | 0.50 |
| 60 | 3 | 2.2×10³ |
| 60 | 4 | 9.0×10² |

(n = 60 could not be taken to m = 5 with primes up to 2×10⁶.) The error stays large until log X exceeds roughly 4n/d and then collapses, consistent with the turning-point scale. The floor of 0.3–0.5 at n = 30 comes from the approximate zero-side value, not from the prime sum.

**What is not derived.** (0) A rigorous estimate of the signed arithmetic tail. (i) The turning-point asymptotics are imported, not proved here. (ii) I did not derive a rigorous lower bound showing that cancellation of order e^{2n/d} is *necessary* for any proof; I only showed that the explicit formula has that size structure. (iii) Any claim that this scale is "the" obstruction to bounding sup_n E_n(I) is a heuristic.

**Reading for LC10.** The arithmetic side of C_n at level n involves all N up to about e^{4n/d} with oscillating weights of size N^{−1/2}, so a bound on sup_n E_n from the Dirichlet coefficients must prove square-root-type cancellation in prime sums over exponentially growing ranges. That is GRH-strength information. This ledger therefore treats LC10 as OPEN and does not claim it is easier than GRH. What would count as progress: a bound on C_n(τ) uniform in n obtained from a mechanism that does not already use the zero locations (for example a positivity or monotonicity principle on the arithmetic side).

## 8. Literature comparison (references verified as far as stated)

Verified from fetched pages (titles, authors, abstract content):

* X.-J. Li, "The positivity of a sequence of numbers and the Riemann hypothesis", J. Number Theory 65 (1997) 325–333 (citation as given in the Wikipedia article on Li's criterion; paper itself not read).
* E. Bombieri, J. C. Lagarias, "Complements to Li's criterion for the Riemann hypothesis", J. Number Theory 77 (1999) 274–287 (same source; paper itself not read). Per the Wikipedia summary, it generalises Li's criterion to arbitrary sets of complex numbers ρ with a positivity condition, and with the s ↦ 1−s symmetry the criterion reads Re ρ = 1/2 for all ρ ⇔ λ_n ≥ 0 for all n.
* J. C. Lagarias, "Li coefficients for automorphic L-functions", arXiv math/0404394 (arXiv page: abstract read). Defines Li-type coefficients for principal automorphic L-functions over GL(N), gives an RH criterion from positivity of their real parts, and gives asymptotics unconditionally and under RH. Published as Ann. Inst. Fourier 57 (2007) 1689–1740 per Wikipedia (not checked against the journal).
* A. Voros, "A sharpening of Li's criterion for the Riemann Hypothesis", arXiv math/0404213 (abstract read): RH ⇔ λ_n ~ n(A log n + B).
* P. Freitas, "A Li-type criterion for zero-free half-planes of Riemann's zeta function", arXiv math/0507368 (abstract read); journal details from Wikipedia, not checked.
* D. Platt, T. Trudgian, "The Riemann hypothesis is true up to 3·10¹²", arXiv 2004.09765 (abstract read; DOI 10.1112/blms.12460).

Not verified: Brown, "Li's criterion and zero-free regions of L-functions" (J. Number Theory 111 (2005)); the web search returned no page I could read for it. Do not cite it until checked. Szegő's theorem numbers (§7 and §8.22) and any Büthe bound on ψ(x) are from memory and unverified.

**Structural relation (my reading, not a literature claim).** Li's coefficients are λ_n = Σ_ρ [1 − (1 − 1/ρ)^n]; the map ρ ↦ 1 − 1/ρ is a Möbius map taking the critical line to the unit circle, and the Bombieri–Lagarias generalisation treats such maps for general ρ-sets. The LCE factor w_ρ = 1 − d/(A−ρ) is a Möbius map of the same type with a free base point A and scale d. Differences: Li-type criteria use the sign of the real part of a sum; LCE uses the localised mean-square energy and obtains an exact exponential rate (the K_I formula). Whether the exact rate formula or the energy criterion already appears in the Li-coefficient literature (Lagarias's asymptotic analysis is the closest) is **not established**. No originality claim is made. Next step for this item: read Bombieri–Lagarias and Lagarias 2007 themselves and compare statement by statement.

## 9. Toward a general local spectral stability theorem

LC4 + LC5 + LC6 are already independent of L-functions. The proposed abstract statement is: for a countable family of unimodular-or-expanding Möbius modes with uniformly summable amplitudes, the local spectral growth exponent K_I exists and equals log of the largest local gain, and it is attained as a bounded limit exactly when no mode expands. The automorphic application then supplies (c_k, w_k) from the zeros. The reflection symmetry (LC3) gives the pairing of exponents, so in the application the spectrum of κ is symmetric about 0 and the critical line is the only fixed locus. This abstract form is a candidate home in the spectral-geometry work; it has not been checked against existing stability theory for non-normal or time-dependent diagonal operators, and no claim of novelty is made.

## 10. Files, hashes, status

| File | sha256 | State |
|---|---|---|
| `LCE_Basic.lean` | 9e6f0663…d5f | compiles, rc 0, 12 receipts, no sorry |
| `LCE_Coeff.lean` | a0139238…049 | compiles, rc 0, 2 receipts, no sorry |
| `LCE_Statements.lean` | 7ca4f32e…e04 | compiles with 3 sorry (scaffold) |
| `certC.py`, `rigC.py`, `trunc.py`, `turning.py` | in the bundle | numerical scripts, outputs in the bundle |

Euler pipeline untouched. F8 remains on hold. Route B v10 frozen. Unconditional RPEigenAll open. No commit, push or CI dispatch. No GRH claim.

## 11. Sources

* [Li's criterion (Wikipedia)](https://en.wikipedia.org/wiki/Li%27s_criterion)
* [Lagarias, Li coefficients for automorphic L-functions (arXiv)](https://arxiv.org/abs/math/0404394)
* [Voros, A sharpening of Li's criterion (arXiv)](https://arxiv.org/abs/math/0404213)
* [Freitas, A Li-type criterion for zero-free half-planes (arXiv)](https://arxiv.org/abs/math/0507368)
* [Platt–Trudgian, RH true up to 3·10¹² (arXiv)](https://arxiv.org/abs/2004.09765)
* [Bombieri–Lagarias, Complements to Li's criterion (record)](https://nokia.com/bell-labs/publications-and-media/publications/complements-to-lis-criterion-for-the-riemann-hypothesis)
