# Lemma ledger and branch map: Howe-Huffman-Kohlmeyer-Kruer, "Euler's 1747 conjecture" (hexagon:2611.00370v1)

Date: 2026-11-16. Written by Claude (Cowork). Scripts are in this folder. Nothing here is a proof unless the Status says LEAN.

Status words: **LEAN-KERNEL** (Lean, standard axioms only) | **LEAN-NATIVE** (Lean via native_decide, compiler-trusting) | **COMPUTED** (script reproduces it) | **READ** (I followed the argument by hand) | **OPEN** (not checked).
"Tested" means an instance test, not a proof of the general statement.

## 1. Every numbered statement

| # | Statement | Status | Evidence / file | Next step and feasibility |
|---|---|---|---|---|
| Thm 1.1 | every n = 2 mod 4 is a + b, a,b in A | LEAN conditional | Euler1747.lean: assembly from Prop 6.1 as a hypothesis (`AnalyticRange`) | Unconditional once `AnalyticRange` (Prop 6.1) is proved; Prop 3.1 supplies one input to that proof |
| Lemma 2.1 | reduce to n = 2m, m odd, all primes of m = 3 mod 4 | LEAN-KERNEL (inside Euler1747.lean, standard axioms + native_decide ax only because of the finite part) | `euler_1747_of_analytic_range` | done |
| (2.1) | R(n) = 24 sigma(m) (Jacobi) | COMPUTED (n < 6000, all tested m) | audit_prop31.py asserts it | LEAN: hard, many sessions. Plan in JACOBI_PLAN.md (Hurwitz route; step A written, untested) |
| (2.2) | \|Rmix\| = (2/3) R | LEAN-KERNEL | FourSquaresMixed.lean, axioms propext, Classical.choice, Quot.sound | done |
| (2.3) sufficiency | sum_p b_p < \|Rmix(n)\| implies n = a + b with a, b in A | LEAN-KERNEL: Sufficiency.sufficiency in Sufficiency23.lean, standard axioms only, GitHub elementary run #9 green. Proves ONLY the pigeonhole implication (prime = 3 mod 4 dividing x^2+y^2 divides both). Does not prove \|Rmix\| = (2/3)R (that is (2.2), FourSquaresMixed.lean), R = 24 sigma(m) (Jacobi, open), or any bound on sum b_p | Sufficiency23.lean | the hypothesis sum b_p < \|Rmix\| is what Prop 3.1, Lemma 4.2, Prop 6.1 must supply |
| Bridge (3.7)-(3.8) | one-vector bound <h,Th> <= B\|\|h\|\|^2 implies (T f)(y0) <= sigma mu + B(1-mu) | HAND-DERIVED; reproduces the paper's constants (mu/3 = 2/(p(p-1)), 8/24 = 1/3) | none | LEAN-KERNEL, FINITE ALGEBRA ONLY: EulerBridge.pointwise_of_quadform in Bridge.lean, GitHub elementary run #17 (commit 89f925e, 2026-11-17): 'EulerBridge.pointwise_of_quadform' depends on axioms: [propext, Classical.choice, Quot.sound]. The quadratic-form bound hquad is an explicit HYPOTHESIS and is NOT proved; Lemma 3.2 and Prop 3.1 remain open. The T, sigma, O, f of the paper are not defined in Lean; the theorem is about an abstract finite type |
| Prop 6.1 stage 1 (small-prime sum) | (1/R) sum_{p in P3, p<=P} b_p <= 21/50 + E (2P/15 + 1) | HAND-DERIVED from (6.1) | none | LEAN-KERNEL, CONDITIONAL: Section61.small_primes_sum in Stage61a.lean (Lemma52.lean verbatim + new theorem), run #17 (re-confirmed in run #19), standard axioms only. b is an ABSTRACT count and Prop 3.1 for p <= P is the hypothesis h31, NOT proved (Lemma 3.2 open); uses (5.4) five_four and (5.2) prime_count_bound |
| Prop 6.1 stage 2b (large primes) | (1/R) sum_{p>P} b_p <= (4/3) (11/5) n^(1/5) (2/(15P) + 2/P^2 + (2 sqrt n/15 + 1)/n) | HAND-DERIVED from (6.2) shape | none | LEAN-KERNEL, CONDITIONAL: Section62b.large_primes in Stage62b.lean, run #19, standard axioms only. Hypotheses carried, NOT proved: hr2 (r2 <= 4M), hR (12 n <= R), hM (M <= (11/5) n^(1/5)); combines lemma42, prime_tail (5.3), prime_count_bound (5.2) |
| Prop 6.1 core (stage 3b) | n = 2m >= 64^4 implies (1/(24 sig m)) sum_{p in PT n} b_p < 2/3, P = floor(2 n^(1/4)) | HAND-DERIVED: u = n^(1/20), final arithmetic value 0.6458 < 2/3 | none | LEAN-KERNEL, CONDITIONAL: Section63b.prop61_core in Stage63b.lean (merged file) and Section63.numeric_core / final_arith in Stage63a.lean, GitHub run #23 (0e26978), axioms [propext, Classical.choice, Quot.sound] only, no sorryAx. Hypotheses carried, NOT proved: h31 (Prop 3.1 for p <= Pn, i.e. Lemma 3.2 open) and hr2 (two-square count r2 <= 4 Mn). Mn is not yet linked to Section42.R2 beyond hr2, and R = 24 sig m is stated, not derived from Jacobi |
| Conditional assembly (Section64) | odd m, all prime factors 3 mod 4, 64^4 <= 2m, plus hr2, h31, hJ (16 sig m <= abs Rmix(2m)) imply exist Good a, Good b with a + b = 2m | HAND-DERIVED: prop61_core times 24 sig m gives sum b_p < 16 sig m; then Sufficiency.sufficiency | none | LEAN-KERNEL, CONDITIONAL: Section64.euler_conditional and Section64.hJ_of_jacobi in Stage64.lean (merged: Stage63b + Sufficiency23 + FourSquaresMixed + Section64), GitHub run #25 (72f57c6), axioms [propext, Classical.choice, Quot.sound] only. Section42.Rmix = Sufficiency.Rmix and Section42.bp = Sufficiency.bp both closed by rfl. Hypotheses carried, NOT proved: h31 (Lemma 3.2 open), hr2 (two-square count), Jacobi |R(n)| = 24 sig m (hjac in hJ_of_jacobi). This is NOT Euler's conjecture |
| Two-square count, reductions (Stage66a) | |S u| <= |S(u/p^2)| for p = 3 mod 4 prime dividing u; |S u| <= |S(u/2)| for 2 | u; |S 1| = 4, where S u = integer pairs with a^2+b^2 = u | HAND-DERIVED | none | LEAN-KERNEL: TwoSq.inert_le, two_le, S1_card, GitHub run #31 (51a2684), standard axioms only. S is `noncomputable` (Finset.Icc on Z). Not hr2: no primes q = 1 mod 4, no Mq, R2, Mn |
| Two-square count, splitting (Stage66b) | |S(q t)| + |A inter B| = 2 |S t| for prime q and x^2+y^2 = q, A and B the images of S t under multiplication by x+yi and x-yi | HAND-DERIVED | none | LEAN-KERNEL: TwoSq.split_sum, run #31 (51a2684), standard axioms only. Counts nothing about A inter B yet (stage 66c) |
| Two-square overlap and closed form (Stage66c) | for prime q = 1 mod 4 with x^2+y^2 = q: q does not divide t gives |S(q t)| = 2 |S t|; |S(q(q s))| + |S s| = 2 |S(q s)|; q does not divide v gives |S(q^e v)| = (e+1) |S v| | HAND-DERIVED | none | LEAN-KERNEL: TwoSq.split_nodvd, split_dvd, closed_form, GitHub run #34 (4c2250c), standard axioms only. Does not mention Mq, R2 or Mn |
| Final conditional theorem (Section65) | for every n = 2 mod 4: exist Good a, Good b with a + b = n, given Hr2, H31, HJac (each universal over odd m with all prime factors 3 mod 4 and 64^4 <= 2m, except HJac over odd m) | HAND-DERIVED: analytic_range_of from Section64.euler_conditional + hJ_of_jacobi, then Euler1747.euler_1747_of_analytic_range | none | LEAN, CONDITIONAL: Section65.euler_1747_conditional in Stage65.lean (Stage64 + Euler1747 merged), GitHub run #27 (7955c9c), axioms [propext, Classical.choice, Quot.sound, Euler1747.allOk_true._native.native_decide.ax_1_1]. The native_decide axiom comes from the finite range n < 64^4 (compiler-trusted, not kernel-only) and stays even after Hr2, H31, HJac are discharged. Euler1747 #eval printed 43 and some 313, matching the paper |
| Hurwitz count equals FourSq.R (Stage68a) | for even n, the set of Hurwitz quaternions of norm n has ncard equal to (FourSq.R n).card, where FourSq.R is the integer four-square solution set restated from CatGT-side FourSq; Lipschitz count = R n for all n | HAND-DERIVED | none | LEAN-KERNEL: Section68.lipschitz_eq_R, Section68.hurwitz_ncard_eq_R (with HurwitzA.hurwitz_ncard_eq_lipschitz), fast run #5 (ec731b7), no sorry, no error, axioms [propext, Classical.choice, Quot.sound] only. This is a counting bridge only: it does not prove the Jacobi four-square formula and does not discharge HJac, which still needs Hurwitz Euclidean division and unique factorization |
| p | m case of H31 (Stage69a) | for m odd, p prime, p % 4 = 3, p ∣ m, and the hypothesis hmix (∀ m' odd, (Rmix (2m')).card = 16 σ(m')): bp p (2m)/(24σ(m)) ≤ 2/(p(p−1)) + (if 3 < p then τ(m)√m/(3σ(m)) else 0). Proof by coordinate division counting | HAND-DERIVED | none | LEAN-KERNEL: Section69.h31_dvd, bp_card, sig_ge_sq, Eset_eq_image, euler-stage66 run #7 (19a4e3e), no sorry, no error, axioms [propext, Classical.choice, Quot.sound] only for all four. It covers only the p ∣ m branch of H31 and takes hmix as a hypothesis (derivable from HJac + FourSq.mixed_count, not yet done here). It does NOT cover p ∤ m (p = 3 and p > 3), which stays inside H31 |
| Euler 1747 for n = 2 mod 4 conditional on H31ndvd and HJac only (Stage70) | H31ndvd is H31 restricted to primes p = 3 mod 4 NOT dividing m (same bound, same side conditions). Theorem: H31ndvd and HJac imply Euler's conjecture for n = 2 mod 4. Route: hmix_of_hjac (HJac and FourSq.mixed_count give |Rmix(2m)| = 16 sigma(m) exactly), then Section69.h31_dvd handles p dividing m, so H31ndvd plus HJac gives H31, then Section65.euler_1747_of_H31_HJac | HAND-DERIVED | none | LEAN-KERNEL: Section70.hmix_of_hjac, h31_of_ndvd, euler_1747_of_H31ndvd_HJac and Section69.h31_dvd, integration run #3 (commit 4302767, 23m), no sorry, no error. Axioms: hmix_of_hjac, h31_of_ndvd, h31_dvd [propext, Classical.choice, Quot.sound]; the final theorem [propext, Classical.choice, Quot.sound, Euler1747.allOk_true._native.native_decide.ax_1_1] (native_decide on the finite range n < 64^4, as before). Remaining hypotheses are exactly H31ndvd (p = 3 and p > 3 with p not dividing m) and HJac (needs Hurwitz Euclidean division and unique factorization). Linter warnings in the older Stage67 code (unreachable tactic) are unchanged and are not errors |
| Hurwitz covering lemma (Stage71a) | for every x in Q^4 there is q with all coordinates integers or all in Z + 1/2 and sum (x_i - q_i)^2 < 1. Proof: round each coordinate (error at most 1/2, square at most 1/4); if some error is below 1/2 the sum is below 1, otherwise every x_i is in Z + 1/2 and q = x | HAND-DERIVED | none | LEAN-KERNEL: Section71.cover, euler-stage66 run #9 (commit 143a765), no sorry, no error, axioms [propext, Classical.choice, Quot.sound] only; one deprecation warning for push_neg, harmless. This is the rounding step only: it does not define the Hurwitz order as a ring, prove it closed under multiplication, or prove Euclidean division, and does not discharge HJac |
| Hurwitz division with remainder, approximate form (Stage71b) | for rational quaternions a, b with b != 0 there is q (Hurwitz coordinates) with N(a - q b) < N(b). Proof: apply the covering lemma to a b^-1, then a - q b = (a b^-1 - q) b and N is multiplicative. NOT closure of the Hurwitz order under multiplication, NOT unique factorization, NOT HJac | HAND-DERIVED | none | LEAN-KERNEL: Section71b.hur_div_approx, euler-stage66 run #12 (commit e83f666), axioms [propext, Classical.choice, Quot.sound], no sorry |
| Hurwitz lattice closed under multiplication, addition, negation (Stage71c) | for rational quadruples that are all integers or all in Z + 1/2, the Hamilton-product formulas (ae-bf-cg-dh, af+be+ch-dg, ag-bh+ce+df, ah+bg-cf+de) again give such a quadruple; also sums, negatives, and 1. Proof: split on parity of S = p+q+r+s (mixed case) or T = p+..+t (half x half); all four components land in the same class. NOT proved here: that these formulas are Mathlib's Quaternion Q multiplication (done in Stage71d), a bundled Subring, unique factorization, HJac | HAND-DERIVED | none | LEAN-KERNEL: Section71c.H_mul, H_add, euler-stage66 run #13 (commit 29fe827), axioms [propext, Classical.choice, Quot.sound], no sorry |
| Euclidean division in the Hurwitz order, left-quotient form (Stage71d) | for rational quaternions a, b whose coordinates are Hurwitz quadruples, b not zero: there is q with Hurwitz coordinates such that a - q b has Hurwitz coordinates and N(a - q b) < N(b). Proof: Stage71b gives q with N(a - q b) < N(b); q b is Hurwitz by Stage71c identified with Mathlib's product via the four component identities; a - q b = a + (-(q b)) is Hurwitz by H_add, H_neg. NOT proved: a bundled Subring or EuclideanDomain instance (the order is non-commutative), unique factorization of primitive elements, Jacobi's count, HJac. Note: some fallback alternatives in the component-identity proofs are unused (linter warnings only) | HAND-DERIVED | none | LEAN-KERNEL: Section71d.hurwitz_euclid, euler-stage66 run #15 (commit 93274f7), axioms [propext, Classical.choice, Quot.sound], no sorry |
| Step A: no half-integer Hurwitz numerators of even norm (HurwitzStepA) | for even n, the set of numerators u (entries all even or all odd, sum of squares 4n) has the same ncard as the set of integer 4-tuples of sum of squares n. Proof: four odd squares sum to 4 mod 8 but 4n = 0 mod 8 for even n, so every such u is all-even, u = 2x. This is a statement about integer numerator tuples, NOT about the Hurwitz ring, and NOT r4(2m) = 24 sigma(m) | HAND-DERIVED | none | LEAN-KERNEL: HurwitzA.hurwitz_ncard_eq_lipschitz, euler-stage66 run #17 (commit 8c36808), axioms [propext, Classical.choice, Quot.sound], no sorry |
| Exactly 24 Hurwitz quadruples of norm 1 (Stage72a) | the set of rational quadruples that are all integers or all in Z + 1/2 with sum of squares 1 has ncard 24. Proof: numerators u = 2x are bounded by 2, the finite set of numerators is counted by decide +kernel, and the count is transported through the injective map u -> u/2. NOT proved: that these 24 are the units of the Hurwitz order (inverse = conjugate), nor any count for other norms. The 8 + 16 split was hand-derived, not separately formalized | HAND-DERIVED | none | LEAN-KERNEL: Section72a.units_count, euler-stage66 run #17 (commit 8c36808), axioms [propext, Classical.choice, Quot.sound], no sorry; U is marked noncomputable (decidability instance), linter warnings about unused fallback tactics only |
| Right-sided Euclidean division in the Hurwitz order (Stage73a) | for rational quaternions a, b whose coordinates are Hurwitz quadruples, b not zero: there is q with Hurwitz coordinates such that a - b q has Hurwitz coordinates and N(a - b q) < N(b). Proof: apply Stage71d (hurwitz_euclid) to the conjugates star a, star b; star is an anti-automorphism (star_mul, star_sub, star_star) that preserves the norm and Hurwitz coordinates (QH_star, normSq_star'). NOT proved: the divisor lemma (hand-derived in the project note, not in Lean), principal right ideals as a bundled statement, the count 24(p+1), HJac | HAND-DERIVED | none | LEAN-KERNEL: Section73a.hurwitz_euclid_right, euler-stage66 run #19 (commit f54689e), axioms [propext, Classical.choice, Quot.sound], no sorry; linter warnings about unused fallback tactics only |
| Hurwitz algebra basics (Stage73b) | components of the quaternion product and star; 1 is Hurwitz; a Hurwitz element of norm 1 has a Hurwitz two-sided inverse (its conjugate) | LEAN-KERNEL, run #22, standard axioms | Stage73b.lean (unit_inv, QH_one, four_normSq_nat) | feeds Stage73d/e |
| Hurwitz norm is a natural number (Stage73c) | for QH x, normSq x is a natural number (integer coordinates: sum of squares; half-integer: sum of p^2+p plus 1) | LEAN-KERNEL, run #25, standard axioms | Stage73c.lean (normSq_nat) | feeds min_gen |
| Right ideals of H are principal; generators (Stage73d) | a nonzero right ideal (predicate: Hurwitz, closed under subtraction and right multiplication by Hurwitz) is gH for a minimum-norm g (uses hurwitz_euclid_right); two generators of one ideal differ by a right unit; g*u generates the same ideal for a unit u | LEAN-KERNEL, run #25, standard axioms | Stage73d.lean (min_gen, gens_unit, unit_gen_mem) | feeds Stage73e |
| 24 units and 24 generators (Stage73e) | {u : Quaternion Q | QH u and normSq u = 1} has 24 elements (Stage72a count transported); every principal right ideal gH, g != 0, has exactly 24 generators | LEAN-KERNEL, run #27, standard axioms | Stage73e.lean (units_QH_count, gens_count) | next: reduction mod p, p+1 right ideals of norm p, recurrence h(n)=(p+1)h(n/p)-p h(n/p^2) (see DERIVATION-hjac doc) |
| Final theorem with Hr2 discharged (Stage67) | for every n = 2 mod 4: exist Good a, Good b with a + b = n, given only H31 and HJac | HAND-DERIVED: euler_1747_conditional applied to Section65.hr2 | none | LEAN, CONDITIONAL: Section65.euler_1747_of_H31_HJac (h31 : H31) (hjac : HJac), integration run #1 (747ddd5) green, no sorry, no error. Axiom list, read in full from integration run #2 (ec731b7, run 44148034557, which printed the continuation lines): [propext, Classical.choice, Quot.sound, Euler1747.allOk_true._native.native_decide.ax_1_1]. The native_decide axiom comes from the finite range n < 64^4 (compiler-trusted, not kernel-only), the same as for Section65.euler_1747_conditional; it stays after H31 and HJac are discharged. The remaining hypotheses are exactly H31 and HJac |
| Prop 3.1 | b_p/R <= 2/(p(p-1)) + [p>3] tau sqrt m / (3 sigma) | COMPUTED: 3,059 (m,p) cases, 0 violations, one equality case (m=7, p=3) | audit_prop31.py | LEAN: needs Hurwitz order + finite quotient + Lemma 3.2. Not feasible near-term |
| Lemma 3.2 | \|\|T_m\|\| <= tau(m) sqrt m on {1,chi}^perp | COMPUTED: 82 instances (22 + 60), 0 violations. m=1 is an EQUALITY (ratio exactly 1, trivial: T_1 = identity) and is listed separately, not counted in the worst ratio. Worst NONTRIVIAL ratios: 0.8752 (p=7, m=47), 0.9156 (p=11, m=31), 0.9764 (p=19, m=59), 0.9517 (p=23, m=53), 0.9820 (p=31, m=5; largest nontrivial ratio seen), all from a separate sweep of odd m <= 61 with p not dividing m, 0 violations (these sweeps overlap the 82 listed above in part; distinct-instance count not established); earlier p=3 partial run | audit_lemma32.py | General Lean proof OPEN: the full spectral bound needs Jacquet-Langlands and weight-two Ramanujan-Petersson (Deligne), neither in Mathlib. The two exceptional modes (T_m 1 = sigma(m) 1, T_m chi = (m/p) sigma(m) chi) are a finite-group statement that could be formalized separately. Hecke identification (3.5) and "exactly {1,chi}" are READ only. Another assistant reports seven exact checks at p=7; not reproduced or merged with our 22 |
| Lemma 4.1 | Nmix(t) <= 2(t+1) | LEAN-KERNEL (integer t): Section4.Nmix_le in Lemma41.lean, standard axioms only, GitHub elementary run #2 green; also COMPUTED for t in [0,4000] | Lemma41.lean, audit_lemma4.py | real-t reduction to floor not formalized |
| Lemma 4.2 | (1/R) sum_{p>P} b_p <= (4/3) M(n) [ ... ] | COMPUTED: 1,164 tests, 0 violations, worst lhs/rhs 0.442 | audit_lemma4.py | LEAN-KERNEL, CONDITIONAL: Lemma42.lean (Section42.bp_le_16: bp <= 16 M (n/(p*p)+1); bp_zero: bp = 0 when n < p*p; lemma42: the summed (4.1) over p with p*p <= n), standard axioms only, GitHub elementary run #12 (commit 19411d9). Axiom list does NOT show the hypotheses it takes: hr2 (two-square count r2(u) <= 4M for 1 <= u <= n in the box, not in Mathlib, not proved) and hR (R >= 12n, i.e. Jacobi, not proved) |
| Lemma 5.1 | tau m / sigma <= (23/10) m^(1/5); M(n) <= (11/5) n^(1/5) | COMPUTED: C1^5, C2^5 exact match with the paper's fractions | audit_numbers.py | FIRST BOUND LEAN-KERNEL: Section51.lemma51_first in Lemma51.lean: tau(m) m / sigma(m) <= (23/10) m^(1/5) for m > 0 with every prime divisor = 3 mod 4 (the Lemma 2.1 situation), tau and sigma = Mathlib's sigma 0 and sigma 1; standard axioms only, GitHub elementary run #14 (commit 90efc43). Proved via the multiplicative function F(m) = tau^5 m^4 / sigma^5 <= 183143120027364343/2849934139195392 (= C1^5; Section51.tau_sigma_pow5) and a real fifth root. SECOND BOUND LEAN-KERNEL (GitHub elementary run #19, commit 285cc36, standard axioms only): Section62.Mn_le in Stage62a.lean: Mn n := sup over 1<=u<=n of Mq u (Mq u = product of (e+1) over primes q = 1 mod 4 with q^e || u), Mn n <= (11/5) n^(1/5), via Mq_pow5 (Mq u^5 * 160225 <= 7962624 u). It does NOT prove r2(u) <= 4 Mq(u) (two-square formula, not in Mathlib), so Mn is not yet linked to Section42.R2. LocalFactors.lean (maximisation, run #5, #9) is used by the first bound |
| Lemma 5.2 (5.2) | count of p in P3, 3<p<=t, <= 2t/15 + 1 | LEAN-KERNEL: Section5.prime_count_bound in Lemma52.lean (15*count <= 2t+15), standard axioms only, GitHub elementary run #4 green; also COMPUTED up to 3e6 | Lemma52.lean, audit_numbers.py | (5.3), (5.4) still open |
| (5.3) | sum_{p>P} 1/p^2 <= 2/(15P) + 2/P^2 | LEAN-KERNEL: Section5.prime_tail in Lemma52.lean (discrete partial summation), standard axioms only, GitHub elementary run #8; also COMPUTED | Lemma52.lean, audit_numbers.py | done |
| (5.4) | 2 sum 1/(p(p-1)) < 21/50 | LEAN-KERNEL: Section5.five_four in Lemma52.lean (sum over primes p = 3 mod 4, 3 < p, in the paper's form, using prime_tail for the tail), standard axioms only, GitHub elementary run #9 green; arithmetic also COMPUTED (partial sum 0.20685 + tail 0.002825 < 0.21) | Lemma52.lean, audit_numbers.py | done |
| Prop 6.1 | n = 2m >= 64^4 implies n in A + A | COMPUTED: the rational upper bound from (6.1) and (6.2) is 21235493/33177600 < 2/3 (the paper replaces X-dependent terms by bounds valid for X >= 64); exact match; real-valued bound 0.6337 at X=64. The final arithmetic compiled in Section6Arithmetic.lean (GitHub, standard axioms) | audit_numbers.py | LEAN conditional on Prop 3.1 and (2.1) is feasible and is the useful next target (see 3) |
| Lemma 7.1 | eps_j = 1 iff 4j+1 in A | PARTLY LEAN: `goodB_iff` (Bool test = membership in A) is proved; the count 43 and last element 313 come from #eval and an independent sieve, not from a theorem | Euler1747.lean `goodB_iff`, `cands` | euler_finite only needs candidates in A, not list completeness |
| Prop 7.2 | every n = 2 mod 4, n < 64^4, is a+b with min <= 313 | LEAN-NATIVE | `euler_finite`, run on GitHub (10m49s) and on a Mac. Axiom list includes the native_decide axiom | a kernel-only version would need a faster certified checker |

## 2. Branch map: every place the proof splits into cases

| Where | Branch | What differs | Tested? |
|---|---|---|---|
| Lemma 2.1 | m has a prime factor = 1 mod 4 vs none | peel off g in A and induct (strong induction on m) | LEAN: yes, in euler_1747_of_analytic_range |
| Section 2 | each prime p in P3 | uses "-1 is a non-residue mod p" | READ |
| Prop 3.1 | p does not divide m | spectral estimate via T_m on Y_p | COMPUTED (all tested cases) |
| Prop 3.1 | p divides m, p^2 does not divide m | b_p = 0 exactly | COMPUTED: 349 cases, 0 failures |
| Prop 3.1 | p^2 divides m | b_p = 16 sigma(m/p^2) exactly, and b_p/R <= 2/(3 p^2) | COMPUTED: 106 and 596 cases, 0 failures |
| Prop 3.1 / (3.8) | p = 3 | mu_p = 1, second term vanishes, bound is 1/3 | COMPUTED: 345 cases, 0 failures; equality at m=7 |
| Prop 3.1 / (3.8) | p > 3 | extra term tau sqrt m / (3 sigma) | COMPUTED |
| Lemma 3.2 | one-dimensional automorphic reps vs the rest | 1-dim reps lie in span{1, chi_p}; the rest transfer by Jacquet-Langlands to weight 2 and are bounded by Deligne | tested only through the outcome (eigenvalues of T_m); the identification is READ and unverified. A second assistant's argument for "exactly {1, chi}" looks right to me but is unverified |
| Section 4 / Lemma 4.2 | prime p divides the first coordinate pair vs the second | factor 2 in 16 M(n)(n/p^2+1) | READ + COMPUTED through Lemma 4.2 |
| Lemma 5.1 | prime < 32 vs >= 32 | for >= 32 each local factor <= 1 because e+1 <= 2e <= p^(e/5) | COMPUTED: the table of maximizing e for the 6 primes in P3 and 4 primes = 1 mod 4 |
| Lemma 5.2 | the 8 residue classes mod 60 | S = {7,11,19,23,31,43,47,59}; p = 3 handled separately | COMPUTED up to 3e6 |
| Prop 6.1 | small primes p <= P = 2X vs large p > P | (6.1) vs (6.2), then add | COMPUTED: both parts and the sum |
| Prop 6.1 | the range X >= 64 | three numeric side bounds (4/9, 5/4, 1/64) | COMPUTED |
| Section 7 | n < 64^4 vs n >= 64^4 | finite certificate vs analytic | LEAN-NATIVE for the finite side |
| Section 7 | i <= k in the existence of (i, k-i) | the paper uses i <= k; an earlier note of mine wrongly said i < k | corrected |
| Proof of Thm 1.1 | 2m0 >= 64^4 vs less | Prop 6.1 vs Prop 7.2 | LEAN: in euler_1747_of_analytic_range |
| Theorem scope | only n = 2 mod 4 | other residues are not covered by this paper | n/a |

## 3. What "every lemma in Lean" can honestly mean

1. **Feasible, elementary, finite:** Lemma 4.1, (2.3) sufficiency, Lemma 5.1, Lemma 5.2 with (5.3) and (5.4), the final arithmetic of Prop 6.1, and the reduction statements. These are the bulk of the numbered items.
2. **Large but standard:** Jacobi's count (2.1) and the Hurwitz order is Euclidean (JACOBI_PLAN.md, steps A to C).
3. **Not possible today:** Lemma 3.2 and therefore Prop 3.1. They need the Jacquet-Langlands correspondence and Deligne's Ramanujan bound, neither of which is in Mathlib. This is the real boundary: no amount of formalizing sections 4 to 6 removes it.

**The sharpest honest target:** replace the single hypothesis `AnalyticRange` by the one input that is actually deep, Prop 3.1, taken as a hypothesis (together with (2.1)). Then formalize Lemma 4.1, 4.2, 5.1, 5.2 and Prop 6.1 around it. The Lean theorem would read: Euler's conjecture follows from Prop 3.1 and Jacobi's count. That shrinks the unproved part to the spectral estimate and makes everything else kernel-checked.


## Hypothesis discharge table (Section65.euler_1747_conditional)

Which checked declaration discharges each hypothesis. Updated 2026-11-17. A row says DISCHARGED only when a declaration exists, compiled in a named run, whose statement (read, not just its axiom list) is the hypothesis for every m required.

| Hypothesis | Meaning | Discharged by | Status |
|---|---|---|---|
| Hr2 | card (R2 (2m) u) <= 4 * Mn (2m) for 1 <= u <= 2m | Section65.hr2 (Section66e.hr2_all) | PROVED. Stages 66a-66e, kernel-checked in the euler-stage66 chain (Stage81 run #42 and dev run #5 include it). Superseded earlier status text: pieces in runs #31/#34, Stage66d untested. |
| H31 | Prop 3.1 for p <= Pn (2m) | Section83.h31ndvd_of | PARTLY PROVED. p = 3 (p not dividing m): Section83.bp3 and Section82b.bound3, b_3(2m) <= 8 sigma(m), kernel-checked in Stage83 (dev run #5), standard axioms only. Section83.euler_1747_of_H31gt3 reduces Euler 1747 (n = 2 mod 4) to H31gt3 alone (p > 3, p not dividing m); axioms: standard plus native_decide for the finite range. REMAINING OPEN: H31gt3. Needs Lemma 3.2: Jacquet-Langlands and weight-2 Ramanujan-Petersson, not in Mathlib. Earlier note:  Needs Lemma 3.2: Jacquet-Langlands and weight-2 Ramanujan-Petersson, not in Mathlib. Bridge.pointwise_of_quadform (run #17) only takes the quadratic-form bound hquad as a hypothesis |
| HJac | card (FourSq.R (2m)) = 24 * sig m for odd m | Section80.hjac | PROVED in Lean, run #41 (Stage80a); plugged into Stage70 as Section81.hjac, run #42: propext, Classical.choice, Quot.sound only. Route: Hurwitz order, right ideals Ik (Stage75b/76), key uniqueness/existence (76a/76b), finiteness of Hn (77a), per-key count ncard_Ik_Hn, count_pairs, recur (78a), sg_hecke and h_eq (79a), numerators<->quaternions and norm doubling (80a). Integration with Stage70 done in Stage81 (run #42) |
| 74a-74c | Hurwitz order setup, reduction mod p (red, psi, det_red, red_ker) | Section74b etc. | Kernel-checked in earlier green runs (standard axioms); ledger detail not itemized here |
| 75a, 75b | Hn finite sets, norm doubling (Section75a.double_card); Ik, Ik_ideal, Ik_not_pH, gen_exists | see names | Kernel-checked, run #34 and earlier (standard axioms) |
| 76a, 76b | key_unique, key_exists; Ik_unique, Ik_existsUnique | Section76a/76b | Kernel-checked, runs #35 and #37 |
| 77a | bnd, repr, Hn_finite | Section77a | Kernel-checked, run #37 |
| 78a | ncard_Ik_Hn, count_pairs, zero_count, recur: (p+1)h(m) = h(pm) + [p|m] p h(m/p) | Section78a/b/c | Kernel-checked, run #41 |
| 79a | sg_hecke, h_one, h_eq: h(m) = 24 sg m for odd m | Section79a/b | Kernel-checked, run #41 |
| 80a | num_card, hjac | Section80 | Kernel-checked, run #41; axioms propext, Classical.choice, Quot.sound |
| 81 | Section81.hjac : Section65.HJac; euler_1747_of_H31ndvd | Stage81 | Kernel-checked, run #42 (24m33s, no sorry). Section81.hjac: propext, Classical.choice, Quot.sound. euler_1747_of_H31ndvd: those plus Euler1747.allOk_true._native.native_decide.ax_1_1 (finite range). H31ndvd remains the open hypothesis |

Trust note: even with all three discharged, the finite range (Euler1747.euler_finite) rests on native_decide, so the final theorem would still list the native_decide axiom unless the 4,194,304-case check is redone by a kernel-checked method.

| 82a, 82b | mod-3 fibres: unit_inj, unit_surj, fib_eq; bound3 | Section82a, Section82b | Kernel-checked, dev runs #2 and #3, standard axioms only |
| 83 | bp3, h31ndvd_of, euler_1747_of_H31gt3 | Section83 | Kernel-checked, dev run #5 (Stage83). H31gt3 is the one open hypothesis |


Status 2026-11-18: HJac proved (Section80.hjac, run #41; Section81.hjac, run #42). Hr2 proved (Section65.hr2). H31 reduced to H31gt3 (Section83.euler_1747_of_H31gt3, dev run #5): the only mathematical hypothesis left is Prop 3.1 for primes p > 3 with p not dividing m. Routes to it: Lemma 3.2 (Jacquet-Langlands + Ramanujan-Petersson, not in Mathlib); the one-vector bound <h_p, T_m h_p> <= B(m)||h_p||^2 suffices for the existing bridge; a direct count of bad representations is another possible route; none proved. The reduction does not show every route needs the full operator-norm theorem.
Trust note (still applies to every final theorem): the finite range n < 64^4 uses native_decide, axiom Euler1747.allOk_true._native.native_decide.ax_1_1, not only kernel checking.
| Hybrid budget (conditional, not Lean) | for 1/2 <= beta < 3/5, C = 1, cutoff P(n) = floor(2 n^((1-beta)/2)): the aggregate inequality of Sufficiency.sufficiency follows from hypothesis (H) for all n >= n0 | euler/hybrid-budget/certify_budget.py (exact Fractions, rerun identical) | CONDITIONAL. n0 = 64^4 at beta = 1/2 (that is H31gt3); 10^11 at beta = 0.55 (extra interval (64^4, 10^11]: 24,995,805,696 integers = 2 mod 4 before the factor reduction, uncertified). (H) is NOT proved for any beta < 1. No Lean for the moving-cutoff assembly. |


## Hecke chain on Y_p (layer A, StageA4a to StageA4k)

Added 2026-11-20. Every row: Lean-kernel checked by the "Euler layer A (latest stage)" workflow (compile, no ": error", no sorry, axiom report present, axioms limited to propext, Classical.choice, Quot.sound), conclusion success on the commit named. None of these rows is Prop 3.1 or H31gt3. The operators are on functions on Y_p = PGL2(F_p) / Gamma_p (Gamma_p of order 12, the image of the Hurwitz units); U_n is the sum over Hurwitz quaternions of norm n, T_n = U_n / 24.

| Stage | Statement | Declaration | Commit | Status |
|---|---|---|---|---|
| A4b | T_m self-adjoint for the counting inner product | SectionA4b.Tm_adjoint | b6704ff | Kernel-checked |
| A4c | weighted Hecke counting identity on Hn | SectionA4c.hecke_count | 80a3483 | Kernel-checked, CI green |
| A4d | the same sum over the full norm-l family equals 24 times the right side | SectionA4d.hecke_U | 3693f32 | Kernel-checked, CI green |
| A4e | U_m U_l = 24 (U_lm + l U_m/l), l prime, p not dividing l or m | SectionA4e.hecke_Yp | 53c178c | Kernel-checked, CI green |
| A4f | U_l and U_m commute, l prime | SectionA4f.U_comm | 38b8191 | Kernel-checked, CI green |
| A4g | T_m T_l = T_lm + l T_m/l; T_m T_l = T_l T_m | SectionA4g.Tn_rel, Tn_comm | e22e0fb | Kernel-checked, CI green |
| A4h | U_1 = 24 id, T_1 = id; T_m T_n = T_n T_m for odd n | SectionA4h.U_one, Tn_one, comm_all | 80c88e6 | Kernel-checked, CI green |
| A4i | T_mn = T_m T_n for gcd(m, n) = 1, n odd | SectionA4i.mult | 2044ae4 | Kernel-checked, CI green |
| A4j | T_m 1 = sigma(m) 1, odd m prime to p (input: Section79b.h_eq, copied from Stage80a) | SectionA4j.Tn_const | 827a770 | Kernel-checked, CI green |
| A4k | T_m chi = (m/p) sigma(m) chi, chi the quadratic character of det on Y_p | SectionA4k.Tn_chi | 09638fd | Kernel-checked, CI green (run 44646584114) |

Hand derivations behind these rows are in A4C_PLAN.md (including its Correction section: one generator per key is not right-stable, so the full norm-l family and the factor 24 are needed).

What this chain does NOT establish. (1) Lemma 3.2, the bound ||T_m|| <= tau(m) sqrt m on the orthogonal complement of span{1, chi}: it needs Jacquet-Langlands and the weight-2 Ramanujan-Petersson bound, neither in Mathlib. The two eigenvalue rows (A4j, A4k) are the two exceptional modes only. (2) Prop 3.1 and H31gt3, which remain the one open hypothesis of Section83.euler_1747_of_H31gt3. (3) Even n for the relations that need a Hecke prime (those use 2 invertible mod l). (4) That chi is nonzero or distinct from the constant function. The finite range n < 64^4 still rests on native_decide, as stated above.


## Layer ED: H31gt3 from HPrime (ED/ folder)

Added 2026-11-21. Files ED/EDa1, EDa3 to EDa9, EDb1 to EDb9 compiled one by one against StageA4o and Stage83cut (Stage83 with the namespaces it shares with StageA4o dropped); each returned code 0 with no sorry. Axiom report on the final theorem: propext, Classical.choice, Quot.sound and Euler1747.allOk_true._native.native_decide.ax_1_1. ED/EDa2.lean is unused scratch containing a sorry and is not imported. Compiled in the cloud workspace; not yet run by CI.

| Stage | Statement | Declaration | Status |
|---|---|---|---|
| EDa1 | |PGL2(F_p)| = p(p^2-1) | EDa1.card_PGL2_eq | Compiled, standard axioms |
| EDa9 | 2 |O_p| <= p+1 | EDa9.card_OK_Kp_le | Compiled, standard axioms |
| EDb6 | alpha = x(1+i)^-1 is injective into Q_m | EDb6.alpha_inj, alpha_mem | Compiled, standard axioms |
| EDb7 | b_p(2m) <= #{alpha in Q_m : rho(alpha) in K_p} | EDb7.bp_le_S | Compiled, standard axioms |
| EDb8 | HPrime (Lemma 3.2 for primes, p = 3 mod 4, p > 3) implies Section83.H31gt3 | EDb8.H31gt3_of_hprime | Compiled; conditional on HPrime |
| EDb9 | HPrime implies Euler's conjecture for n = 2 mod 4 | EDb9.euler_1747_of_hprime | Compiled; conditional on HPrime plus native_decide for n < 64^4 |

What this does NOT establish. HPrime itself (Lemma 3.2 for primes) is unproved and not in Mathlib; it needs the Brandt/Eichler identification with S_2(Gamma_0(p)), Eichler-Shimura and the Weil bound. If HPrime were false for an admissible (p, l) the theorem is vacuous. The hypothesis is restricted to p = 3 mod 4, p > 3, which is exactly the range H31gt3 itself quantifies over (p = 3 mod 4, p not dividing m), so nothing further is lost in the reduction. The finite range still rests on native_decide.


## Layer EDc: the Chebyshev (2.04) route, and what is and is not proved about HPrime204Restricted

Added 2026-11-24. Each module compiled in CI on pinned Lean 4.32.0 and Mathlib (rev 81a5d257); the gate fails on any `: error`, any `sorry` in the EDc modules, or any axiom outside {propext, Classical.choice, Quot.sound} in the gated theorems.

| Stage | Compiled statement | Declaration | Tested commit / run | Status |
|---|---|---|---|---|
| EDc2 | `EDb8.HPrime -> EDcDefs.HPrime204Restricted` (bound 2 sqrt(l) implies the relaxed (51/25) sqrt(l), primes l = 3 mod 4) | `EDc2.hprime204_of_hprime` | d35244f, Actions run 45498404409 (Euler EDc2), 21m 12s | Compiled; axioms [propext, Classical.choice, Quot.sound]. An IMPLICATION: it assumes HPrime. |
| EDc2 | `EDcDefs.HPrime204Restricted -> EDcDefs.H31gt3A` (the A-shaped H31gt3, tau(m) replaced by Amaj (51/50) m) | `EDc2.H31gt3A_of_hprime204` | d35244f, run 45498404409 | Compiled; axioms [propext, Classical.choice, Quot.sound]. An IMPLICATION: it assumes HPrime204Restricted. |
| EDc3 | for every admissible n and every f in L^2(Y_p): `||Tl n f|| <= sigma(n) * ||f||`, no hypothesis | `EDc3.Tl_norm_le` | 2609aaf, Actions run 45505211132 (Euler EDc3), 2m 21s | Compiled; axioms [propext, Classical.choice, Quot.sound]. UNCONDITIONAL. |
| EDc3 | for a prime l with Adm p l and every f: `||Tl l f|| <= (l + 1) * ||f||` | `EDc3.Tl_prime_norm_le` | 2609aaf, run 45505211132 | Compiled; axioms [propext, Classical.choice, Quot.sound]. UNCONDITIONAL. |
| EDc3 | helpers: `sq_norm_sum_le` (Cauchy-Schwarz for a finite complex sum), `U_sq_le` and `Tn_sq_le` (pointwise Cauchy-Schwarz for U_n and T_n = U_n / 24), `sg_prime` (sigma(l) = l + 1) | `EDc3.*` | 2609aaf | Compiled; each is a dependency of the two theorems above, so its axioms are contained in theirs. |

Proof of EDc3 (Schur test), on declarations already checked in StageA4o: `U_mk` writes U_n f at a coset as a sum over the 24 sigma(n) Hurwitz elements of norm n; Cauchy-Schwarz gives |T_n f(y)|^2 <= sigma(n) T_n(|f|^2)(y); summing over Y_p with `Tl_symm` (self-adjoint) and `T_n 1 = sigma(n) 1` (`Tn_const`) gives ||T_n f||^2 <= sigma(n)^2 ||f||^2.

What is proved about HPrime204Restricted. Nothing about its conclusion. HPrime204Restricted says: for every prime p = 3 mod 4 with p > 3, every prime l = 3 mod 4 with Adm p l, and every f orthogonal to span{1, chi} in L^2(Y_p): ||T_l f|| <= (51/25) sqrt(l) ||f||. EDc3 proves only ||T_l f|| <= (l + 1) ||f||, which holds for ALL f and is strictly weaker: (l + 1) > (51/25) sqrt(l) for every prime l >= 3 (at l = 3, 4 against about 3.53). It therefore discharges HPrime204Restricted for no (p, l). EDc2 is implications only. Self-adjointness, the eigenvalues on 1 and chi, multiplicativity and the prime-power recursion (`Tl_symm`, `Tl_one_eig`, `Tl_chi_eig`, `Tl_mul`, `Tl_rec`, StageA4o) are the elementary part and are checked.

What is still ASSUMED, exactly. The size of the eigenvalues of T_l on the orthogonal complement of span{1, chi}. By Jacquet-Langlands these are Hecke eigenvalues a_l of weight-2 cusp forms with trivial character and level dividing 2 p^2, and the missing input is |a_l| <= 2 sqrt(l) for primes l not dividing 2p (Eichler-Shimura plus Weil/Deligne). Mathlib has neither Jacquet-Langlands nor Ramanujan-Petersson. HPrime204Restricted is OPEN; the remaining gap is the factor from (l + 1) down to (51/25) sqrt(l).

Housekeeping. The CI summary prints the EDc3 and EDc2 last axiom line twice (the gate's `grep -A2` captures the next report); cosmetic. EDc2.lean.bak is untracked in the working copy and has not been compared with the tracked file.


## Layer EDc, continued: EDc4, EDc4b, EDc5 (the eigenvalue-level hypothesis RPEigen)

Added 2026-11-25. Same CI gate as above. RPEigen is OPEN and not proved in this development; every theorem below is an implication from it.

| Stage | Compiled statement | Declaration | Tested commit / run | Status |
|---|---|---|---|---|
| EDc4 | spectral reduction: for a symmetric T on a finite-dimensional complex inner product space with every real eigenvalue bounded by B (B >= 0), `||T f|| <= B ||f||` | `EDc4.norm_le_of_eigen_bound` | acb5161, Actions run 45516998200 (Euler EDc4), 14m 41s | Compiled; axioms [propext, Classical.choice, Quot.sound]. UNCONDITIONAL linear algebra. |
| EDc4 | `EDc4.RPEigen -> EDcDefs.HPrime204Restricted` | `EDc4.hprime204_of_rpeigen` | acb5161, run 45516998200 | Compiled; axioms [propext, Classical.choice, Quot.sound]. An IMPLICATION: it assumes RPEigen. |
| EDc4b | the same spectral lemma, plus `norm_le_on_invariant` (the bound on an invariant submodule) | `EDc4b.norm_le_of_eigen_bound`, `EDc4b.norm_le_on_invariant` | 641250d, run 45517469683 (Euler EDc4b) | Compiled; axioms [propext, Classical.choice, Quot.sound]. UNCONDITIONAL. |
| EDc4b | `EDc4b.RPEigen -> EDcDefs.HPrime204Restricted`; a second elaboration route with its own copy of RPEigen (same statement as EDc4.RPEigen) | `EDc4b.hprime204_of_rpeigen` | 641250d, run 45517469683 | Compiled; axioms [propext, Classical.choice, Quot.sound]. An IMPLICATION. Cross-check of EDc4, not a stronger result. |
| EDc5 | `EDc4.RPEigen -> EDcDefs.H31gt3A`, composition of `EDc4.hprime204_of_rpeigen` and `EDc2.H31gt3A_of_hprime204` | `EDc5.H31gt3A_of_rpeigen` | 641250d, run 45517469709 (Euler EDc5), importing EDc4 as of 641250d | Compiled; axioms [propext, Classical.choice, Quot.sound]. An IMPLICATION. No new mathematics. |

RPEigen (EDc4), exactly. For every p (Fact prime) with p = 3 mod 4, p > 3, h2, xs, ys, hxy as in HPrime204Restricted, every prime l = 3 mod 4 with Adm p l, every real mu and every nonzero f in L^2(Y_p) with <1, f> = 0, <chi, f> = 0 and T_l f = mu f: |mu| <= 2 sqrt(l). The binders match HPrime204Restricted line for line.

Earlier failures, classified separately (elaboration errors, not mathematical failures).
- Euler EDc4 on ff2ff49 (run 45508964617): type mismatch at EDc4.lean:122:66, a hand-written type for the restricted symmetry fact. Fixed in 4e322fc.
- Euler EDc4 on 4e322fc (run 45513047458): EDc4.lean:135, the subspace type of the spectral lemma call could not be determined. Fixed in acb5161.
- Euler EDc5 on 9c17cf0 (run 45515356276): DEPENDENCY failure, the same EDc4.lean:135 error compiled inside its chain. It never reached EDc5's own theorem and does not validate or refute it. EDc5's validating run is 45517469709 on 641250d.

What is still assumed, exactly. RPEigen. Its content: (1) the Jacquet-Langlands identification of the eigenvalues of T_l on {1, chi}^perp with Hecke eigenvalues a_l of weight-2 cusp forms (trivial character, level dividing 2 p^2, Hecke normalisation T_l 1 = (l + 1)); (2) the bound |a_l| <= 2 sqrt(l) (Eichler-Shimura plus Weil/Deligne); (3) the component count excluding exceptional constituents beyond span{1, chi}. Mathlib has none of these. These identifications are claims requiring source verification; the compiled results above do not verify them. The constant 2 lives entirely inside RPEigen: EDc4 proves the passage from eigenvalue bounds to operator bounds, nothing about their size.


## Layer EDc, continued: EDc6 (finite bookkeeping toward the Codogni-Lido kernel description)

Added 2026-11-25. Tested on 1779f19, Actions run 45529719670 (Euler EDc6), 3m 1s. This is elementary finite bookkeeping; it does not touch RPEigen.

| Stage | Compiled statement | Declaration | Status |
|---|---|---|---|
| EDc6 | chi takes only the values 1 and -1 on Y_p | `EDc6.chiY_eq_one_or_neg_one` | Compiled; axioms [propext, Classical.choice, Quot.sound]. UNCONDITIONAL. |
| EDc6 | `<1, f> = sum_y f y` | `EDc6.inner_oneY` | Compiled; same axioms. UNCONDITIONAL. |
| EDc6 | `<chi, f> = sum_y chi(y) f(y)` | `EDc6.inner_chiE` | Compiled; same axioms. UNCONDITIONAL. |
| EDc6 | `(<1,f> = 0 and <chi,f> = 0)` iff (sum of f over {chi = 1} is 0 and sum of f over {chi = -1} is 0) | `EDc6.orth_iff_fibre_sums` | Compiled; same axioms. UNCONDITIONAL. |

What this does NOT establish. It does not identify the level sets {chi = +-1} with the Weil-invariant fibres of Codogni-Lido (J. Number Theory 286 (2026) 131-184, Remark 2.3.6, p. 150-151), does not identify T_l with their adjacency operator, and does not prove or assume their Theorem 2.3.8 = 4.18 (p. 165). Those three bridges (vertices = Y_p; T_l = A or A^t including orientation and 1/24 weights; Weil fibres = chi level sets) are written out in the specialist package `claude/PACKAGE-euler-rpeigen-specialist-review-2026-11-25.md` and are NOT verified. RPEigen stays OPEN.

## Layer EDc, continued: EDc7 (finite bookkeeping: transport of the Hecke setup along a conjugacy of splittings)

Added 2026-11-25. Tested on 8de758f, Actions run 45532991247 (Euler EDc7 (Lean)), 2m 54s, success. Earlier run 45531890387 on f963c26 failed because a stale copy of the file was compiled; superseded.

Kind of result: finite bookkeeping, CONDITIONAL on the hypothesis `EDc7.Conj` (a matrix c in GL_2(F_p) with red' x = c (red x) c^-1 on the relevant quaternions). `Conj` is not proved in EDc7; it is the Skolem-Noether step.

| Declaration | Kind | Axioms |
|---|---|---|
| `EDc7.conjP_conjP_inv`, `EDc7.conjP_injective` | unconditional, conjugation on PGL2 | [propext, Classical.choice, Quot.sound] |
| `EDc7.rhoT_conj`, `EDc7.rho_conj`, `EDc7.Gam_conj`, `EDc7.chiP_conj` | conditional on `Conj` | same |
| `EDc7.transport` | conditional on `Conj`: bijection Y_p to Y_p' preserving chi and intertwining U | same |

Does NOT establish: `Conj` itself, any eigenvalue bound, or any link to elliptic curves. RPEigen stays OPEN and is not proved in this development.

## Layer EDc, continued: EDc8, EDc9, EDc10 (tested on 59af1de) and EDc11 (earlier failed run)

Added 2026-11-25. Tested on 59af1de; Actions runs: EDc8 45534909558 (27m 25s), EDc9 45534909592 (14m 39s), EDc10 45534909526 (25m 57s), all success; every gated declaration passed the declaration-specific parser `euler/lean/agents/check_axioms.py` with axioms exactly [propext, Classical.choice, Quot.sound]. The "Euler ED layer (lake build)" run 45534909436 failed with a 503 while downloading elan (infrastructure, not a proof error).

| Module | Declaration(s) | Kind of result |
|---|---|---|
| EDc8 | `EDcSplitTransport.exists_red_conjugator`, `conj_of_splittings` | NEW PROOF (finite algebra): explicit matrix conjugator between any two splittings; this discharges the hypothesis `EDc7.Conj` for every pair of splittings (no Skolem-Noether invoked). |
| EDc8 | `Lmap_inner`, `Lmap_Tl` | FINITE BOOKKEEPING: composition with the transport bijection preserves the inner product and intertwines Tl. |
| EDc8 | `rpeigenAt_transport`, `rpeigenAt_all`, `rpeigen_of_one_splitting` | CONDITIONAL REDUCTION: RPEigen at one splitting implies it at every splitting; RPEigen is the hypothesis, not proved. |
| EDc9 | `WeilFibre.chiY_rhoT_mul`, `Tl_support_shift`, `Tl_preserves_orth`, `Tl_preserves_fibre_sums_zero` | FINITE BOOKKEEPING: Tl shifts chi-support by (n/p); the subspace orthogonal to 1 and chi (= fibre-sum-zero, EDc6) is Tl-invariant. No eigenvalue estimate. |
| EDc10 | `EulerVertexDraft.mem_ker_rho_iff`, `unitRed_central_iff`, `card_HurU_eq_card_Gam_mul_card_ker`, `card_HurU_twelve_two` | FINITE BOOKKEEPING: ker(Hurwitz units to PGL2) = {1,-1}; 24 = 12*2. |
| EDc10 | `linearLevelVertexEquiv`, `mem_liftedGamma_iff`, `unit_stabilizer_iff` | FINITE BOOKKEEPING: coset equivalence for the lifted subgroup; uniform stabiliser +-1. |

What none of this establishes: RPEigen; any eigenvalue bound; identification of Y_p with supersingular curves (Deuring); identification of the Weil fibres with the chi level sets; applicability of Codogni-Lido. RPEigen stays OPEN and is not proved in this development.

Historical EDc11 status, superseded below. Run 45534909557 on 59af1de FAILED. First compiler error: `EDc11.lean:224:61: error: unsolved goals` in `EdgeCount.Tmat_symm` (goal N_ij/2 = N_ji/2 after `rw [card_end_symm ...]`). The same run's axiom output showed `card_end_symm` and `Tmat_symm` depending on `sorryAx` (a consequence of the failed run; cause of the former not yet understood). `card_cos_eq`, `U_matrix`, `Tn_matrix` were clean. A repair of `Tmat_symm` is committed locally and UNTESTED until it runs on CI; EDc11 is not recorded as established.


## EDc11 verified on current main, 2026-11-25

Source and CI-tested commit `01c4210aed1c422eae8530dc8b8c2e8e48bec378`, direct child of `a7b8bdf`. [Run 45564773560, job 139036797473](https://github.com/TOTOGT/DM3-lab/actions/runs/45564773560/job/139036797473) completed successfully, including the pins and compile-and-gate steps. The gate enforced a subset of `[propext, Classical.choice, Quot.sound]` individually for all five declarations. Raw job logs required authentication, so this entry does not claim the exact printed lists were independently retrieved. The successful gate excludes `sorryAx` in `card_end_symm` and the other four declarations on this commit.

With p prime, 2 nonzero in ZMod p, xs²+ys²=−1, l natural and p∤l, `EdgeCount.card_cos_eq` gives `#NCos(g,h) = 12 * #NEnd(g,h)` and `card_end_symm` equates the two counts on reversing exact endpoints. `Tmat_symm` gives symmetry of the rational matrix on the chosen representatives. With the finite quotient instance, `U_matrix` and `Tn_matrix` prove the actions on every complex function at every vertex, with coefficients `12*Nmat` and `Nmat/2` respectively. No spectral hypothesis occurs. The geometric edge multiplicity and `RPEigen` remain open.

## Integrated local vertex and fibre results, 2026-11-25

`VertexDoubleOrbit` (five gated declarations, tested source `7c57574`) and `FibrePushforward` (six, tested source `1ccdfc8`) were locally compiled with Lean 4.32.0 and Mathlib `81a5d257c8`. All eleven archived reports give exactly `[propext, Classical.choice, Quot.sound]`. Integration on base `01c4210` reproduced each complete dependency key and rechecked the axiom reports. See `euler/lean/agents/lanes/` for full statements, commands and compiler exits. The separate Actions workflow awaits publication and its first run.

The vertex equivalence identifies the Hurwitz-unit/scalar double orbit with `Yp` and counts two stabilizing units per projective point. Fibre transport identifies the two orthogonality conditions with a zero fibre pushforward, given a finite vertex bijection and the matching character labels. Swapping the labels preserves the kernel. Geometric vertex and label identification, operator comparison and the spectral input remain outstanding.

## Local integration of endpoint orbits, 2026-11-25

For every prime p with 2 nonzero in F_p, every splitting xs²+ys²=−1, every natural l with p∤l and any projective endpoints g,h, `EdgeUnitOrbits.orbitEquiv` is an equivalence from exact endpoints modulo residual units to coset endpoints modulo all Hurwitz units. Inclusion induces the equivalence. The proof of surjectivity moves an endpoint with an inverse unit. `residual_iff` identifies the residual action with the kernel of ρ. This includes g=h and requires no spectral assumption.

Locally checked source `64bcbe6`, integrated as `545e5e1`, on public base `01c4210`. The lane ran `python3 agents/build_cached.py --project euler/lean --target UnitEndpointOrbits` (runner path and working directory in the edge lane note), compiler exit 0. All four named reports give exactly `[propext, Classical.choice, Quot.sound]`. On integration source `598b0b2`, all transitive source and pin keys for the three modules matched the archived passing builds. Integration replayed the exact gates on those logs for the four edge, five vertex and six fibre declarations. Locally checked, pending GitHub CI for the combined changes.

The splitting transport is already on main. The geometric vertex identification, torsion and edge compatibility, and matching of geometric Weil labels remain hypotheses in the external comparison. `EDc4.RPEigen` remains open. The combined workflow builds the real imports and applies declaration-specific gates; the four promoted lane workflows share that dependency cache.

## CI verification of the integrated vertex, fibre and edge-orbit results, 2026-11-25

The 15 declarations of `VertexDoubleOrbit` (5), `FibrePushforward` (6) and `UnitEndpointOrbits` (4) were kernel-checked and axiom-gated in CI on commit `958c392aadc2dad1b1d674fd9d6c0a8cbb78962f`. Workflow `Euler vertex, edge and fibre transport (Lean)`, [run 45642922794](https://github.com/TOTOGT/DM3-lab/actions/runs/45642922794), job 139306109039, triggered by pull request #38, succeeded in 3m 28s. The run summary lists all 15 declarations with `ok: true`, no error, and axioms exactly `[propext, Classical.choice, Quot.sound]` (allowed set `{Classical.choice, Quot.sound, propext}`). The same commit passed the 15 existing push workflows (EDc1-EDc11, EDc4b, EDcDefs, ED layer, EDc modules); 16 of 16 checks succeeded. Pull request #38 was merged into `main` as merge commit `882afbb` with parents `01c4210` and `958c392`.

This run was a cold build: the cache restore reported `Cache not found` for both the exact and the prefix key, and the cache was saved afterwards. Warm-cache restoration, invalidation after a source change and failed-build exclusion have not been demonstrated with real Lean in CI; they are covered only by the runner's nine simulated-compiler tests.

This entry supersedes only the wording `Locally checked, pending GitHub CI` and `awaits publication and its first run` in the entries above for these 15 declarations; those entries are kept as the historical record. It does not change what the declarations state: finite algebra only. The geometric vertex identification, geometric edge multiplicity and compatibility, geometric Weil labels, the operator correspondence and `RPEigen` remain OPEN, as do `HPrime`, `HPrime204Restricted` and `HWeak`. No unconditional Euler proof is established.

## RPEigen vs. Lemma 3.2 of the source paper: line-by-line comparison, 2026-11-28

Source read: Howe, Huffman, Kohlmeyer, Kruer, *Euler's 1747 Conjecture on Sums of Integers with Restricted Prime Factors*, hexagon:2611.00370v1 (12 Nov 2026), §3.1-3.2 and Lemma 3.2. This is the paper this formalization follows. The alphabetamath.cc "research portal" entries for it are an AI-adapted index of the same paper and not an independent source. Lean read at `ac7fd057558af676637e2c7cd296cc899f922f02`. Read only: nothing compiled, nothing changed in Lean.

Lemma 3.2 (paper): for odd m with p ∤ m (p ∈ P3), the operator norm of T_m on {1, χ_p}^⊥ is at most τ(m)√m. Proof as cited: class number one gives the adelic identification (3.5); one-dimensional automorphic representations factor through nrd and land in span{1, χ_p}; the rest go by Jacquet-Langlands [JL70, §16] to weight-2 cusp forms unramified at ℓ | m; Ramanujan-Petersson [Deligne 1974] gives |u_ℓ| = |v_ℓ| = 1, so the index-ℓ^e eigenvalue is at most (e+1)ℓ^{e/2}; multiply over ℓ^e ∥ m. See also [EMV13, §8.4].

| Item | Paper | Lean (`ac7fd05`) | Match |
|---|---|---|---|
| p | p ∈ P3 | `p % 4 = 3`, `3 < p` (`h2` follows) | Lean narrower |
| index | odd m, p ∤ m | prime l, `l % 4 = 3`, `Adm p l` = `Odd l ∧ ¬ p ∣ l` (StageA4o:4308) | Lean narrower (m = l) |
| Γ_p, Y_p | ρ_p(H^×), order 12; Y_p = Γ_p\PGL₂(F_p) | `Gam` = `rho.range`, `card_Gam = 12` (StageA3b:1493); `Yp` its quotient | yes |
| T_m | (1/24) Σ_{α∈Q_m} f(Γ_p ρ_p(α) g) | `Tn = U/24`; `U_mk`: Σ over `Hn n` (Hurwitz, normSq = n) of f(Γ·rhoT(x)·g) (StageA4e:3334) | yes |
| inner product | counting | `EY` = L² (PiLp 2), unnormalized | yes (orthogonality is scale-free) |
| χ_p | (det g / p) | `chiY` via `chiP`, well defined by `chiP_Gam` (StageA4k:4050) | yes |
| eigenvalues on 1, χ | σ(m), (m/p)σ(m) | `Tl_one_eig`, `Tl_chi_eig` (StageA4o:4663, 4672) | yes |
| self-adjoint | yes | `Tl_symm` | yes |
| choice of ρ_p | any H/pH ≅ M₂(F_p) | `rhoT` depends on the splitting (xs, ys); independence via EDc7/EDc8 | yes |
| conclusion | ‖T_m f‖ ≤ τ(m)√m ‖f‖ | real eigenvalue μ with eigenvector ⊥ {1, χ}: \|μ\| ≤ 2√l | Lean weaker |

Consequence: `EDc4.RPEigen` is exactly the eigenvalue form of Lemma 3.2 restricted to m = l prime, l ≡ 3 (mod 4), p > 3. Lemma 3.2 ⇒ RPEigen in one line (\|μ\|‖f‖ = ‖T_l f‖ ≤ 2√l‖f‖), and the existing `hprime204_of_rpeigen` goes back to the operator-norm form at those primes. The composite part of Lemma 3.2 (the τ(m) multiplication) is not needed: `EDc1.pointwise_Kp_cheb` handles composite m from the prime case, and `H31gt3A` only uses m with gcd(m, 2p) = 1 and all prime factors ≡ 3 (mod 4). No bad-prime case arises.

Stabilizer step in (3.5), checked by hand: let K = ∏_ℓ image of O_ℓ^× in D(Q_ℓ), D = B^×/G_m, with the kernel of reduction at p. If α ∈ B^× has image in K, then α = t_ℓ u_ℓ locally with u_ℓ ∈ O_ℓ^×, so ord_ℓ nrd α is even for every ℓ. Then c = ∏ ℓ^{−ord t_ℓ} ∈ Q^× puts cα in O_ℓ^× for all ℓ, so cα ∈ O with nrd(cα) a positive integer unit, i.e. cα ∈ O^×. So the stabilizer is O^×/{±1}, of order 12, matching `card_Gam`. At ℓ = 2, K must be the image of O_2^×, not the normalizer of O_2 (which is all of B_2^×). With the paper's choice, the normalizer issue does not arise.

Exceptional components (hand argument, standard): a one-dimensional automorphic representation of D(A) is χ∘nrd with χ a quadratic Hecke character. Fixed vectors at this level force χ to be unramified outside p (and nrd > 0 at ∞), so χ is trivial or the character of Q(√−p) (p ≡ 3 mod 4). On Y_p these restrict to 1 and (det/p) = χ_p, each with multiplicity one. So f ⊥ {1, χ} lies in the sum of the infinite-dimensional constituents; a T_l-eigenvector there has a nonzero component in some such constituent with the same eigenvalue, and RP bounds it by 2√l. No separate connectivity argument or exclusion of ±(l+1) is needed.

Paper typo: the abstract's "644" is 64⁴ = 16,777,216, matching `64 ^ 4 ≤ 2 * m` in `H31gt3A`; not an inconsistency.

External inputs that remain (unchanged from INTERFACE-Lemma-3.2.md §3): (E1) class number one of the Hurwitz order and the adelic identification (3.5), which is elementary but not in Lean; (E2) the automorphic decomposition and Jacquet-Langlands (or the Eichler correspondence) for this definite algebra, with level supported on {2, p}; (E3) the weight-2 Ramanujan-Petersson bound (Eichler-Shimura + Weil + Igusa, or Deligne). `RPEigen` remains OPEN; this entry adds no Lean, no axiom, and does not change the status of `HPrime204Restricted` or `H31gt3A`.

## Hurwitz class number one, elementary part (Dossier 008), 2026-11-28

Status of Dossier 008's modules against `main` at `ac7fd05`:
- Module A (covering): already LEAN-KERNEL in the strict form N(x − q) < 1 (`Section71.cover`, run #9, commit 143a765). The sharp form N(x − q) ≤ 1/2 is new: `HurwitzClassNumber.cover_half` (with `coord_half`).
- Module B (division, both sides): already LEAN-KERNEL (`Section71d.hurwitz_euclid` run #15 commit 93274f7; `Section73a.hurwitz_euclid_right` run #19 commit f54689e).
- Module C (principal integral ideals): right side already LEAN-KERNEL (`Section73d.min_gen`, run #25). Left side new: `HurwitzClassNumber.LIdeal`, `star_RIdeal`, `left_min_gen` (conjugation sends left ideals to right ideals).
- Module D (fractional right ideals): new: `HurwitzClassNumber.FracRIdeal`, `frac_right_principal`. Statement: if I is closed under subtraction and right multiplication by H, c·I ⊆ H for some rational c ≠ 0, and I ≠ 0, then there is g ∈ I, g ≠ 0, with I = {g y | y ∈ H}. So the nonzero fractional right H-ideals modulo left multiplication by B^× form one class.
- Module E (ideals to the adelic double quotient (3.5)): NOT attempted. It needs local completions of B, local lattices and the local-global correspondence for lattices, none of which is in Mathlib or this repo. `RPEigen`'s Lean statement does not mention adeles, so (3.5) only matters if the Jacquet-Langlands side is ever formalized adelically.

File `euler/lean/EulerLean/ED/HurwitzClassNumber.lean` (imports `Stage73d` only), workflow `.github/workflows/euler-hurwitz-cn.yml` (proof-cache, gated declarations `coord_half`, `cover_half`, `star_RIdeal`, `left_min_gen`, `frac_right_principal`). UNTESTED: no Lean toolchain was available (GitHub release downloads are blocked from the authoring environment). `build_cached.make_plan` resolves the module graph (Stage73d → HurwitzClassNumber). Not established until the CI run is green and the axiom gate shows exactly `[propext, Classical.choice, Quot.sound]`. Mathlib names not checked are listed in the file header.

`RPEigen` remains OPEN; JL and RP remain external. Nothing here changes `HPrime204Restricted` or `H31gt3A`.

### CI result for HurwitzClassNumber, 2026-11-28 (run #1, commit e901567)

[Run 46178623312](https://github.com/TOTOGT/DM3-lab/actions/runs/46178623312), workflow `Euler Hurwitz class number one (Lean)`, FAILED in 2m 6s (read from the job log in the browser). Four declarations compiled with axioms exactly `[propext, Classical.choice, Quot.sound]`: `coord_half`, `cover_half`, `star_RIdeal`, `left_min_gen`. `frac_right_principal` failed with one error at line 139, in the proof that the rational scalar `c` is nonzero as a quaternion (coercion mismatch: `↑c = 0` against `↑c = 0`, same printed type), so it showed `sorryAx`. The sharp covering bound and left-ideal principality are therefore compiled; the fractional-ideal statement is not yet. Repair: prove `(c : Quaternion ℚ) ≠ 0` through `Quaternion.re` (`congrArg Quaternion.re` then `simpa`). The repaired version is UNTESTED until it runs.

### HurwitzClassNumber: CI green, 2026-11-28 (run #4, commit 2c44ac3)

[Run 46180326964](https://github.com/TOTOGT/DM3-lab/actions/runs/46180326964), workflow `Euler Hurwitz class number one (Lean)`, completed successfully in 2m 22s. The declaration gate (allowed axioms `{Classical.choice, Quot.sound, propext}`) reported `ok: true` for all five targets and overall. The axiom lists of `coord_half`, `cover_half` and `star_RIdeal` were read in the job log as exactly `[propext, Classical.choice, Quot.sound]`; the other two passed the same gate (the log view was truncated before their lists). Run history: #1 (e901567) failed at line 139, `c ≠ 0` coercion; #2 (3e977c4) failed, `Unknown constant Quaternion.re`; #3 (c45e2cf) failed, `re 0` not reduced to `0` at line 140; #4 (2c44ac3) green.

LEAN-KERNEL (standard axioms, gate-enforced): `HurwitzClassNumber.coord_half`, `cover_half` (sharp covering N(x - q) ≤ 1/2), `star_RIdeal`, `left_min_gen` (nonzero integral left ideals are principal), `frac_right_principal` (nonzero fractional right ideals of the Hurwitz order are principal, I = gH). With `Section73d.min_gen` this is Hurwitz right class number one, elementary part.

Still open: the step from ideals to the adelic double quotient (3.5), Jacquet-Langlands, Ramanujan-Petersson, `RPEigen`. Nothing here changes `HPrime204Restricted` or `H31gt3A`.

## Deuring construction, Stage 1: automorphisms of E: y^2+y=x^3 over F4, 2026-11-28

New file `euler/lean/EulerLean/ED/DeuringAut.lean` and workflow `.github/workflows/euler-deuring-aut.yml` (12 gated declarations). UNTESTED until CI: no Lean toolchain available to the author. Hand/computed checks done outside Lean: the 24 triples (u, s, t) with u^3 = 1, t^2 + t = s^6 over F4 = F2[w]/(w^2+w+1); the polynomial identity of `aut_preserves` verified symbolically (zero residual); composition law `(u1,s1,t1)(u2,s2,t2) = (u1 u2, u1 s2 + s1, t1 + t2 + u1^2 s1 s2^2)` closed, associative, with inverses, element orders 1, 2, 3 x 8, 4 x 6, 6 x 8 and nonabelian (the profile of the Hurwitz unit group / binary tetrahedral group); the 24 elements act as 24 distinct permutations of the 8 affine points of E(F4).

Statements in the file: `aut_preserves` (any commutative ring with 2 = 0: the formulas map solutions to solutions, a polynomial identity), `act_comp` (generic composition law), `F4` as an explicit `CommRing`, `card_adm = 24`, `AutE` a `Group` of order 24 with `not_comm` and exactly 2 elements with a*a = 1, `act_faithful_F4` and `actF4_mem` on the F4 points. Remark (not in Lean): E(F4) = E(F16) = E[3] has 9 points (Frobenius = -2 over F4), so this faithful action is the action of Aut(E) = SL2(F3) on E[3]; the case p = 3 of the Deuring picture is therefore concrete, while E[p] for p > 3 needs the geometric theory.

NOT proved: extension to the projective curve; completeness of the list of automorphisms (Silverman A.1 cited); an explicit isomorphism with the Hurwitz unit group (only the order profile was checked, by computation); Stages 2-5 (endomorphism ring, E[p], vertex identification, Hecke compatibility). `RPEigen` remains OPEN; none of this changes `HPrime204Restricted` or `H31gt3A`.

Audit of the bridge modules (state at aecde39): `RPBridge` (CI green, run on 5852391) proves that Frobenius-data, one-root and every-root formulations are each EQUIVALENT to `RPEigen`; it contains no geometry. `WeilBridge` (CI green, run on d14eec4, 14 declarations) is abstract algebra on an alternating pairing, relating a Weil-pairing label to `chiY`; the existence of a geometric level structure, the Deuring identification, the geometric pairing and the intertwining `hint` remain hypotheses. Neither contains a Frobenius action on cohomology, a characteristic polynomial, purity, or a Hecke-Frobenius relation. The first missing substantive theorem is an Eichler-Shimura-type Hecke-Frobenius relation, followed by purity (Weil's RH for curves), neither of which is formalized here.


## Update 2026-11-28: Moonshine certificates, ModularUniq, Weil geometry scoping

Status words as above. Nothing in this section proves modularity of any replicable function, and nothing changes `RPEigen`, `HPrime204Restricted` or `H31gt3A`.

| Item | Status | Evidence | What it does NOT establish |
|---|---|---|---|
| `FaberCert` P1-P4: `faber1_cert`..`faber4_cert`, `faber1_dvd`..`faber4_dvd`, `faber4_coeffs` (13 -> 9 declarations) | LEAN-KERNEL | file commit 320ec2f, workflow commit dbd031a, CI run 46183420398 (success, gate allows only propext, Classical.choice, Quot.sound). Per-declaration axioms read in run 46181925221 for identical P1-P4 content: propext (P1-P3), propext + Quot.sound (P4). Identities: `q^m P_m(f) - 1 = q^(m+1) r` with explicit cofactor r, over an arbitrary commutative ring, F = 1 + c1 q^2 + ... + q^(m+1) h with arbitrary tail h. | Laurent series, uniqueness of P_m, any replicability or modularity claim. Pure bookkeeping for the Faber polynomials. |
| `FaberCert` P5, P6 | OPEN (not kernel-checked) | `ring` on the expanded cofactors failed with heartbeat and recursion limits (run 46181388108), then ran 10 min without finishing even with maxHeartbeats 4000000 and maxRecDepth 100000 (run 46182443489 failed). Source is retained at commit 5a227cb only. Computed correct by sympy (faber.py), not kernel-checked. | Needs a cheaper proof (recurrence for P_m or cofactor kept unexpanded). |
| `ModularUniq.sub_const`, `eq_of_eq_at` | LEAN-KERNEL | commit 5f058e0, CI run 46182574798 (success, standard-axiom gate). Two level-one weight-0 holomorphic cusp-bounded forms differ by a constant; equal at one point means equal. Uses Mathlib `ModularFormClass.levelOne_weight_zero_const`. | NOT modularity of a replicable function. j and weakly holomorphic forms are not in Mathlib v4.32.0, so `f = q^-1 + O(q)` is not a `ModularForm` and the reduction to `j - 744` is absent. Step "replication implies SL2(Z)-invariance" remains OPEN research. |
| Moonshine ab = 800 certificate | COMPUTED | `research/moon-checks/MOONSHINE-REPLICATION-CERT.md`; the certificate tests self-replication (f^(a) = f) only, per the hand derivation. Extensions to ab = 1600, 3200 are COMPUTED but their logs (cert_S1600_surv.log, cert_S3200_all.log) are not yet in the repo. Four survivors (1,1,1,2), (1,1,2,3), (1,2,3,5), (2,2,3,7) are unidentified. | Which survivors are genuine moonshine functions; ordinary vs complete vs self-replication distinction beyond the tested one. |

Weil geometry (scoping only, scripts local and not yet in the repo): exact computation over F_{2^k} for E: y^2 + y = x^3 over F_2, p = 3, 5, 7 (E[p] rational over F_4, F_256, F_4096). COMPUTED, all PASS: the 24 automorphisms act faithfully on E[p] and form SL2(F3) (order profile 1:1, 2:1, 3:8, 4:6, 6:8); det g = 1 for all 24; an explicit group isomorphism from the Hurwitz units exists and the matrices span M2(F_p); Frobenius has det 2, pi^2 = -2, and equals the image of the Hurwitz element -j+k (norm 2, trace 0); Miller-algorithm Weil pairing is nondegenerate with e(aP+bQ, cP+dQ) = e(P,Q)^(ad-bc) on all independent pairs tested (48, 480, 2016 for p = 3, 5, 7), e(gP,gQ) = e(P,Q) for all 24 g, and e(piP, piQ) = e(P,Q)^2. This is numerical support for one curve and p in {3,5,7} only. It discharges NONE of the `WeilBridge` hypotheses in general: (1) level structure and (3) pairing/intertwining are exhibited at one vertex only; (2) the Deuring identification and vertices Y_p = Vx are untouched. A literature search (titles and URLs only, not exhaustive) found no Lean, Coq or Isabelle formalization of the Weil pairing, Deuring, or supersingular isogeny graphs; Mathlib is believed to lack Weil pairing, isogeny degree theory and Deuring (not re-checked against the current tree). The independently pushed `DeuringAut` stage (CI run 46182078281, success per the Actions list) covers the automorphism action over F4 and is the finite-data part; its ledger entry above predates that run.

### DeuringAut Stage 1: CI green, 2026-11-28 (run #1, commit 85e0ed7)

[Run 46182078281](https://github.com/TOTOGT/DM3-lab/actions/runs/46182078281), workflow `Euler Deuring automorphisms (Lean)`, succeeded in 3m 11s on the first compile; this supersedes "UNTESTED" in the entry above. No `sorryAx` or native axiom appears in the log; the axioms seen are `propext`, `Classical.choice`, `Quot.sound` (the log view showed 8 of the 13 gate entries; the rest rest on the overall pass). Kernel-checked: `aut_preserves`, `act_comp`, `F4.two_eq_zero`, `card_adm` (24), `card_AutE`, `adm_comp`, `adm_inv`, `AutE.not_comm`, `AutE.card_sq_eq_one`, `act_faithful_F4`, `actF4_mem`, and the `CommRing F4` and `Group AutE` instances. Still open in Stage 1: extension to the projective curve; an explicit homomorphism AutE -> Hurwitz units (item 5). Stages 2-5 not started. `RPEigen` remains OPEN.


## Update 2026-11-28 (b): DeuringTorsion3, the explicit p = 3 geometric test case

| Item | Status | Evidence | What it does NOT establish |
|---|---|---|---|
| `DeuringTorsion3` (euler/lean/EulerLean/ED/DeuringTorsion3.lean; 20 declarations: `addPt_closed`, `card_points`, `card_E4` (= 9), `tangent_poly`, `tangent_h3`, `three_P`, `P3_ne_zero`, `Q3_indep`, `phi3_add`, `phi3_inj`, `phi3_surj`, `phi3Equiv`, `actE_add`, `actE_comp`, `mat_act`, `mat_det`, `mat_mul`, `mat_inj`, `mat_surj`, `card_SL2F3` (= 24), `card_scalar` (= 2)) | LEAN-KERNEL | file commit (this section's predecessor), workflow commit 6e0c76c, CI run 46184722728 (success, 2m28s). Every declaration has axioms within {propext, Classical.choice, Quot.sound}; `tangent_poly` uses propext and Quot.sound only. Hand derivation and a Python simulation of every finite claim were done before the Lean was written. | (1) That the chord-tangent formulas define a group law on the projective curve is CITED (Silverman III.2.3); associativity, closure and commutativity were checked only on the nine F4-points. (2) E(F4) = E[3] needs #E[3] = 9 in characteristic 2, cited. (3) NO Weil pairing is constructed; det = 1 of the 24 matrices is consistent with an invariant pairing but does not build it. (4) p = 3 is outside the admissible range p > 3 of `RPEigen`. (5) The quotient by {±I} has order 12 but its identification with A_4 / projective Hurwitz units is not proved. |

What it proves, in words: the F4-points of y^2 + y = x^3 form a group of order 9 killed by 3; the tangent line at every affine point meets the curve in h^3 (a^4 = a over F4); P = (0,0), Q = (1, w) give an additive isomorphism phi_3 : (Z/3)^2 -> E(F4); the 24 DeuringAut triples act on E(F4) as group automorphisms, and in the basis (P, Q) their matrices form a bijection onto the 24 matrices of determinant 1 over F3, multiplicatively (`mat_mul`). So Aut(E, O) is SL_2(F_3) acting on E[3] = E(F4), on an actual curve.

Hypotheses of `WeilBridge` discharged: (1) the geometric level-structure datum phi at the single vertex (E, p = 3) is exhibited, not in general and not for p > 3. Hypothesis (3) (a Weil pairing as a PairingV with intertwining) is NOT discharged; hypothesis (2) (Deuring identification Y_p = Vx) is untouched. Next admissible target: p = 7, where E[7] is rational over F_4096 and an explicit finite model needs a larger field; the F4-based decide approach will not scale directly.

## Deuring track: integration entry (2026-11-28)
Merged to main at 5976d8c; Conjugacy7 at e7d3a30. No claim of RPEigen closure; RPEigen remains OPEN.

| Module | Run | Commit | Evidence level | Targets |
|---|---|---|---|---|
| DeuringHurwitz | 46187965351 | f12003f | Per-target gate summary read | 32/32 ok |
| DeuringProj | 46187466006 | 7a52245 | Per-target gate summary read | 11/11 ok |
| DeuringSmooth | 46185834309 | b87040f | Per-target gate summary read | 3/3 ok |
| DeuringEndArithmetic | 46190056229 | 29b96bf | Per-target gate summary read | 16/16 ok |
| DeuringTorsion7 | 46189017030 | a0164df | Per-target gate summary read | all ok |
| DeuringConjugacy7 | 46191337167 | e7d3a30 | Per-target gate summary read | 14/14 ok |
| DeuringFrobenius | 46185970896 | 5058c0e | Overall status only (success) | not inspected |
| DeuringTrace | 46188538967 | f304c8b | Overall status only (success) | not inspected |

Standard axioms only (propext, Classical.choice, Quot.sound); none uses sorryAx or native axioms.
Integration workflow "Euler integration (Lean)": not yet dispatched on main.

Content (finite kernel checks, not general theorems):
- Hurwitz: explicit AutE ≃* Hurwitz units. Proj: projective extension preserves the curve. Smooth: smoothness of the projective curve. EndArithmetic: Hurwitz identities in a generic ring.
- Conjugacy7: one linear conjugator B=[[1,2],[2,6]] intertwines mat (Torsion7 model) with rhoH (psi at xs=2, ys=3) on all 24 units; unique up to scalar (6 solutions); 12 projective classes; |PGL2(F7)|=336=12*28; det(lA)=l^2 det A.

Not proved: bridge to repo SectionA2.PGL2 / Y_7 (psi formula copied, agreement by inspection); identification of 28 vertices with an isogeny graph; Hecke equivariance; the geometric identity 2C+1+I+J+K=0 in End(E) (conditional only: W=4 implies 2C=A needs the centralizer = Q fact, not formalized); RPEigen.


## Deuring track: DeuringHecke3Arithmetic, norm-3 orbits and mod-3 kernel lines (2026-11-28, ledger owner: this session)

Evidence: CI run 46191632476 (push b2b6ce9, workflow euler-deuring-hecke3arith.yml), per-target gate summary read: ok true, 20 declaration targets all ok, axioms within {propext, Classical.choice, Quot.sound}, no sorryAx. Imports only DeuringAut and DeuringTorsion3. File sha256 prefix e8feeae7f8b3.

Statements (finite arithmetic certificate, quaternions in doubled integer coordinates): the box [-3,3]^4 filtered by sum of squares 12 and common parity is exactly the literal list of 96 elements (N3_eq; U_eq gives the 24 units); left multiplication by the 24 units preserves the set and is free (qmul_mem, act_free); exactly 4 unit orbits (orbit_reps). Mq reduces the Hurwitz order mod 3 into Mat2 over ZMod 3 using the E[3] matrices of Iel, Jel, Kel (1/2 = 2); Mq_gen identifies Z, I, J, K and C = (-1-i-j-k)/2 with mat of Zel, Iel, Jel, Kel, Cel; Mq is multiplicative for unit*norm-3 and unit*unit; det = 1 on units and 0 on norm 3; Mq q is nonzero for every norm-3 q, hence rank one; ker3 (Mq (u*q)) = ker3 (Mq q); the 4 orbit representatives have the 4 distinct lines of (ZMod 3)^2, and each norm-3 quaternion has the line of its orbit (orbit_ker).

Not proved: that Mq q is the action of a geometric endomorphism of E of degree 3, that these lines are kernels of isogenies, quaternion conjugation = duality, deg = norm, any Hecke operator on the 28 vertices, RPEigen (OPEN). The matrices are the algebraic reduction of the Hurwitz order through the automorphism representation on E[3] only.

Reconciliation owed: this file restates Zp..Cp, Zel..Cel and adm_* (identical literals to DeuringHurwitz) and uses its own doubled-coordinate type Q4 in place of DeuringHurwitz.D4. Agreement is by inspection, not a Lean theorem; a follow-up should import DeuringHurwitz and replace the duplicates.

Evidence-level corrections to the integration table above: DeuringTrace run 46188538967 per-target summary was read (22 ok, 0 bad; one declaration renamed ytab_sol_flip because the gate cannot parse primed names); DeuringTorsion7 had two earlier superseded runs (#1 and #2, exhaustive-search version) not cancelled; Torsion7 trace certificate replaces a 262,144-pair exhaustive enumeration, so E[7] completeness rests on the trace certificate (T7_exclusion, xs24), not enumeration. DeuringFrobenius (46185970896) remains overall-status-only. DeuringConjugacy7 (e7d3a30, run 46191337167, 14/14) is the other worker's file; a duplicate draft by this session was not committed.

## Deuring track: p=7 representation and spectral transport (2026-11-28, ledger owner: Worker A)
Standard axioms only (propext, Classical.choice, Quot.sound); no sorryAx, native_decide or ofReduceBool. Every row below: per-target gate summary read by Worker A. RPEigen remains OPEN; nothing here assumes or derives the Ramanujan bound.

| Module | Run | Commit | Targets |
|---|---|---|---|
| DeuringHurwitz (import swap Stage73e -> StageA4o only) | 46193111450 | 53bc70d | 32/32 ok |
| DeuringConjugacy7 (re-run after import swap) | 46193223866 | 53bc70d | 15 ok entries |
| DeuringVertexBridge7 | 46200348216 | 0263f9e | 14/14 ok |
| DeuringSpectral7 | 46201298337 | 5cc48b7 | 11/11 ok |
| DeuringSpectralEY7 | 46203822354 | c1180f6 | 12/12 ok |

What is proved (all at p = 7, xs = 2, ys = 3, for the repository's own types):
- VertexBridge7: Section74b.red 7 2 3 (toHur g) = toMat (rhoH g); mat g = B * red * B^-1 on all 24 units; homE : AutE ->* PGL2 7; GamE = (Gam 7 ...).map (conjP 7 Bu) with Nat.card GamE = 12; quotient equivalence eY : Yp -> YE (Gamma_H A |-> Gamma_E (bP * A)); right-PGL2 equivariance of eY; Nat.card Yp = Nat.card YE.
- Spectral7: chiP 7 bP = 1; chi, constant function and orthogonality to {1, chi} transport along eY; the Hecke operator U_n (and T_n = U_n/24) transports to UE/TE with left multipliers conjugated by B (UE_formula); eigenvector hypotheses transport both ways.
- SpectralEY7: Uh : EY 7 ~=l_i[C] L2(YE) (f |-> f o eY.symm); Uh oneY = oneYE, Uh chiE = chiEE; TlE = Uh o Tl o Uh^-1 with exact intertwining TlE (Uh f) = Uh (Tl f); TlE_fun on Adm 7 n; Tl_eig_iff; rpeigen_iff : RPEigenAt 7 h2_7 2 3 hxy_7 <-> RPEigenE, both sides hypotheses.

Not proved: Nat.card Y_7 = 28 for the repository quotient (only |PGL2(F7)| = 336 as a finite matrix count and card Gam = 12 are available separately); general |GL2(F_p)|, |PGL2(F_p)|, |Y_p| = p(p^2-1)/12; that YE or TlE is a geometric (isogeny) space or operator; Hecke correspondence with isogenies; 2C+1+I+J+K = 0 in End(E) (conditional only); any p other than 7; RPEigen.

Integration workflow: euler-deuring-integration.yml (all Deuring modules in one file). Run on a09715f finished green (overall status only, per-target report not read); run 2 on 5752f3a not yet read. DeuringGeomEnd and DeuringGeomEnd2 are not yet in its import list.


## Worker A consolidation, 2026-11-28 (supersedes the earlier Worker A integration entry where they differ)

Status: RPEigen remains OPEN. Nothing below proves it, and nothing below claims geometric isogeny equivariance.

Directly inspected per-target reports (run page job summary, all targets ok, axioms only propext, Classical.choice, Quot.sound):

| Module (ED/) | Commit | Run | Gated targets |
| --- | --- | --- | --- |
| DeuringCardinality | d459e52 | 46204912816 | 8 |
| DeuringSkolemNoether | 4817467 (workflow) | 46205907698 | 10 |
| DeuringTransportGen | 54ca42d | 46206018699 | 20 |
| DeuringHurwitzRho | ad1597d | 46206721047 | 8 |

Worker B modules, per-target reports read by Worker A, all ok with standard axioms only (Worker B owns these files, Worker A only read the reports):

| Module (ED/) | Commit | Run | Gated targets |
| --- | --- | --- | --- |
| DeuringGeomEnd2 | 426896d | 46204110260 | 19 |
| DeuringGeomEnd3 | 4275c17 | 46204790926 | 4 |
| DeuringHurwitzAction | 5983594 | 46205528443 | 6 |
| DeuringE4Link | 6b59335 | 46206119222 | 9 |
| DeuringHurwitzE3 | bc05d3a | 46206835569 | 5 |

Inherited evidence, not re-read in this consolidation: DeuringVertexBridge7 (14), DeuringSpectral7 (11), DeuringSpectralEY7 (12) from the earlier entry; Frobenius and Trace per-target reports (runs 46185970896, 46188538967) are still unread, so their rows are not upgraded. DeuringGeomEnd (run 46202703034) was not re-read per-target here. DeuringRealizationCore (Worker B, b0aefde, workflow 601427d) is not yet imported and not yet read.

What was established (Worker A):
- Cardinality: general cardinality of GL2, PGL2, Y_p and the p=7 specializations.
- Skolem-Noether (elementary, for M_2(K), K a field): every K-algebra automorphism of M_2(K) is conjugation by a unit; exists_conj_two for two algebra isomorphisms A to M_2(K).
- TransportGen: uniform transport of the quotient and spectral setup along an arbitrary conjugator B, with a global sign chi(B) = +-1, no determinant assumption.
- HurwitzRho: redHom : O_H to M_2(F_p) is a ring homomorphism, surjective (redHom_surj) with kernel p times O_H (redHom_ker, redHom_smul_p). exists_algEquiv: any surjective ring homomorphism sigma : O_H to M_2(F_p) killing p times O_H equals alpha composed with redHom for an F_p-algebra automorphism alpha. conj_of_surj and conj_two give the unit conjugators. These do not assume their conclusions; the hypotheses are surjectivity of sigma and the kernel condition.

What is NOT established: no geometric representation of O_H on E[p]; no dimension-two statement for E[p]; no Hecke correspondence compatibility, degrees, duals or purity; no RPEigen.

Integration: DeuringIntegration.lean imports (30 lines incl. Mathlib) the Worker A modules above and the Worker B modules GeomEnd, GeomEnd2, GeomEnd3, HurwitzAction, E4Link, HurwitzE3, each added only after its green run. Runs: fe63d08 (HurwitzRho import) run 46207094705 green; e6415d9 (Worker B imports) run 46207385442 green. The integration workflow has a single target, DeuringIntegration.marker, so it certifies that all imported modules compile together in one environment; it is not a per-theorem axiom report. Correction: the earlier Worker A entry (d818ef4) spoke of integration imports as if added before the corresponding modules were pushed; imports were in fact added only after green runs.

Deferred: an adapter lemma showing that a unital F_p-algebra homomorphism M_2(F_p) to M_2(F_p) is bijective (simplicity via matrix units, plus finite dimension). It is needed only when Worker B supplies the exact sigma-bar signature; a hand proof sketch exists, not tested in Lean.

Dependency statement for Worker B: supply, for the same p, h2, xs, ys, hxy as DeuringHurwitzRho, (1) dim over F_p of E[p] equals 2, (2) a unital F_p-algebra homomorphism sigma-bar from O_H/pO_H to End_Fp(E[p]) (or an integral ring homomorphism sigma killing p times O_H), stating which, (3) a basis identifying the target with M_2(F_p), (4) compatibility with the geometric automorphism action (GamE). Do not assume a point-group endomorphism is an algebraic endomorphism. Worker A then supplies the adapter, the conjugator via exists_conj_two, and the uniform spectral transport.

## Layer EDd (branch euler-spectral-proof): the trivial Hecke bound and its equality case

Added 2026-11-29. Actions run 46274987738 (Euler spectral bounds EDd1 EDd2 EDd3), commit 69c0ad9, 1m 45s, success. Every declaration below was gated by `agents/check_axioms.py`: axioms exactly [propext, Classical.choice, Quot.sound], error null. Earlier run 46269312792 (commit 77571ee) gated the EDd1 and EDd2 declarations.

| File | Statement | Declaration | Status |
|---|---|---|---|
| EDd1 | for an odd prime l, ncard (Hn l) = 24 (l+1) | `EDd1.hn_prime_card` | CI green, UNCONDITIONAL (specialises `Section79b.h_eq`) |
| EDd1 | \|Tn f y\| <= sg n * B whenever \|f z\| <= B | `EDd1.Tn_norm_le` | CI green, UNCONDITIONAL |
| EDd1 | Tl n f = mu f, f != 0, Adm p n imply \|mu\| <= sg n on the real EY | `EDd1.Tl_eig_norm_le` | CI green, UNCONDITIONAL |
| EDd1 | l prime, Adm, real mu: \|mu\| <= l + 1 | `EDd1.trivial_bound` | CI green, UNCONDITIONAL. Weaker than RPEigenAt (2 sqrt l); the orthogonality hypotheses are not used. |
| EDd2 | variance lemma: terms of norm <= M with sum N a and \|a\| = M are all equal to a | `EDd2.eq_case_aux` | CI green, UNCONDITIONAL |
| EDd2 | equality case: with a global maximum vertex [g] and \|mu\| = sg n, every neighbour carries (mu / sg n) * f [g] | `EDd2.eq_case_local` | CI green, UNCONDITIONAL |
| EDd2 | neighbours of a maximal vertex are maximal | `EDd2.eq_case_neighbor_max` | CI green, UNCONDITIONAL |
| EDd3 | equality case with only local maximality | `EDd3.eq_case_nb` | CI green, UNCONDITIONAL |
| EDd3 | modulus and phase propagate along one Hecke edge; two edges multiply by 1 for real mu; constancy along two-step chains | `EDd3.step_prop`, `EDd3.step2_prop`, `EDd3.reach_prop` | CI green, UNCONDITIONAL |
| EDd3 | IF EvenConn n THEN every real eigenfunction orthogonal to oneY and chiE has \|mu\| < sg n | `EDd3.strict_bound_of_evenConn` | CI green, CONDITIONAL on the explicit hypothesis `hE : EvenConn n` |

What is NOT established: `EvenConn n` (strong approximation for the norm-one group at n, reduced mod p, together with non-bipartiteness of the chi = +1 case) is not proved or assumed as an axiom anywhere. A numerical check in 8 small cases (p in {7, 11, 19}, l in {3, 7, 11, 19}, both signs of (l/p)) found the two-step graph to have exactly two components, each inside one chi-class; that is evidence, not proof. Nothing here proves `RPEigenAt` (needs \|mu\| <= 2 sqrt l, which needs Eichler-Shimura-Weil or an equivalent). `RPEigenAt`, `RPEigen` and `FullLevelBound` remain OPEN; Euler 1747 remains CONDITIONAL.

Correction: an earlier specialist document (classical proof v4, before this layer) said that |Hn l| = 24(l+1) is not a Lean theorem. That was wrong: `Section79b.h_eq` (ledger row HJac, runs 41 and 42) already proves ncard (Hn m) = 24 * sg m for odd m.

### EDd4 and the Route B finding (added after the EDd1-EDd3 entry)

EDd4 (`euler/lean/EulerLean/ED/EDd4.lean`) is cloud-compiled with axioms [propext, Classical.choice, Quot.sound] and has NOT been through an Actions run: `EDd4.step_chi` (an edge multiplies chiY by the Legendre symbol (n/p)), `EDd4.step2_chi` (two edges preserve chiY), `EDd4.reach_chi` (reachable implies equal chiY), `EDd4.evenConn_iff` (EvenConn n holds iff Step2-reachability coincides with equality of chiY). All UNCONDITIONAL. EvenConn itself remains unproved.

Exact statements of all EDd1-EDd4 declarations: `EDd_STATEMENTS.md`. Classical Route B (Codogni-Lido, arXiv:2308.13913, Theorem 1.6 and Remark 1.16, via the characteristic-2 Deuring correspondence): `EULER-RPEIGENAT-ROUTE-B-ADDENDUM-v5.md`. That route is an external citation, not a Lean proof; RPEigenAt remains OPEN.

### Route B classical derivation (v6, 2026-11-29)
`EULER-RPEIGENAT-ROUTE-B-CLASSICAL-PROOF-v6.md`: derivation of the strict bound |mu| < 2*sqrt(l) for f orthogonal to oneY, chiE from Codogni-Lido Theorem 1.6 (arXiv:2308.13913 v5, J. Number Theory 286 (2026) 131-184) at (p,l,N,H) = (2,l,p,scalars). Classical status: modulo Theorem 1.6 (proof not read; rests on Deligne) and unread classical Deuring/Weil-pairing inputs (obligations table R1-R7). Lean status: NOT closed; nothing axiomatised. Also records: Gam is contained in S*S (so the even-word group and <Gam, S*S> coincide), EvenConn iff <S*S> = PSL2(F_p), numeric check W = PSL2 in 28 cases.

### EDd5 and Route B v7 (2026-11-29, cloud-compiled; CI pending)
EDd5 (`euler/lean/EulerLean/ED/EDd5.lean`, 10 gated declarations + 9 helpers, axioms [propext, Classical.choice, Quot.sound] for all): `rightAct`, `rhoT_unit_mul_star`, `Gam_subset_SS`, `Gam_le_Wsub`, `Wsub_le_ker`, `evenConn_iff_gen`, `evenConn_iff_eq_ker` (EvenConn <-> <S*S> = ker chiP, unconditional equivalence; EvenConn itself still open in Lean), `Tl_oneY_eq`, `Tl_chiE_eq`, `Tl_matrix`. Reused CI-verified: EdgeCount.{leftAct, cosMap bijection, card_cos_eq, Tn_matrix, Tmat_symm}, Tl_symm, EDc6.orth_iff_fibre_sums.
Route B v7 (`EULER-RPEIGENAT-ROUTE-B-CLASSICAL-PROOF-v7.md`): exponent resolved from the v5 HTML LaTeX (base 4*sqrt(l), exponent -2(d-k)k'+1); RPEigenAt derived directly from Codogni-Lido Theorem 2.3.8 = 4.18 via Remark 2.3.6 (kernel = zero sums on Weil fibres = orthogonal to {1,chi}); Tl = Tmat symmetric so eigenfunctions are eigenvectors of their A. Classical status: modulo Theorem 2.3.8 and classical Deuring/Weil-pairing facts whose primary sources are NOT yet read (R3, R4). Lean status: not closed; nothing axiomatised.

### CI run 46298200492 (commit 62b8df8, workflow "Euler spectral bounds EDd1 EDd2 EDd3 (Lean)") — recorded 2026-11-29
Overall workflow: FAILED (job spectrald / verify, 1m 55s; third of three authorised CI attempts; a fourth was then authorised by the owner solely to correct the verification configuration).
- EDd1 (4 declarations), EDd2 (3), EDd3 (5): PASSED, axioms exactly [propext, Classical.choice, Quot.sound].
- EDd4: `step_chi`, `step2_chi`, `reach_chi`, `evenConn_iff`: PASSED, standard axioms. `EDd4.chi_sq_one`: FAILED the gate with "missing exact declaration report" — cause: the target list named it but `EDd4.lean` had no `#print axioms EDd4.chi_sq_one`. Configuration error, not a proof error.
- EDd5: NOT REACHED (the job stops at the first failing module). EDd5 is NOT CI-verified. Its target line also named ten helper declarations without print lines; that was repaired before any rerun.
Repair (local, before the fourth run): added `#print axioms` for `EDd4.chi_sq_one` and for the ten EDd5 helpers (`Hn_nonempty`, `S_inv`, `S_mul_Gam`, `eps_sq`, `chiP_S`, `step_vtx`, `step_symm`, `step2_symm`, `step2_vtx`, `reach_symm`). Cloud recompile of both files; the gate-parser logic (same regexes as `agents/check_axioms.py`) run on the real compiler output for all 25 targets: every report present exactly once, axioms within the allowlist (`EDd5.reach_symm` reports "does not depend on any axioms", accepted by the parser), no sorry in logs, no duplicate targets, no namespace mismatch, no untargeted reports. Preflight is a local check, not CI.

### CI run 46299959650 (commit 91d2901) — EDd1 to EDd5 — recorded 2026-11-29
Workflow "Euler spectral bounds EDd1 EDd2 EDd3 (Lean)" on branch euler-spectral-proof, push trigger: SUCCESS (about 2 min), https://github.com/TOTOGT/DM3-lab/actions/runs/46299959650. This was the fourth CI attempt (the owner authorised it to correct the verification configuration after run 46298200492 failed).
The run summary lists 37 gated declarations, all `ok: true`, `error: null`, no `ok: false` entry: EDd1 (4), EDd2 (3), EDd3 (5), EDd4 (5, now including `chi_sq_one`), EDd5 (20). Axioms: exactly [propext, Classical.choice, Quot.sound] for every declaration except `EDd5.reach_symm`, which reports "does not depend on any axioms". No sorry in any log.
EDd4 and EDd5 are now CI-verified. Unconditional: all of EDd4 and EDd5. EDd3.strict_bound_of_evenConn remains CONDITIONAL on EvenConn (hypothesis). `EDd5.evenConn_iff_gen`/`evenConn_iff_eq_ker` prove only that EvenConn is equivalent to generation of ker chiP by products of two norm-l multipliers; EvenConn itself is NOT proved in Lean. RPEigenAt, RPEigen, FullLevelBound remain OPEN in Lean. CI attempts on this branch: 4 used; no further run authorised.

## R3/R4 classical bridge (v7 section 7) - no Lean change, no CI
Derived classically (not Lean): faithfulness, maximality (End = Hurwitz image), degree = norm, O/pO = M2(F_p) via quotient factorization, det = deg mod p via Weil pairing, shell count 24(l+1) via cyclic kernels. Sources actually read: Goren-Love arXiv:2410.06123 sec. 3.2.7 only. Silverman/Waterhouse/Deuring/Pizer not read. Open: construction of the ring map iota (or Hurwitz class number one), CL vertex identification, CL Thm 2.3.8 as published. RPEigenAt OPEN; Euler 1747 CONDITIONAL.

## Route B v7 section 8 (classical, no Lean change, no CI)
Ring iso Hurwitz -> End(E) obtained by class number one (already LEAN-KERNEL: hurwitz_euclid_right, Stage73d right ideals principal) plus Deuring maximality of End(E) and connecting ideals (EXT, not read). Vertex bijection Psi and exact intertwining PA = TP derived by hand (edges counted per cyclic kernel, 24 generators; consistent with CL m_ij/2). Open: CL definitions/PDF pages, primary sources for EXT inputs. RPEigenAt OPEN; Euler 1747 CONDITIONAL.

## Route B v7 section 9 (classical, no Lean change, no CI)
CL arXiv:2308.13913v5 HTML re-read (Defs 1.1, 1.3, 1.5, Rem 1.2, 1.7, Thm 1.6). Theorem 1.6 alone yields RPEigenAt (strict, with the explicit exponent) via the Psi-bijection, Weil fibres = chi level sets (det = norm mod p derived from the algebra iso, no Weil degree law), exceptional eigenvectors in span{1,chi}. Thm 2.3.8 no longer needed. Open: EXT algebra/elliptic inputs not read in primary sources; PDF/JNT pagination; exact Lean interface audit. RPEigenAt OPEN in Lean; Euler 1747 CONDITIONAL.

## EDd6 and Route B v8 (2026-11-29)
EDd6.lean (imports EDc4, EDb9k): RPEigenAll (eigenvalue bound for ALL odd primes l with Adm p l), hprime_of_rpeigenAll : RPEigenAll -> EDb8.HPrime, euler_1747_of_rpeigenAll via EDb9k.euler_1747_of_hprime_k. Compiled in the cloud (EDc0, EDcDefs, EDc4 rebuilt, EDb9k olean reused): axioms [propext, Classical.choice, Quot.sound] for both theorems, no sorry, no error. NOT CI-verified: no push possible from this session (no credentials); workflow .github/workflows/euler-spectral-d6.yml added. RETRACTION (same day): the sentence 'there is NO Lean theorem from RPEigen to Euler1747' written in the first draft of this entry was wrong; it held only for branch euler-spectral-proof. Branch rpeigen-h31-x1-isolated has RPEigenH31.H31gt3_of_rpeigen and RPEigenEuler.euler_1747_of_rpeigen, workflow run #1 on aef6969 completed successfully (GitHub Actions page read 2026-11-29); the chain RPEigen => H31gt3 => Euler is CI-verified there, not yet on this branch or main. EDd6 is an alternative route via HPrime (all odd l). Classical proof of record: EULER-RPEIGENAT-ROUTE-B-CLASSICAL-PROOF-v8.md. RPEigenAll, RPEigenAt, RPEigen, HPrime OPEN in Lean; Euler 1747 CONDITIONAL.

### EDd6 CI verification (RPEigenAll -> HPrime -> Euler)
- Commit 5de3036, workflow "Euler spectral composition EDd6 (Lean)" run 46304593941 (#1): success, 43m 51s.
- Axiom gate ok=true; EDd6.hprime_of_rpeigenAll and EDd6.euler_1747_of_rpeigenAll each report only propext, Classical.choice, Quot.sound.
- Status unchanged: RPEigenAll/RPEigenAt/HPrime remain OPEN in Lean; Euler 1747 is CONDITIONAL on RPEigenAll.

### L9 computational certification (rp-cert, single-prime Ramanujan-Petersson, weight 2), 2026-12-05
Status: **COMPUTATIONAL CERTIFICATION PASS** (kernel build and axiom gate). This is a compilation result; it is kept separate from the statement audit below.

- Repo TOTOGT/DM3-lab, branch `l9-cert-btrfs`, commit f432f33.
- Run 47476476241: https://github.com/TOTOGT/DM3-lab/actions/runs/47476476241 - success, 1h 06m 54s; Lean build exit 0 (wall 2200 s); standard GitHub runner, compressed btrfs volume (zstd:1), compression ratio 8.63x (91.9 GB logical on 10.6 GB physical).
- Axiom gate: exactly 9 declarations, each depends only on [propext, Classical.choice, Quot.sound]. Receipt step and receipt upload succeeded.
- Checkpoint integrity: 351,152 files, sha256 compared against the live tree, 0 differences.
- Artifacts (all under the run above): successor checkpoint `l9-ckpt-a2d4cdfb9e6b-47476476241-b1`, ID 15916696948 (7.06 GB); receipt `receipt-axiom-rp-btrfs-f432f339b0d6bb101a52a271c4ff73de03476f0a`, ID 15917205402; reports `l9-btrfs-reports-47476476241`, ID 15917325008.
- Historical checkpoints 15868700081 and 15817860966 and the staged workflow `axiom-rp-cert-staged.yml` (e206572) are unchanged. Earlier failed and diagnostic runs (including 47454672702, see the diagnostic report) remain on record; they were infrastructure failures (disk and process lifecycle), not Lean verdicts.

Statement audit of the nine gated declarations (HAND reading against source: AxiomMath/RamanujanPetersson at dd91d581 and rp-cert at f432f33; not independently reviewed):
| Declaration | What it says | Verdict |
|---|---|---|
| `ramanujan_petersson`, `norm_coeff_le` | weight k >= 2, f in S_k(Gamma0(N)), a_1 = 1, T_p-eigenform at every prime p not dividing N => ‖a_p‖ <= 2 p^((k-1)/2); `coeff` is `(qExpansion 1 f).coeff` | matches name; hypotheses non-vacuous |
| `norm_coeff_le_of_five_le` | same bound for one prime p, with 5 or 7 dividing N, k even | matches name (helper) |
| `exists_restrict` | f of level N, N divides M => a form of level M with identical coefficients | matches name |
| `even_of_ne_zero` | f != 0 on Gamma0(N) => k even (uses -1 in Gamma0) | matches name |
| `ne_zero_of_coeff_one` | a_1 = 1 => f != 0 | matches name |
| `RPCert.norm_coeff_le_single` | the bound with eigen-behaviour at ONE prime p not dividing N (level raised to N*l, l in {5,7}, l != p) | matches name; derived from the library theorem |
| `RPCert.singlePrimeRP_weight2` | weight 2, one prime l not dividing N, a_1 = 1, eigen at l => ‖a_l‖ <= 2 sqrt(l) | matches name |
| `RPCert.singlePrimeRP_certified` | `SinglePrimeRP` (the L8g statement, qExpansion on the mapGL image of Gamma0(N)) | matches its docstring; proved by `singlePrimeRP_weight2` |

What this does and does not establish:
- It certifies that the pinned Lean sources compile and that these nine declarations use only the standard axioms. Every theorem is an application of the Axiom library's Deligne-bound formalization at the pinned commit; L9 is NOT a new proof of Ramanujan-Petersson, and the library proof was not re-audited here beyond these statements.
- The `RPEigen`/`RPEigenAll`/`FullLevelBound` obligations that Euler 1747 depends on are not discharged by this entry; Euler 1747 stays conditional on them as recorded above. How `SinglePrimeRP` connects to those hypotheses has not been shown here.
- Not shown: that the hypotheses are inhabited in Lean (no witness form is constructed).
