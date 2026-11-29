# Barry Mazur — Arithmetic Rigidity and the Geometry of Deformation

*From modular curves and rational torsion to the geometry of Galois representations.*

Book VII, *Principia Orthogona*. Chapter number unassigned. Draft 4 (primary text of Mazur 1977 and Mazur 1978 read; printed pages 38 of the 1977 paper and 129–131 of the 1978 paper inspected as page images; Mazur 1989 and Coleman–Mazur still not read; see the register and revision log at the end). Not for publication.

**How to read the labels.** Every statement carries one of these tags, because the chapter must keep three things apart: what a source says, what is recalled, and what was computed here.

| Tag | Meaning |
|---|---|
| **[P]** | Read in the **primary text** (Mazur 1977 or 1978, downloaded from Numdam / Columbia, text-extracted in this session), with the printed page number. OCR symbol errors are noted where they matter (the OCR prints $\le$ as "<" and $\ge$ as "=>" or "^"). A passage marked **[P-scan]** was additionally checked against a rendering of the printed page. |
| **[S]** | Statement located in a secondary source that was read (a survey, lecture notes, a later paper). Theorem numbers are as printed in that source. |
| **[2nd]** | Attributed to Mazur in a secondary source that was read; Mazur's own text was not read at that point. |
| **[R]** | Recalled classical result. Not checked against a source in this session. Needs verification before publication. |
| **[C]** | Computed in this session (script `chk.py`, exact arithmetic or direct enumeration). |
| **[H]** | Hand derivation in this chapter. |
| **[TOGT]** | Interpretation within Topographical Orthogenetics. Never a theorem. |

Two commitments hold throughout. Mazur's results are presented for their own sake. And nothing in the Euler appendix is attributed to Mazur.

---

## 0. The three themes

Mazur's work, as it enters this chapter, answers three questions about arithmetic structures.

**Rigidity.** Which structures can exist at all? The rational torsion of an elliptic curve over $\mathbb Q$ is one of exactly fifteen groups, and a rational isogeny of prime degree exists for only twelve primes. The answer is geometric: such a structure is a rational point on a modular curve, and Mazur determines the rational points of the relevant modular curves (§§2, 3, 5).

**Congruence.** When do two structures that are different in characteristic zero become indistinguishable modulo a prime? The Eisenstein ideal measures exactly when a cusp form has the same Hecke eigenvalues as an Eisenstein series modulo a prime, and the answer is governed by the number $n=\operatorname{num}\frac{N-1}{12}$.

**Deformation.** Given a residual structure, what are all the ways it can extend over a larger coefficient ring, and what obstructs the extension? Here the answer is a representing ring, with tangent space and obstructions computed by Galois cohomology.

The chapter develops each in turn (§§2–6), connects them through Hecke algebras and the eigencurve (§§7–8), and only then states a TOGT interpretation (§9), clearly marked as interpretation. A one-page appendix records the point of contact with the Euler investigation.

---

## 1. From geometric topology to arithmetic geometry

Mazur began in topology. Two results are usually cited: the 1959 generalized Schoenflies theorem (a locally flat embedding of $S^{n-1}$ in $S^n$ bounds a ball on each side, independently proved by Brown) and the 1961 note on contractible 4-manifolds, which constructs a compact contractible smooth 4-manifold with boundary a homology 3-sphere that is not $S^3$. **[R]** Neither reference was checked in this session, and the attribution of dates and venues must be verified before publication.

The relevance to the rest of the chapter is methodological and not mathematical. In both subjects the central device is to replace an existence question by a statement about a geometric object that can be classified. For torsion, that object is a modular curve and its rational points.

---

## 2. Rigidity I: rational torsion

### 2.1 Mordell–Weil and the statement

For an elliptic curve $E/\mathbb Q$ the group $E(\mathbb Q)$ is finitely generated (Mordell), so $E(\mathbb Q)\cong\mathbb Z^r\times E(\mathbb Q)_{\mathrm{tors}}$. **[R]**

**Theorem (Mazur; [P], 1977 paper, Introduction, Theorem (8), p. 35; reproved as Theorem 4.1 (Conjecture of Ogg), p. 146 of the 1978 paper).** The torsion subgroup of $E(\mathbb Q)$ is isomorphic to one of the fifteen groups
$$\mathbb Z/m\ (1\le m\le 10\text{ or }m=12),\qquad \mathbb Z/2\times\mathbb Z/2\nu\ (1\le\nu\le 4).$$

The 1977 introduction states **[P]** (Theorem (7′), p. 35) that an elliptic curve over $\mathbb Q$ with a rational point of order $m$ has $m\le 10$ or $m=12$, and deduces both from **Theorem (7)**, p. 35 (Ogg's first conjecture): for $m=11$ or $m\ge13$ the only rational points of $X_1(m)$ are the rational cusps. Mazur writes there that this "uses results of Kubert concerning the rational points of $X_1(m)$ for low values of composite numbers $m$" and that theorems (7), (8) are implied by the prime case for $m\ge23$ together with Kubert **[P]**. So the attribution to Kubert for composite orders is Mazur's own, though Kubert's paper itself was not read.

The 1978 paper states the same classification as Theorem 2 in its introduction (p. 130, **[P-scan]**, with the ranges $1\le m\le10$ or $m=12$ and $1\le\nu\le4$ as printed) and as **Theorem 4.1 (Conjecture of Ogg)** on p. 146, and says its proof is "significantly different from the first proof" and easier; it reduces to excluding a rational torsion point of prime order $N=11$ or $N\ge17$, using Corollary 4.4 (potentially good reduction at all $p\ne2$, p. 145) and the Néron fibre at $p=3$ **[P]**.

The count of groups: eleven cyclic groups ($m=1,\dots,10,12$) and four non-cyclic ones: $11+4=15$. **[C]**

### 2.2 Where the rigidity comes from: reduction

Why can't torsion be arbitrary? For a prime $\ell$ of good reduction with $\ell>2$, reduction mod $\ell$ is injective on $E(\mathbb Q)_{\mathrm{tors}}$. **[R]** Hence the order of the torsion divides $\#E(\mathbb F_\ell)$ for every such $\ell$. This is an upper bound argument that cannot by itself give the classification, but it explains the mechanism.

*Worked example* **[C]**. The curve $y^2+y=x^3-x^2$ (conductor 11) has the point $(0,0)$ of exact order 5, checked by exact rational arithmetic. Direct point counts over $\mathbb F_\ell$ give
$$\#E(\mathbb F_\ell)=5,5,5,10,10,20,20,25,30,25,35,50,50,40,60,55\quad(\ell=2,3,5,7,13,17,19,23,29,31,37,41,43,47,53,59),$$
and every one is divisible by 5. The curve $y^2=x^3+1$ has the point $(2,3)$ of exact order 6. **[C]**

### 2.3 What Mazur actually proves

A point of exact order $m$ on $E/\mathbb Q$ gives a rational point on the open modular curve $Y_1(m)$. So the theorem is a statement about $X_1(m)(\mathbb Q)$. For $m=11$ or $m\ge 13$ the curve $X_1(m)$ has positive genus and Mazur shows its rational points are cusps. The tool is the Jacobian and its Eisenstein quotient (§4). The introduction also records **[S]** that control of the 2-torsion part "presents special difficulties" (p. 34).

---

## 3. Rigidity II: modular curves as arithmetic moduli spaces

### 3.1 Moduli interpretation

$Y_0(N)$ parametrizes pairs $(E,C)$ with $C$ a cyclic subgroup of order $N$. $Y_1(N)$ parametrizes pairs $(E,P)$ with $P$ of exact order $N$. A rational *cyclic* isogeny of degree $N$ (cyclic kernel) gives a rational point on $Y_0(N)$, and conversely a rational point of $Y_0(N)$ gives such an isogeny, up to the usual field-of-definition caveats at $j=0,1728$. For $N$ prime every isogeny of degree $N$ is cyclic; for composite $N$ it need not be. **[R]**

The arithmetic moduli theory over $\mathbb Z$, including the fine moduli problems at bad primes, is Katz–Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies 108, Princeton University Press, 1985. **[2nd]** (Series, title and publisher appear in the search listings read; the page count and contents were not checked.)

### 3.2 Genus

For a prime $N\ge5$ the genus of $X_0(N)$ is $g=1+\frac{N+1}{12}-\frac{\nu_2}{4}-\frac{\nu_3}{3}-1$, with $\nu_2=1+\left(\frac{-1}{N}\right)$ and $\nu_3=1+\left(\frac{-3}{N}\right)$. **[R]** (standard formula; not fetched.) Computed values **[C]**:

| $N$ | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 31 | 37 | 41 | 43 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $g(X_0(N))$ | 0 | 0 | 1 | 0 | 1 | 1 | 2 | 2 | 2 | 2 | 3 | 3 |

So $X_0(N)$ has genus 0 for $N=2,3,5,7,13$, which is the same list as the "genus 0" primes in Mazur's isogeny theorem (§5). Positive genus does not by itself give finiteness of rational points. For genus $\ge2$ finiteness is Faltings's theorem **[R]**. For genus 1 the curve is an elliptic curve and finiteness needs rank 0, which is a separate fact (recalled, not checked here, for $N=11,17,19$). Mazur proves finiteness of $X_0(N)(\mathbb Q)$ for every prime $N$ with $X_0(N)$ of positive genus, **[P]** Theorem (6), p. 34 of the 1977 paper, deduced from Theorem (4) because the image of $X_0(N)$ generates the nontrivial Eisenstein quotient, whose Mordell–Weil group is finite; since that paper predates Faltings (1983), the argument is Mazur's own, through the Jacobian and its Eisenstein quotient (the deduction is printed on pp. 34–35 **[P]**).

### 3.3 The cuspidal class

The Jacobian $J=J_0(N)$ contains the class of the divisor $(0)-(\infty)$. **[P]** Theorem (1), p. 33 of the 1977 paper (proof in chap. III (1.2)): for $N\ge5$ prime, $J(\mathbb Q)_{\mathrm{tors}}$ is cyclic of order
$$n=\operatorname{num}\frac{N-1}{12},$$
generated by the class of $(0)-(\infty)$. This was Ogg's conjecture. (The OCR prints the hypothesis as "$N^5$"; the text two paragraphs later says genus $\ge2$ means "$N\ge23$", consistent with $N\ge5$.)

*A derivation of the upper bound* **[H]** (using the modularity criterion for eta quotients, **[R]**). The function $(\eta(z)/\eta(Nz))^r$ is a modular function on $\Gamma_0(N)$ when $r$ is even and $r(N-1)\equiv0\pmod{24}$. Its order at $\infty$ is $r(1-N)/24$, and its divisor is supported on the two cusps, hence equals $\frac{r(N-1)}{24}\big((0)-(\infty)\big)$. Write $r=2k$. The conditions become $12\mid k(N-1)$, so the smallest admissible value is $k=12/\gcd(12,N-1)$, and
$$\frac{r(N-1)}{24}=\frac{k(N-1)}{12}=\frac{N-1}{\gcd(12,N-1)}=\operatorname{num}\frac{N-1}{12}.$$
So $(0)-(\infty)$ has order dividing $\operatorname{num}\frac{N-1}{12}$, as a general identity. **[H]** (This replaces the finite check over primes $N\le199$ made in draft 1, which is no longer needed.) For instance $N=11$: $r=12$, giving 5; $N=17$: $r=6$, giving 4; $N=19$: $r=4$, giving 3; $N=73$: $r=2$, giving 6. That the order is exactly $n$, and that these are all the rational torsion points, is the theorem above and is not re-derived here. The $\eta$-quotient argument gives only an upper bound for the order. The identity of that bound with $\operatorname{num}\frac{N-1}{12}$ is general, but an upper bound does not give the exact order, and it is not an independent proof of the index formula or of Ogg's theorem.

Values of $n$ **[C]**:

| $N$ | 11 | 13 | 17 | 19 | 23 | 29 | 31 | 37 | 41 | 43 | 61 | 73 | 97 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $n$ | 5 | 1 | 4 | 3 | 11 | 7 | 5 | 3 | 10 | 7 | 5 | 6 | 8 |

Note that $n$ can be divisible by 2 (e.g. $N=17,41,73,97$) or by 3 (e.g. $N=19,37,73$). Those are the cases where residue characteristic 2 or 3 enters the Eisenstein ideal, which is why §4 treats them separately.

---

## 4. Congruence: the Eisenstein ideal

### 4.1 Definition

Let $N$ be prime and $\mathbb T$ the $\mathbb Z$-algebra generated by the Hecke operators acting on $J_0(N)$ (equivalently on $S_2(\Gamma_0(N))$). The weight-2 Eisenstein series for $\Gamma_0(N)$ has $\ell$-th coefficient $1+\ell$ for $\ell\ne N$ and constant term $(N-1)/24$. **[R]**

**Definition (Mazur, 1977, chap. II §9, p. 95 [P]).** The Eisenstein ideal $I\subset\mathbb T$ is the ideal generated by the elements $1+\ell-T_\ell$ (all $\ell\ne N$) and by $1+w$, where $w$ is the Atkin–Lehner involution. Mazur writes $\mathfrak I$; here $\mathbb T$ is the Hecke algebra acting on parabolic forms (the image of $\mathbb T^*$ in the endomorphisms of $J$), and by Proposition (9.5) (p. 95) it is the full endomorphism ring of $J$. For any ring $R$, an element of $B^0(R)[\mathfrak I]$ is an eigenvector of the $T_\ell$ and of $U$ with $c_\ell=1+\ell$ ($\ell\ne N$) and $U$-eigenvalue 1, and its $q$-expansion is a scalar multiple of the series $\delta$ of (5.1) (p. 96). Yoo's definition (arXiv:1311.5275), which uses $U_p-1$ in place of $1+w$, is the same ideal at prime level because $U_N=-w_N$ in weight 2 **[R]**.

An *Eisenstein prime* is a prime ideal of $\mathbb T$ that contains $I$, equivalently a prime in the support of $\mathbb T/I$ (definition, p. 96 **[P]**; the introduction, p. 37 **[P-scan]**, describes them as the primes in the support of the Eisenstein ideal). For such $\mathfrak m$ and every prime $\ell\nmid N$,
$$T_\ell\equiv1+\ell\pmod{\mathfrak m}.\tag{4.1}$$
That is immediate from $T_\ell-1-\ell\in I$. **[H]**

### 4.2 The index

**Theorem (Mazur, 1977, chap. II, Proposition (9.7), p. 96 [P]).** For $N$ prime, $\mathbb T/I\cong\mathbb Z/n\mathbb Z$, and $I$ contains the integer $n$, where $n=\operatorname{num}\frac{N-1}{12}$ (the number $n$ is defined in (9.6)).

As printed, the statement of (9.7) carries no restriction on the residue characteristic. Its proof (read on p. 96) goes in three steps: the natural map $\mathbb Z\to\mathbb T/I$ is surjective because modulo $I$ the operators $T_\ell$ ($\ell\ne N$) and $w$ are congruent to integers; $\mathbb T/I\ne\mathbb Z$ because otherwise the series $\delta$ would be the $q$-expansion of a complex modular form of weight 2 for $\Gamma_0(N)$, which it is not; and $\mathbb T/I\cong\mathbb Z/m$ with $n\mid m$, then equality follows from Proposition (9.6) ($B^0(\mathbb Z/m)[I]$ is cyclic of order $n$ for $n\mid m$, via (5.12)) and Proposition (9.4) ($H^1(X_0(N)_{\mathbb Z},\mathcal O)$ is locally free of rank 1 over $\mathbb T$, proved from (9.3) and (6.5)). A footnote on p. 96 says the result "is vague" in that it gives $n$ only through $N$ and not through the operators $T_\ell$.

I read the statement and the proof as printed. I did **not** trace the proofs of (5.12), (9.3), (9.4) or (6.5), so I cannot certify that no hypothesis at the primes 2 or 3 enters upstream; the printed statement itself has none.

**Corollary (maximal ideals; printed on p. 96 [P]).** The Eisenstein primes are in one-to-one correspondence with the primes $q$ dividing $n$: for each such $q$, the unique Eisenstein prime of residue characteristic $q$ is $\mathfrak P_q=(I,q)$ with $\mathbb T/\mathfrak P_q=\mathbb F_q$. Since $\mathbb T/I\cong\mathbb Z/n$, the maximal ideals containing $I$ are exactly the preimages of the maximal ideals of $\mathbb Z/n$, one for each prime $q\mid n$, and there are none if $n=1$. By Proposition (9.8), $n>1$ if and only if the genus of $X_0(N)$ is positive. **[P]** Equivalently
$$\{\mathfrak m\in\operatorname{Max}(\mathbb T):I\subseteq\mathfrak m\}\ \longleftrightarrow\ \{q\ \text{prime}: q\mid n\}.$$
Combined with (4.1): for $\mathfrak m=\mathfrak P_q$ and $\ell\nmid N$, $T_\ell\equiv1+\ell\pmod{\mathfrak P_q}$, and $q\mid n$ is necessary and sufficient for such an $\mathfrak m$ to exist. **[H]** from the printed statements.

Secondary corroboration (not needed for the above): Yoo (arXiv:1311.5275) says Mazur proved $\mathbb T(N)/I\simeq\mathbb Z/n$, and Berger–Klosin (arXiv:1810.07808) cite "Proposition II.9.7" for it. **[S]** Both agree with the primary text.

### 4.3 The primes 2 and 3

What the printed introduction says **[P]**:

- **Theorem (11), p. 38 [P-scan].** The first assertion is unconditional: *the Eisenstein ideal $I$ is locally principal in $\mathbb T$.* The second assertion concerns a particular element. If $\mathfrak P=(I,p)$ is an Eisenstein prime of residue characteristic $p$, then
$$\eta_\ell=1+\ell-T_\ell$$
is a local generator of $I$ at $\mathfrak P$ **if and only if**, when $(\ell,p)\ne(2,2)$, both
  (i) $\ell$ is not a $p$-th power modulo $N$, and
  (ii) $\dfrac{\ell-1}{2}\not\equiv0\pmod p$;
or, in the exceptional case $\ell=p=2$, $2$ is not a quartic residue modulo $N$ (printed reference: chap. II, (18.10)). The earlier reading "$1+t-T_\ell$" came from an OCR garble: the page prints $\eta_\ell=1+\ell-T_\ell$, with no separate variable $t$. Conditions (i)–(ii) and the quartic case are conditions on the *choice of generator* $\eta_\ell$. They are not restrictions on local principality, which holds unconditionally. Chap. II §16 (p. 124, OCR) defines a *good prime* $\ell\ne N$ by the same two conditions together with the case $\ell=p=2$, and Theorem (11) is the statement that good primes give local generators; I read this definition in the OCR text, and the printed page 124 was not rendered.
- Theorem (12), p. 38: for an Eisenstein prime of odd residue characteristic, the $\mathfrak p$-primary part of Ш($J$) vanishes.
- Theorem (13), p. 38: for odd residue characteristic $p$, the $\mathfrak p$-primary part of the Mordell–Weil group over the cyclotomic $\mathbb Z_p$-extension is finitely generated.
- The introduction (p. 38) states that $\mathbb T_{\mathfrak m}$ is Gorenstein "at least if $\mathfrak m$ is an Eisenstein prime, or if its residual characteristic is $\ne2$ (OCR "+2"), or if it is supersingular (chap. II, §14)."
- The table of contents (p. 42) separates "Eisenstein primes (mainly $p\ne2$)", Chapter II §16, p. 124, from "Eisenstein primes ($p=2$)", §17, p. 129.

What this means for the chapter: the odd and even residue characteristics are treated by different arguments, and a statement that holds "at all Eisenstein primes" needs Chapter II §§16–17. The index theorem (9.7) is printed without such a restriction (§4.2). The conditions at $p=2$ belong to the generator criterion of Theorem (11) and to the separate treatment in Chapter II §17. The prime 3 is not singled out in any passage read.

The index theorem (§4.2) must also be kept distinct from the local-principality, Gorenstein and multiplicity-one results (Theorem (11) and Chapter II §§9, 14, 16–17). A condition at residue characteristic 2 stated for one of those does not automatically restrict the index theorem, and the converse also holds.

### 4.4 A congruence you can compute

These checks test (4.1) directly and are **[C]**. For an elliptic curve $E/\mathbb Q$ of prime conductor $N$ the coefficient $a_\ell=\ell+1-\#E(\mathbb F_\ell)$, so (4.1) modulo $m$ says $\#E(\mathbb F_\ell)\equiv0\pmod m$.

| $N$ | curve | $n$ | modulus tested | all $\ell\le 59$, $\ell\ne N$ satisfy $a_\ell\equiv1+\ell$? |
|---|---|---|---|---|
| 11 | $y^2+y=x^3-x^2$ | 5 | 5 | yes |
| 17 | $y^2+xy+y=x^3-x^2-x-14$ | 4 | 4 | yes |
| 19 | $y^2+y=x^3+x^2-9x-15$ | 3 | 3 | yes |

The case $N=17$, modulus 4, includes the prime $\ell=2$ and tests the residue characteristic 2 behaviour at the level of eigenvalues; $N=19$, modulus 3, does the same for 3. These are consistency checks on three examples of genus 1. They are illustrative examples of finitely many primes $\ell$ each, not a verification of the general congruence or of the index theorem.

*Control* **[C].** For $N=11$ the same congruence modulo 3 fails at $\ell=2,3,5,7,13,\dots$ and modulo 2 fails at $\ell=2,3,5,23,\dots$; so the test has teeth.

*Example of the phenomenon.* For $N=11$ the cuspidal eigenform and the Eisenstein series are different in characteristic zero ($a_2=-2$ versus $3$) yet agree modulo 5 for all tested $\ell$. This is the "separated in characteristic zero, indistinguishable after reduction" theme.

### 4.5 Why $(N-1)/12$

The number $(N-1)/12$ enters through the order of the cuspidal class (§3.3) and the index theorem (§4.2). No heuristic explanation of the factor 24 versus 12 is offered here. Draft 1 contained a constant-term heuristic; it was removed because it is unsupported, in particular at residue characteristic 2.

---

## 5. Rigidity III: rational isogenies

**Theorem (Mazur, 1978, Theorem 1, pp. 129–130 [P]; completed by Theorem 7.1, p. 153).** Let $N$ be a prime number such that some elliptic curve over $\mathbb Q$ admits a $\mathbb Q$-rational $N$-isogeny. Then
$$N\in\{2,3,5,7,13\}\ (\text{genus }0)\quad\text{or}\quad N\in\{11,17,19,37,43,67,163\}.$$
A footnote attached to the list (p. 130, **[P-scan]**) says the proof shows that either $N\le17$, or $N=37$, or $\mathbb Q(\sqrt{-N})$ has class number one. **Theorem 7.1** (p. 153, **[P]**) states, for prime $N$ of positive genus ($N=11$ or $N\ge17$), that no elliptic curve over $\mathbb Q$ has a rational $N$-isogeny except for $N=11,17,19,37,43,67,163$, and that the noncuspidal rational points of $X_0(N)$ are then listed in the table at the start of the introduction. The independent exposition of Michaud-Jacobs (arXiv:2209.03153, Theorem 1) gives the same list. **[S]**

The introductory table (p. 129 **[P]**) gives the genus $g$ of $X_0(N)$ and the number $v$ of noncuspidal rational points:

| $N$ | 11 | 14 | 15 | 17 | 19 | 21 | 27 | 37 | 43 | 67 | 163 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| $g$ | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 2 | 3 | 5 | 13 |
| $v$ | 3 | 2 | 4 | 2 | 1 | 4 | 1 | 2 | 1 | 1 | 1 |

(The genus-0 values $N=10,12,13,16,18,25$ have $v=\infty$.) The genera $g(X_0(N))$ for $N=11,17,19,37,43$ agree with the values computed in §3.2. **[C]**

Remarks.

1. *Theorem 3 and the apparent omission of 19.* **[P-scan]** Theorem 3 (p. 130) says that for an elliptic curve $E/\mathbb Q$ and a prime $N$ one of three things holds: (i) $\rho_N$ is surjective; (ii) the image of $\rho_N$ lies in the normalizer of a Cartan subgroup; (iii) $N\le19$ or $N=37,43,67,163$. The printed inequality is non-strict, so 19 is included and Theorem 3 agrees with Theorem 1. The OCR had printed it as "$N<19$"; that was a symbol error (the OCR renders $\le$ as "<" throughout), now confirmed on the page image. The proof on the same page excludes the exceptional-subgroup case for $N\ge17$ and the footnote reads $N\le17$; the OCR's "$N<17$" in the footnote is the same symbol error.
2. *CM examples.* The first paragraph of the 1978 paper (p. 129 **[P]**) says that for each integer $N$ and each order $R$ of $\mathbb Q(\sqrt{-N})$ that has class number one (and satisfies a containment condition the OCR garbles, so it is not reproduced here) there is a $\mathbb Q$-rational $N$-isogeny, and that this accounts for one noncuspidal rational point on $X_0(N)$ for $N=11,19,27,43,67,163$. Since the table gives $v=1$ for $N=19,43,67,163$, that single point is the CM point, so for these four primes **the only rational $N$-isogenies are the CM ones**, by the printed table. Class number one therefore enters twice: it produces the CM examples, and in the proof of Theorem 7.1 (p. 155) it is derived from congruences and combined with Baker–Stark–Heegner to restrict $N$ to $\{11,19,43,67,163\}$ in one case, with $17$ and $37$ handled separately **[P]**. The exclusion of non-CM examples is the content of Theorem 7.1, not of class number one alone.
3. The CM $j$-invariants for $D=-11,-19,-43,-67,-163$ are $-2^{15}$, $-2^{15}3^3$, $-2^{18}3^35^3$, $-2^{15}3^35^311^3$, $-2^{18}3^35^323^329^3$ (the last is $-640320^3$). With $\tau_D=\tfrac{1+i\sqrt{|D|}}{2}$, evaluating $j(\tau_D)$ numerically to 25 digits reproduces $-32768$, $-884736$, $-884736000$, $-147197952000$ and $-262537412640768000$. **[C]** This is a numerical comparison (no error bound was asserted), not a certified identity.
4. The non-CM isogenies for $N=11,17,37$ have $j$-invariants such as $-11^2$, $-11\cdot131^3$ ($N=11$), $-7\cdot11^3$ and $-7\cdot137^3\,2083^3$ ($N=37$). **[R]** (recalled, not verified); only the integer values $-121$ and $-24729001$ were evaluated arithmetically here.
5. *Composite $N$.* As of the 1978 paper (p. 131 **[P-scan]**), Mazur says the question for composite $N$ is not completely settled; of the minimal-positive-genus composite values, the cases still to be treated were $N=13^2, 13\cdot7, 13\cdot5, 13\cdot3$ and $5^3$, with $X_0(125)(\mathbb Q)$ the only one not known to be finite. Whether later work has settled these cases was not checked here, and the sentence is dated to 1978 for that reason. This is why the chapter speaks of cyclic isogenies of prime degree.

*Mechanism.* A rational $N$-isogeny is a rational point of $Y_0(N)$. For $N\notin\{2,3,5,7,13\}$ the genus is positive; finiteness is not automatic (§3.2), and Mazur proves it and identifies the points using the Eisenstein quotient $J_e$ of $J_0(N)$, defined (as in Michaud-Jacobs) as $J_0(N)$ modulo $\bigcap_k I^kJ_0(N)$ and shown to be nontrivial of rank 0 over $\mathbb Q$ (Michaud-Jacobs Theorem 3.6, citing Mazur's Theorem 4). **[2nd]** Mazur's 1978 text (p. 132 **[P]**) says the Mordell–Weil group of the Eisenstein quotient is finite, citing [19] III 3.1 (the 1977 paper), and Corollary 4.4 (p. 145) uses it to give potentially good reduction at all $p\ne2$ for $N=11$ or prime $N\ge17$.

The paper has an appendix by D. Goldfeld, "An Analogue of the Class Number One Problem" (printed at pp. 158–161 **[P]**); it was not read in detail, and no result of the appendix is used in this chapter.

---

## 6. Deformation

### 6.1 The functor

Fix a prime $p$, a finite field $k$ of characteristic $p$, a finite set $S$ of primes containing $p$ and $\infty$, and write $G=G_{\mathbb Q,S}$. Given $\bar\rho:G\to\mathrm{GL}_2(k)$, let $\mathcal C$ be the category of complete Noetherian local $W(k)$-algebras with residue field $k$, and define
$$D(A)=\{\rho:G\to\mathrm{GL}_2(A)\ \text{continuous lifting }\bar\rho\}/\!\sim,$$
where $\sim$ is conjugation by $\ker(\mathrm{GL}_2(A)\to\mathrm{GL}_2(k))$.

**Representability.** Mazur's introduction states that if $\bar\rho$ is absolutely irreducible, a universal deformation ring $R_{\bar\rho}$ exists. **[2nd]** (quoted in Wang-Erickson's commentary on Celebratio.) The sharper hypothesis $\operatorname{End}_{k[G]}(\bar\rho)=k$ suffices (Shahoseini, arXiv:2510.12202, Theorem 1.1(2), attributing it to Mazur and Ramakrishna, via Schlessinger's criterion). **[2nd]** Mazur's own proof was not read.

**Tangent space and obstructions.**
$$t_{\bar\rho}=\operatorname{Hom}(\mathfrak m/(p,\mathfrak m^2),k)\ \cong\ H^1(G,\operatorname{ad}\bar\rho),$$
cited as "Proposition 2, Section 1.6" of Mazur's paper by Wang-Erickson **[2nd]**; and obstructions lie in $H^2(G,\operatorname{ad}\bar\rho)$, as an *injection* of the relevant obstruction space into $H^2$, not an isomorphism **[2nd]**. If $H^2=0$, then $R$ is a power series ring over $W(k)$ in $h^1$ variables. **[2nd/H]** Deformation conditions at places $v\in S$ (prescribed ramification, ordinarity, flatness) cut out subfunctors. A fixed determinant is a different kind of condition: it changes the coefficient module, and is treated in §6.1′. On tangent spaces they select a subspace $H^1_{\mathcal L}\subseteq H^1(G,\operatorname{ad}\bar\rho)$ of classes whose restrictions to the decomposition groups lie in prescribed local subspaces $L_v\subseteq H^1(G_v,\operatorname{ad}\bar\rho)$. The coefficient module $\operatorname{ad}\bar\rho$ is unchanged; it is the set of cohomology classes that is restricted. The chapter will say which version is meant each time.

### 6.1′ Derivation of the tangent space [H]

Let $A=k[\varepsilon]$, $\varepsilon^2=0$. A lift of $\bar\rho$ to $A$ has the form $\rho_\varepsilon(g)=(1+\varepsilon c(g))\bar\rho(g)$ with $c:G\to M_2(k)$ continuous. Multiplicativity gives
$$\rho_\varepsilon(gh)=(1+\varepsilon c(g))\bar\rho(g)(1+\varepsilon c(h))\bar\rho(h)=\big(1+\varepsilon\,(c(g)+\operatorname{Ad}\bar\rho(g)\,c(h))\big)\bar\rho(g)\bar\rho(h),$$
so $c(gh)=c(g)+\operatorname{Ad}\bar\rho(g)c(h)$: $c$ is a 1-cocycle with values in $\operatorname{ad}\bar\rho=M_2(k)$. Conjugating by $1+\varepsilon b$ ($b\in M_2(k)$) replaces $c$ by $c+b-\operatorname{Ad}\bar\rho(g)b$, a coboundary, and these conjugations are exactly the equivalences defining $D$. Hence
$$D(k[\varepsilon])\cong H^1(G,\operatorname{ad}\bar\rho).$$
When $D$ is represented by $R$, $D(k[\varepsilon])=\operatorname{Hom}(\mathfrak m_R/(p,\mathfrak m_R^2),k)$, which is the tangent-space statement attributed to Mazur in §6.1. The derivation shows the mechanism; it does not reproduce Mazur's treatment of representability or obstructions.

*Fixed determinant.* If the determinant is held fixed, $\det(1+\varepsilon c(g))=1+\varepsilon\operatorname{tr}c(g)$ forces $\operatorname{tr}c(g)=0$. For $p$ odd, $\operatorname{ad}\bar\rho=k\oplus\operatorname{ad}^0\bar\rho$ and the tangent space of the fixed-determinant functor is $H^1(G,\operatorname{ad}^0\bar\rho)$. This is a change of coefficient module. Local deformation conditions (§6.1) are a separate operation: they restrict classes inside whichever $H^1$ is in use. **[H]**

### 6.2 A dimension count you can verify

For $p$ odd, Tate's global Euler characteristic formula gives, for a finite $G$-module $M$ of dimension $d$ over $k$,
$$h^0-h^1+h^2=\sum_{v\mid\infty}\dim H^0(G_v,M)-d\quad(K=\mathbb Q).\ \ \textbf{[R]}$$
Take $M=\operatorname{ad}\bar\rho$ ($d=4$) and $\operatorname{End}_G(\bar\rho)=k$, so $h^0=1$.

- If $\bar\rho$ is *odd* (complex conjugation has eigenvalues $+1,-1$), the conjugation-fixed part of $\operatorname{ad}\bar\rho$ is 2-dimensional, so $\chi=2-4=-2$ and $h^1-h^2=1+2=3$. Hence $\dim R/pR\ge3$.
- If $\bar\rho$ is *even* with $\bar\rho(c)$ scalar, the fixed part is 4-dimensional, $\chi=0$, and $h^1-h^2=1$, so $\dim R/pR\ge1$.

The passage from $h^1-h^2$ to a bound on the Krull dimension uses the presentation of the deformation ring: $R\cong W(k)[[X_1,\dots,X_{h^1}]]/(f_1,\dots,f_{h^2})$ with at most $h^2$ relations, which gives $R/pR\cong k[[X_1,\dots,X_{h^1}]]/(\bar f_1,\dots,\bar f_{h^2})$ and hence $\dim R/pR\ge h^1-h^2$. That presentation is stated in Shahoseini (arXiv:2510.12202, Proposition 1.4) **[S]** and attributed to Mazur's theory in the secondary sources; Mazur's own statement was not read. The Euler characteristic identity alone does not give the dimension bound. These agree with the bounds quoted from Mazur's introduction ("$\ge1$ if $\det\rho$ even, $\ge3$ if odd", with $p>2$ and $S\ni p,\infty$). **[H]** The derivation is mine; the quoted bounds are **[2nd]** (Celebratio, verbatim quote of Mazur's introduction). The conjectured expected dimension $\dim R=1+h^1-h^2$ is also in the secondary sources. **[2nd]**

### 6.3 A fully solved example: characters

Take $\bar\chi:G_{\mathbb Q,\{p,\infty\}}\to k^\times$, $p$ odd. Deformations to $A^\times$ are characters of $G^{\mathrm{ab}}$ lifting $\bar\chi$. By Kronecker–Weber $G^{\mathrm{ab}}\cong\mathbb Z_p^\times=\mu_{p-1}\times(1+p\mathbb Z_p)$, so
$$R_{\bar\chi}\cong W(k)[[\Gamma]],\qquad\Gamma=1+p\mathbb Z_p\cong\mathbb Z_p,$$
where $W(k)[[\Gamma]]$ is the completed group algebra (Iwasawa algebra) of $\Gamma$,
i.e. $R=W(k)[[T]]$, of relative dimension 1. This is consistent with $h^1=1$, $h^2=0$ computed from the same Euler characteristic formula (here $d=1$, $h^0=1$, $\chi=1-1=0$, so $h^2=h^1-1=0$). **[H]** (Kronecker–Weber is classical, **[R]**.) The point of the example: the deformation ring is the completed group algebra of $\Gamma$, a power series ring in one variable, because the structure is rigid enough to have a single obstruction-free direction.

### 6.4 A neat example (hypotheses not retrieved)

Wang-Erickson's commentary (a secondary source) reports an unobstructed example for a dihedral residual representation attached to an imaginary quadratic field, with $R\cong\mathbb Z_p[[X_1,X_2,X_3]]$. The exact residual representation, the set $S$, the prime $p$ and the arithmetic hypotheses were **not retrieved**, so the chapter makes no claim about it. It is an item to retrieve. The lower bound $\dim R/pR\ge3$ of §6.2 for an odd representation is consistent with three variables, but that consistency does not identify the example.

### 6.5 Citation

B. Mazur, "Deforming Galois representations", in *Galois Groups over $\mathbb Q$* (Berkeley, CA, 1987), eds. Y. Ihara, K. Ribet, J.-P. Serre, MSRI Publications 16, Springer, 1989, pp. 385–437. **[2nd]** Pages, editors and the DOI 10.1007/978-1-4613-9649-9_7 come from the Celebratio commentary (and a Springer link in the search results); they were not checked against the printed volume. **Primary text not obtained:** the MSRI host (library.msri.org) was unreachable from the session (blocked at the network proxy), and the Springer chapter is behind a paywall, which is outside the authorization. Every statement attributed to this paper is therefore secondary. The preprint of N. Boston cited here as "to appear" gives no pages. A *different* paper, Mazur's "An introduction to the deformation theory of Galois representations," is the one used in Hajjar's notes, and should not be confused with it.

---

## 7. Hecke algebras and the foundations of modularity

Wiles's modularity proof compares the universal deformation ring $R$ of a *specified* deformation problem (with prescribed local conditions at the primes in $S$) with a corresponding Hecke algebra $\mathbb T$, and proves $R\simeq\mathbb T$ under stated hypotheses. It is not a statement about arbitrary universal deformation rings, and the chapter does not claim one. Wang-Erickson's commentary reports that Mazur "realized that the universal deformation rings he found should be given by Hecke rings, at least in certain special cases" (quoting Wiles's Fermat paper, p. 450) and treats the Eisenstein case as the first $R=\mathbb T$ result (neat case, "Proposition 14" in its own numbering). **[2nd]**

Mazur's Chapter II §19 is titled “The structure of the algebra $\mathbb T_{\mathfrak p}$” (contents list, p. 140). **[S]** The chapter makes no statement about what it proves, because its text was not read.

This is the point where the three themes meet: the Eisenstein congruence (§4) is a statement about $\mathbb T$, the deformation ring (§6) is a statement about Galois cohomology, and $R=\mathbb T$ identifies them.

---

## 8. The Coleman–Mazur eigencurve

Bibliographic data **[S]** (nLab and Wikipedia agree; MR 1696469): R. Coleman and B. Mazur, "The eigencurve", in *Galois Representations in Arithmetic Algebraic Geometry* (Durham, 1996), London Math. Soc. Lecture Note Series 254, Cambridge University Press, 1998, pp. 1–113, DOI 10.1017/CBO9780511662010.003. The volume's editors are given as A. J. Scholl and R. L. Taylor in a summary of the publisher's page. **[2nd]**

**Primary text not obtained.** Cambridge University Press hosts the volume behind a paywall and no free copy of the chapter was found. What follows about the construction is taken from Buzzard's survey "Eigenvarieties" (2006, imperial.ac.uk), which describes Coleman–Mazur in its Part II **[S]**.

**Construction, as described in a secondary source [S].** The weight space $\mathcal W$ is the rigid space whose $\mathbb C_p$-points are the continuous homomorphisms $\mathbb Z_p^\times\to\mathbb C_p^\times$; it is a disjoint union of finitely many open discs. Coleman and Mazur restrict to $p>2$ and, in the case Buzzard describes, to level $N=1$: for an affinoid $Y\subset\mathcal W$ they take the space of $r$-overconvergent modular forms of level 1 for suitable $r$, with the compact operator $U_p$, and glue the resulting Hecke algebras to obtain a rigid curve $D$. In their paper, $D$ is reduced and flat over the weight space (Proposition 7.4.5 and the remarks before Theorem 7.1.1 of Coleman–Mazur, as cited by Buzzard), a second curve $C$ is constructed by deformation theory and pseudorepresentations for odd $p$, and $D\cong C^{\mathrm{red}}$ (Theorem 7.5.1, as cited). Points of the eigencurve are overconvergent systems of finite-slope eigenvalues; in the cuspidal case they correspond bijectively to normalized overconvergent eigenforms (Buzzard, Lemma 5.9). Buzzard generalizes the Hecke-algebra construction to all primes $p$ and all levels $N\ge1$ prime to $p$ (his §§5–7); the restriction to $N=1$, $p>2$ in Coleman–Mazur is attributed there to three technical issues (pseudorepresentations at $p=2$, local conditions at primes dividing $N$, and eigenspaces for $(\mathbb Z/4)^\times$ at $p=2$).

The weight map is $\kappa:\mathcal E\to\mathcal W$. A classical eigenform of weight $k$ gives a point only as a $U_p$-eigenvector with nonzero eigenvalue (finite slope) at a level divisible by $p$, at fixed tame level: for instance a $p$-stabilization of a form of level prime to $p$. Eigenvectors with $U_p$-eigenvalue 0 are not points of the finite-slope eigencurve. The level and weight conventions beyond Buzzard's description are not verified here, and all theorem numbers above are Buzzard's citations of Coleman–Mazur, not read in the original.

**Relation to §4.** **[R]** The ordinary $p$-stabilized Eisenstein series $E_k^{\mathrm{ord}}(z)=E_k(z)-p^{k-1}E_k(pz)$ (under the appropriate weight and level hypotheses) has $U_p$-eigenvalue 1 and Hecke eigenvalues $1+\ell^{k-1}$ for $\ell\ne p$, and varies in a family; cuspidal families that are congruent to it modulo a prime are the $p$-adic analogue of the congruence of §4. This is Hida–Coleman theory and is recalled, not verified.

---

## 9. Interpretation within Topographical Orthogenetics [TOGT]

The following is **interpretation, not mathematics**. None of the rows is a theorem, and none is used elsewhere in the chapter.

| Mazur's mathematics | TOGT reading |
|---|---|
| Modular curve $X_0(N)$, $X_1(N)$ | Space of admissible configurations |
| Rational point | Arithmetic realizability |
| Eisenstein congruence $T_\ell\equiv1+\ell$ | Two structures indistinguishable at a coarser resolution |
| Residual representation $\bar\rho$ | Seed structure |
| Universal deformation ring $R_{\bar\rho}$ | Space of possible extensions of the seed |
| Obstruction in $H^2$ | Restriction on continuation |
| Eigencurve | Parameterized spectral landscape |

The unifying statement, as an interpretation: *rigidity says which structures exist, congruence says when two of them cannot be told apart at a given resolution, and deformation says how an existing structure can be continued.* Whether this reading is productive is a question about TOGT, not about Mazur.

---

## Appendix A. The quaternionic Hecke operator and the conditional Euler investigation (one page)

Status line. **Mazur's theorems are not used to establish the outstanding spectral bound.** The relation is contextual: modular curves, Hecke operators and Galois representations. `RPEigenAt` is **OPEN**; the classical proof (v2 dossier) is under review; Euler 1747 is **CONDITIONAL** on `FullLevelBound`.

**The operator.** For $p\equiv3\pmod4$, $p>3$, and an odd prime $\ell\ne p$ (so $\ell\nmid 2p$, away from the discriminant 2 of the quaternion algebra), $T_\ell=U/24$ acts on functions on $Y_p=\Gamma\backslash\mathrm{PGL}_2(\mathbb F_p)$ ($|\Gamma|=12$) by summing over the 24$(\ell+1)$ Hurwitz elements of norm $\ell$. In the Lean development `Tl` is zero at inadmissible indices (`Adm p n := Odd n ∧ ¬ p ∣ n`), and the hypothesis of `RPEigen` further restricts to primes $\ell\equiv3\pmod4$. The two exceptional eigenvectors are $\mathbf 1$ and $\chi=(\cdot/p)\circ\det$, with
$$T_\ell\mathbf1=(\ell+1)\mathbf1,\qquad T_\ell\chi=\Big(\frac\ell p\Big)(\ell+1)\chi.$$

**Quadratic-twist coefficients.** Let $\chi$ be the quadratic character of conductor $p$, $E_2^{\chi,\chi}=\sum_{n\ge1}\big(\sum_{d\mid n}\chi(n/d)\chi(d)\,d\big)q^n$. Because $\chi$ is completely multiplicative, $\chi(n/d)\chi(d)=\chi(n)$, so
$$E_2^{\chi,\chi}=\sum_{n\ge1}\chi(n)\sigma_1(n)q^n,\qquad a_\ell=\chi(\ell)(1+\ell)\ \ (\ell\ne p).$$
It has nebentype $\chi^2=1$ (even, so the weight-2 parity condition holds) and constant term 0 (since $\chi$ is nontrivial). Its level is $p^2$, the product of the conductors of the two inducing characters, so it is not at Mazur's prime level. **[H]** (definition of $E_2^{\chi,\chi}$ recalled, **[R]**.)

**Dirichlet series.** Writing $n=de$,
$$\sum_{n\ge1}\frac{\chi(n)\sigma_1(n)}{n^s}=\sum_{d,e}\frac{\chi(d)d}{(de)^s}\chi(e)=L(s-1,\chi)\,L(s,\chi),\qquad\operatorname{Re}s>2.\ \textbf{[H]}$$

**What this does and does not establish.** The matching of $a_\ell$ with the exceptional eigenvalue $(\ell/p)(\ell+1)$ is an observation about eigenvalue patterns. It establishes **neither a cuspidal (Jacquet–Langlands) transfer of $\chi$, nor the Ramanujan bound.** Jacquet–Langlands transfers only infinite-dimensional constituents, and $\chi\circ\mathrm{Nrd}$ is one-dimensional.

**The conditional spectral argument** (v2 dossier, unchanged): on the orthogonal complement of $\{\mathbf 1,\chi\}$, every Hecke eigenvalue comes from an infinite-dimensional automorphic representation $\Pi$ of the definite quaternion algebra of discriminant 2 with trivial central character, trivial at infinity. Global Jacquet–Langlands gives a cuspidal $\Pi'$ of $\mathrm{GL}_2$ of weight 2 and level $2^ap^b$; the Hecke eigenvalue equals $a_\ell$ of a newform of weight 2 with trivial character; for $\ell\nmid2p$ the Eichler–Shimura–Weil bound gives $|a_\ell|\le2\sqrt\ell$. The unsupported steps (the adelic bijection, the exact Jacquet–Langlands statement and archimedean transfer, the newform passage) are those listed in §8 of the v2 dossier, and none involves Mazur.

---

## Source-verification register (draft 4)

Method. Mazur 1977 (Numdam, 155 pages, 16.3 MB) and Mazur 1978 (Columbia copy, 1.8 MB) were downloaded in this session and text-extracted with `pdftotext`; passages were read directly in the extracted text and the printed page number taken from the running header. The OCR prints some symbols wrongly ($\le$ as "<", $\ge$ as "^" or "=>", $\ne$ as "+" or "4="). Three scan layers must be kept apart. **OCR-read:** text extraction only. **Scan-verified [P-scan]:** the printed page rendered as an image and read, here for 1977 pp. 37–38 and 1978 pp. 129–131, and independently by the reviewer for 1977 p. 38 and 1978 pp. 129–131. **Not rendered:** everything else, including 1977 p. 124 (good primes), pp. 95–96 (Eisenstein ideal and (9.7)), p. 146 and pp. 153–155 of 1978. For those pages the reviewer reports checking against the supplied text; this chapter records that report as such and does not claim its own scan check. Items not marked "primary" were read through secondary sources.

| # | Item | Status | Detail |
|---|---|---|---|
| 1 | Mazur 1977, bibliographic data | **Verified (primary + MR)** | *Publ. Math. IHÉS* 47 (1977), 33–186; 155 PDF pages; MR488287. |
| 2 | 1977 Introduction, Theorems (1)–(13) | **Verified (primary); (11) scan-verified** | (1) p. 33; (2), (3), (4), (6) p. 34; (7), (7′), (8) p. 35; (11), (12) p. 38 (page 38 rendered); (13) p. 38–39. Hypothesis of (1) is OCR "N^5", read as $N\ge5$ (supported by "N≥23" for genus ≥2 on p. 34); that page was not rendered. |
| 3 | Definition of the Eisenstein ideal | **Verified (primary)** | Chap. II §9, p. 95: generated by $1+\ell-T_\ell$ ($\ell\ne N$) and $1+w$. |
| 4 | Index $\mathbb T/I\cong\mathbb Z/n$ | **Verified (primary)** | Proposition (9.7), p. 96, statement and proof read; no residue-characteristic restriction in the statement. Upstream propositions (5.12), (9.3), (9.4), (6.5) **not traced**. |
| 5 | Eisenstein primes ↔ primes dividing $n$; Prop. (9.8) | **Verified (primary)** | p. 96. |
| 6 | Primes 2 and 3; Theorem (11) | **Partly verified** | Theorem (11) scan-verified (p. 38): $\eta_\ell=1+\ell-T_\ell$; local principality unconditional; generator iff (i), (ii), with the quartic condition when $\ell=p=2$; good-prime definition p. 124 OCR-read only. Theorem (11) conditions at $p=2$; Theorems (12), (13) odd $p$; Gorenstein statement p. 38; §16 "mainly $p\ne2$" (p. 124), §17 "$p=2$" (p. 129) read in contents list only. Sections 16–17 themselves **not read**. Nothing found on $p=3$. |
| 7 | Kubert attribution for composite orders | **Verified (primary)** | 1977 p. 35 and 1978 p. 146 remark. Kubert's own paper **not read**. |
| 8 | Mazur 1978, bibliographic data | **Verified (primary)** | *Invent. Math.* 44 (1978), 129–162, appendix by D. Goldfeld. |
| 9 | 1978 Theorem 1 (list of 12 primes), Theorem 7.1 (p. 153) | **Verified (primary + secondary)** | Michaud-Jacobs 2209.03153 gives the same list. |
| 10 | Theorem 3 (iii), p. 130 | **Scan-verified** | Prints $N\le19$ or $N=37,43,67,163$; also $N\ge17$ in the proof and $N\le17$ in the footnote. The OCR "<" was a symbol error. No inconsistency in Mazur. |
| 11 | 1978 "Theorem 4.1 (Conjecture of Ogg)", p. 146 | **Verified (primary)** | Introduction (p. 130) points to it; statement at p. 146. The earlier inconsistency was between a model summary and the OCR, not in the paper. |
| 12 | 1978 introductory table of $g$ and $v$ | **Verified (primary)** | p. 129. CM-only for $N=19,43,67,163$ follows from $v=1$ plus the printed remark. |
| 13 | Goldfeld appendix | **Located, not read** | Title and pages only. Unused. |
| 14 | Mazur 1989, bibliographic data and all statements | **Secondary only** | Celebratio commentary (Wang-Erickson) and Shahoseini 2510.12202. Primary text **not obtained** (MSRI host blocked at the proxy; Springer paywalled). |
| 15 | Coleman–Mazur, bibliographic data | **Verified (nLab, Wikipedia agree)** | LMS LN 254, CUP 1998, pp. 1–113, MR1696469. |
| 16 | Coleman–Mazur construction and theorem numbers | **Secondary only** | Via Buzzard 2006 (§§ of Part II). $p>2$, $N=1$; reduced and flat; $D\cong C^{\mathrm{red}}$. Theorem numbers are Buzzard's citations. Primary text **not obtained** (paywalled). |
| 17 | Katz–Mazur | **Weak** | Series, title, publisher from search listings only. |
| 18 | Topology references (1959, 1961) | **Recalled** | |
| 19 | Eisenstein constant term $(N-1)/24$, $U_N=-w_N$, $\eta$-quotient modularity criterion, genus formula, Tate Euler characteristic formula, Kronecker–Weber, Faltings | **Recalled** | Standard; the derivations in §§3.2–3.3, 6.2–6.3 rest on them. |
| 20 | $j$-invariants for $N=11,17,37$ | **Recalled** | Only $-121$ and $-24729001$ evaluated. |
| 21 | CM $j$-invariants | **Computed (numerical)** | 25-digit comparison; no certified error bound. |

**Unresolved, in order of importance.**

1. Mazur 1977 chap. II §§16–18 (including (18.10)) and the upstream propositions of §9 (index at residue characteristic 2 and 3 beyond the printed statement): not read.
2. Mazur 1989 and the Coleman–Mazur chapter themselves: not obtained; all statements are secondary.
3. Page images were inspected only for 1977 p. 38 and 1978 pp. 129–131. The remaining pages (notably 1977 pp. 95–96 and 124, 1978 pp. 145–146 and 153–155) rest on OCR plus the reviewer's report; render them before publication.
4. Kubert 1976, Katz–Mazur contents, the topology papers.

No repository, Lean, CI or agent work was done in this draft. `RPEigenAt` remains OPEN. Euler 1747 remains CONDITIONAL.

---

## Revision log (draft 1 → draft 2)

Corrections made after an independent audit of the manuscript and of `chk.py`. Each finding was checked here before being applied.

| # | Where | Finding | Action |
|---|---|---|---|
| R1 | §0, §3.2, §5 | Positive genus does not give finiteness (Faltings needs genus $\ge2$; genus 1 needs rank 0). | Rewritten. Mazur's Theorem (6) cited as his own result. |
| R2 | §3.1 | Isogenies must be cyclic for composite $N$. | Stated. |
| R3 | §3.3 | The $\eta$-quotient identity was checked only for primes $\le199$. | Replaced by the general derivation $r=2k$, $k=12/\gcd(12,N-1)$. Still an upper bound only. |
| R4 | §4.3 | Index theorem versus local principality, Gorenstein properties. | Distinction stated. |
| R5 | §4.5 | Constant-term heuristic unsupported (especially at residue characteristic 2). | Removed. |
| R6 | §5 | Class number one gives existence of CM examples, not the exclusion of non-CM ones. | Corrected. |
| R7 | §5, register | CM $j$-invariants are a numerical comparison. | Wording changed. |
| R8 | §6.1 | Local conditions restrict classes in $H^1$, not the coefficient module. | Corrected. Tangent-space derivation added (§6.1′). |
| R9 | §6.4 | Example lacked hypotheses. | Reduced to a no-claim note. |
| R10 | §7 | A section title does not establish a theorem. | Assertion removed. |
| R11 | §8 | Eigencurve points are finite-slope eigenvectors only. | Restricted; conventions flagged. |
| R12 | Appendix | Operator defined for every $\ell\ne p$. | Restricted to odd $\ell\ne p$; Lean admissibility and $\ell\equiv3\pmod4$ stated. |

Unchanged: all unverified references, the open primary-source retrievals (Mazur 1977 Chapter II §9 and §§16–17; Mazur 1989; Coleman–Mazur), and the status of `RPEigenAt` (OPEN) and Euler 1747 (CONDITIONAL).

### Draft 2 → draft 3

| # | Where | Change |
|---|---|---|
| D1 | §2.1 | Torsion theorem now cited from primary text (1977 Theorem (8) p. 35; 1978 Theorem 4.1 p. 146); Kubert attribution verified in Mazur's text. |
| D2 | §3.3, §3.2 | Theorems (1), (6) tagged primary; the deduction of (6) from (4) recorded. |
| D3 | §4.1 | Eisenstein ideal definition now primary (p. 95). |
| D4 | §4.2 | Index theorem now primary (Proposition (9.7), p. 96), with proof outline; maximal-ideal correspondence added (audit item E) from the printed p. 96 statements. |
| D5 | §4.3 | Gorenstein statement of p. 38 added; the index theorem and the conditions at $p=2$ separated. |
| D6 | §5 | Theorem 1 and 7.1 primary; table of $g,v$ added; the "omission of 19" resolved by OCR convention; CM-only derived from the printed table; class number one's two roles stated. |
| D7 | §6.1′, §6.2 | Fixed-determinant paragraph (audit C) and the presentation theorem for the dimension bound (audit D) added, sourced secondary. |
| D8 | §8 | Rewritten from Buzzard's survey, labelled secondary; ordinary stabilization added (audit F). |
| D9 | Appendix | Level $p^2$ wording (audit terminology). |
| D10 | §5 remark 3 | $\tau_D=\tfrac{1+i\sqrt{|D|}}2$ notation. |
| D11 | Register | Rebuilt; draft-2 register superseded. |

### Draft 3 → draft 4 (consolidated revision)

| # | Where | Change |
|---|---|---|
| E1 | §4.3, register 2, 6 | Generator is $\eta_\ell=1+\ell-T_\ell$ (scan-verified). Both conditions and the $\ell=p=2$ quartic case stated. |
| E2 | §4.3 | Local principality (unconditional) separated from the generator criterion; the quartic condition is not a restriction on principality. Good primes (p. 124) cited as OCR-read. |
| E3 | §5 Theorem 3, remark 1 | $N\le19$; $N\ge17$ in the proof; footnote $N\le17$ (replaces $N<17$). Remark 1 rewritten as scan-verified. |
| E4 | §2.1 | Lower bounds $1\le m$, $1\le\nu$ added. |
| E5 | §4.1 | Eisenstein primes defined as prime ideals containing $I$ (support of $\mathbb T/I$). |
| E6 | §5 remark 5 | Composite-degree cases dated to the 1978 paper; later status not checked. |
| E7 | §6.1 | "Fixed determinant" removed from the list of local conditions; pointed to §6.1′. |
| E8 | §6.3 | $W(k)[[\Gamma]]$ is the completed group algebra (Iwasawa algebra). |
| E9 | §7 | $R=\mathbb T$ qualified: specified deformation problems, stated hypotheses. |
| E10 | Register | OCR-read, scan-verified and not-rendered layers separated; reviewer's report recorded as such. |

Unchanged: Mazur 1989 and Coleman–Mazur remain secondary only; `RPEigenAt` OPEN; Euler 1747 CONDITIONAL; not for publication.
