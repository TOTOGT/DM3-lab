#!/usr/bin/env python3
"""Generates the dm3-lab site (static HTML, no build step at deploy time).
Run from the repo root:  python3 tools/build_site.py
All pages share assets/site.css. Content is data in this file; the ledger table on
integrity.html is the unmodified table from the 2026-10-30 homepage (assets/ledger_table.html)."""
import math, os, html

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))  # repo root (this file lives in tools/)
ASOF = "7 December 2026"
ASOF_ISO = "2026-12-07"
EMAIL = "g6llc@proton.me"

NAV = [("research.html", "Research", ("research", "euler")),
       ("infrastructure.html", "Infrastructure", ("infrastructure", "phat")),
       ("products.html", "Products", ("products", "ai4")),
       ("founder.html", "Founder", ("founder",)),
       ("integrity.html", "Record", ("integrity", "reproducibility", "publications", "archive")),
       ("collaborate.html", "Collaborate", ("collaborate",))]
RECORD = [("integrity.html", "Integrity ledger"), ("reproducibility.html", "Reproducibility"),
          ("publications.html", "Publications and repositories"), ("archive.html", "Archive")]

FONTS = ('<link rel="preconnect" href="https://fonts.googleapis.com">'
         '<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>'
         '<link href="https://fonts.googleapis.com/css2?family=Inter:wght@400;500;600&'
         'family=Newsreader:ital,opsz,wght@0,6..72,400;0,6..72,500;1,6..72,400&display=swap" rel="stylesheet">')

def mark():
    pts = []
    for i in range(0, 200):
        t = i * 0.12
        r = 1 + 1.35 * math.exp(-0.21 * t)
        pts.append("%.1f,%.1f" % (16 + 5.2 * r * math.cos(t), 16 + 5.2 * r * math.sin(t)))
    return ('<svg viewBox="0 0 32 32" aria-hidden="true"><circle cx="16" cy="16" r="5.2" fill="none" stroke="#8a5a22" stroke-width="1.4"/>'
            '<polyline points="%s" fill="none" stroke="#0b1f3a" stroke-width="1.2"/></svg>' % " ".join(pts[:150]))

def spiral_svg():
    cx = cy = 200; k = 78
    pts = []
    for i in range(0, 330):
        t = i * 0.062
        r = 1 + 1.35 * math.exp(-0.21 * t)
        pts.append("%.1f,%.1f" % (cx + k * r * math.cos(t), cy - k * r * math.sin(t)))
    rings = "".join('<circle cx="200" cy="200" r="%d" fill="none" stroke="#e1dccf" stroke-width="1"/>' % (k * f) for f in (0.5, 1.5, 2.0))
    return ('<svg viewBox="0 0 400 400" role="img" aria-label="A trajectory spiralling inward to a circular limit cycle">'
            + rings +
            '<line x1="10" y1="200" x2="390" y2="200" stroke="#d8d2c4"/><line x1="200" y1="10" x2="200" y2="390" stroke="#d8d2c4"/>'
            '<circle cx="200" cy="200" r="%d" fill="none" stroke="#8a5a22" stroke-width="1.8"/>' % k +
            '<polyline points="%s" fill="none" stroke="#0b1f3a" stroke-width="1.7" stroke-linejoin="round"/>' % " ".join(pts) +
            '<circle cx="%.1f" cy="%.1f" r="3.6" fill="#0b1f3a"/>' % (cx + k * 2.35, cy) +
            '<text x="%d" y="%d" font-family="Inter,Arial,sans-serif" font-size="11" fill="#66728a">limit cycle r = 1</text>' % (cx + 6, cy - k - 8) +
            '</svg>')

def helix_svg():
    pts = []
    for i in range(0, 420):
        t = i * 0.045
        x, y, z = math.cos(t), math.sin(t), 0.16 * t
        px = 200 + 95 * x + 38 * y
        py = 330 - 36 * z * 3.2 + 30 * y - 0
        pts.append("%.1f,%.1f" % (px, py))
    base = []
    for i in range(0, 121):
        t = i * 2 * math.pi / 120
        base.append("%.1f,%.1f" % (200 + 95 * math.cos(t) + 38 * math.sin(t), 330 + 30 * math.sin(t)))
    return ('<svg viewBox="0 0 400 360" role="img" aria-label="A curve winding upward around a cylinder over a circle">'
            '<polyline points="%s" fill="none" stroke="#c9c2b2" stroke-width="1.2" stroke-dasharray="4 4"/>' % " ".join(base) +
            '<line x1="200" y1="332" x2="200" y2="20" stroke="#e1dccf"/>'
            '<polyline points="%s" fill="none" stroke="#0b1f3a" stroke-width="1.7" stroke-linejoin="round"/>' % " ".join(pts) +
            '<text x="212" y="30" font-family="Inter,Arial,sans-serif" font-size="11" fill="#66728a">z</text>'
            '</svg>')

def layers_svg():
    rows = [("Lean kernel", "independent verification; unchanged by PHAT", "#0b1f3a", "#fff"),
            (".ckfu", "mathematical seed and parameters; never carries its interpreter", "#fff", "#0b1f3a"),
            ("PHAT lexicon", "shared vocabulary; versioned and hash-referenced", "#fff", "#0b1f3a"),
            ("PHAT runtime", "parsing, composition, expansion; installed once", "#fff", "#0b1f3a")]
    out = ['<svg viewBox="0 0 420 250" role="img" aria-label="Four permanent layers of the PHAT architecture">']
    for i, (a, b, fill, txt) in enumerate(rows):
        y = 10 + i * 58
        out.append('<rect x="10" y="%d" width="400" height="50" fill="%s" stroke="#0b1f3a"/>' % (y, fill))
        out.append('<text x="24" y="%d" font-family="Newsreader,Georgia,serif" font-size="17" fill="%s">%s</text>' % (y + 22, txt, a))
        out.append('<text x="24" y="%d" font-family="Inter,Arial,sans-serif" font-size="11" fill="%s" opacity=".85">%s</text>' % (y + 39, txt, b))
    out.append('</svg>')
    return "".join(out)

def chip(kind, text):
    return '<span class="chip c-%s">%s</span>' % (kind, text)

def page(fname, title, desc, body, current=None, kicker_page=None):
    stem = fname[:-5]
    nav = "".join('<a href="%s"%s>%s</a>' % (h, ' aria-current="page"' if stem in grp else "", t) for h, t, grp in NAV)
    sub = ""
    if stem in ("integrity", "reproducibility", "publications", "archive"):
        sub = '<nav class="subnav" aria-label="Record"><div class="wrap">' + "".join('<a href="%s"%s>%s</a>' % (h, ' aria-current="page"' if h == fname else "", t) for h, t in RECORD) + '</div></nav>'
    elif stem == "euler":
        sub = '<nav class="subnav" aria-label="Research"><div class="wrap"><a href="research.html">Research</a><a href="euler.html" aria-current="page">Euler mathematical formalization</a><a href="reproducibility.html#euler">Technical record</a></div></nav>'
    elif stem == "phat":
        sub = '<nav class="subnav" aria-label="Infrastructure"><div class="wrap"><a href="infrastructure.html">Infrastructure</a><a href="phat.html" aria-current="page">PHAT and SLU</a></div></nav>'
    elif stem == "ai4":
        sub = '<nav class="subnav" aria-label="Products"><div class="wrap"><a href="products.html">Products</a><a href="ai4.html" aria-current="page">AI4 platform and AI4 Immigration</a></div></nav>'
    doc = f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{html.escape(title)}</title>
<meta name="description" content="{html.escape(desc)}">
<meta name="theme-color" content="#0b1f3a">
{FONTS}
<link rel="stylesheet" href="assets/site.css">
</head>
<body>
<a class="skip" href="#main">Skip to content</a>
<header class="site-header"><div class="wrap">
  <a class="brand" href="index.html" aria-label="dm3-lab home">{mark()}<div><b>dm3-lab</b><span>Mathematics · Verification · AI</span></div></a>
  <nav class="site-nav" aria-label="Primary">{nav}</nav>
</div></header>
{sub}
<main id="main">
{body}
</main>
<footer class="site-footer"><div class="wrap">
  <div class="foot-grid">
    <div><h4>dm3-lab</h4>
      <p>An independent laboratory for computational mathematics, formal verification and applied artificial intelligence. Newark, New Jersey.</p>
      <p><a href="mailto:{EMAIL}">{EMAIL}</a></p></div>
    <div><h4>Laboratory</h4><ul>
      <li><a href="research.html">Research</a></li><li><a href="infrastructure.html">Infrastructure</a></li>
      <li><a href="products.html">Products</a></li><li><a href="founder.html">Founder</a></li></ul></div>
    <div><h4>Record</h4><ul>
      <li><a href="integrity.html">Research integrity ledger</a></li><li><a href="reproducibility.html">Reproducibility</a></li>
      <li><a href="publications.html">Publications and repositories</a></li><li><a href="collaborate.html">Collaboration and contact</a></li><li><a href="archive.html">Archive</a></li></ul></div>
  </div>
  <div class="legal">dm3-lab is operated by G6 LLC, Newark, NJ. Page last revised {ASOF_ISO}. Written with substantial assistance from Claude (Anthropic) and checked by scripts and the Lean kernel; the principal is responsible for every statement.</div>
  <p class="stamp">Code: <a href="https://github.com/TOTOGT/DM3-lab/blob/main/LICENSE">MIT</a> · Text: <a href="https://creativecommons.org/licenses/by-nc-nd/4.0/">CC BY-NC-ND 4.0</a> · © 2026 G6 LLC<br>Research author: Pablo Nogueira Grossi.<br>Papers deposited on Zenodo carry the licenses shown on their respective records.</p>
</div></footer>
</body>
</html>
"""
    open(os.path.join(ROOT, fname), "w", encoding="utf-8").write(doc)

def head(kicker, h1, lede, extra=""):
    return f"""<section class="hero"><div class="wrap narrow-wrap">
<p class="kicker">{kicker}</p><h1>{h1}</h1><p class="lede">{lede}</p>{extra}</div></section>"""

def sec(kicker, h2, inner, cls=""):
    return f"""<section class="rule-top {cls}"><div class="wrap">
<div class="sec-head"><p class="kicker">{kicker}</p><h2>{h2}</h2></div>
{inner}</div></section>"""


four = """<div class="four">
<div><h3>Completed research</h3><p>Results whose checks have been run and whose limits are written beside them. Listed in the integrity ledger.</p></div>
<div><h3>Ongoing experiments</h3><p>Work in progress, including negative and inconclusive results, which are kept.</p></div>
<div><h3>Prospective capabilities</h3><p>Directions under consideration. Not implemented and not offered.</p></div>
<div><h3>Commercial products</h3><p>What dm3-lab builds for use outside the laboratory, described separately from research.</p></div>
</div>"""

def row(n, title, desc, status, links):
    return f'<div class="row"><div class="n">{n}</div><div><h3>{title}</h3><p>{desc}</p></div><div class="meta">{status}<br><br>{links}</div></div>'

def block(id_, kicker, h, chips, text):
    return f'<section class="rule-top" id="{id_}"><div class="wrap"><div class="sec-head"><p class="kicker">{kicker}</p><div><h2>{h}</h2><p>{chips}</p></div></div><div class="narrow">{text}</div></div></section>'


# =========================================================================== v2 pages
def tier(kicker, title, items):
    lis = "".join("<li>%s<small>%s</small></li>" % (a, b) for a, b in items)
    return '<div class="tier"><p class="kicker">%s</p><h3>%s</h3><ul>%s</ul></div>' % (kicker, title, lis)

def tiers_html():
    return ('<div class="tiers">' +
        tier("dm3-lab — Research", "Foundational mathematics and applied science", [
            ('<a href="research.html#po">Principia Orthogona</a>', "The foundation series"),
            ('<a href="research.html#euler">Euler mathematical formalization</a>', "A formal proof effort"),
            ('<a href="research.html#math">Computational and applied mathematics</a>', "Models and checks"),
            ('<a href="research.html#econ">Economics and institutional research</a>', "Design stage"),
            ('<a href="research.html#phys">Physics and chemistry</a>', "Selectivity and media")]) +
        '<div class="tier-link"><span>informs</span></div>' +
        tier("dm3-lab — Infrastructure", "Tools for checking claims", [
            ('<a href="infrastructure.html#axle">AXLE</a>', "Formal verification corpus and tooling"),
            ('<a href="phat.html">PHAT</a>', "Knowledge compression research"),
            ('<a href="phat.html#slu">SLU</a>', "Human-readable formal language, design stage"),
            ('<a href="infrastructure.html#zk">Zero-knowledge certification</a>', "Prospective; not implemented")]) +
        '<div class="tier-link"><span>supports</span></div>' +
        tier("dm3-lab — Products", "Applied AI", [
            ('<a href="ai4.html#platform">AI4 platform</a>', "Applied AI product platform"),
            ('<a href="ai4.html#immigration">AI4 Immigration</a>', "First application area; prototype"),
            ('<a href="ai4.html#future">Future applications</a>', "Roadmap only")]) +
        '</div>')

# ----------------------------------------------------------------------------- home
home_status = """<div class="tablewrap"><table>
<thead><tr><th>Subject</th><th>Status</th><th>As of 7 December 2026</th></tr></thead><tbody>
<tr><td class="item">Euler mathematical formalization</td><td class="stat"><span class="chip c-verified">Kernel check passed in CI</span></td><td>The final theorem and every gate of the verification workflow passed in run 10 (7 December 2026), with only the standard axioms. Fidelity to the source theorem is checked by reading; independent external review is outstanding. <a href="euler.html">Details</a></td></tr>
<tr><td class="item">PHAT</td><td class="stat"><span class="chip c-negative">Negative or inconclusive</span></td><td>No measured advantage over ordinary Lean has been shown. Small pilots by one researcher. <a href="phat.html">Details</a></td></tr>
<tr><td class="item">AXLE theorem counts</td><td class="stat"><span class="chip c-unaudited">Unaudited</span></td><td>Figures are the founder’s; an independent witness is sought. <a href="infrastructure.html#axle">Details</a></td></tr>
<tr><td class="item">SLU, zero-knowledge certification</td><td class="stat"><span class="chip c-prospective">Prospective</span></td><td>Design discussion only. Neither is implemented.</td></tr>
<tr><td class="item">AI4 Immigration</td><td class="stat"><span class="chip c-progress">Prototype</span></td><td>A working prototype on synthetic cases. Not a released product; not legal advice. <a href="ai4.html#immigration">Details</a></td></tr>
</tbody></table></div>"""

index_body = f"""
<section class="hero"><div class="wrap"><div class="hero-grid">
<div>
<p class="kicker">Independent laboratory · Newark, New Jersey</p>
<h1>Computational mathematics, formal verification and applied AI.</h1>
<p class="lede">dm3-lab studies mathematics that can be checked by machine, builds infrastructure to check claims, and develops AI4, an applied artificial intelligence platform. Every claim on this site carries a status and a source.</p>
<div class="actions"><a class="btn primary" href="research.html">Research</a><a class="btn" href="ai4.html">AI4</a><a class="btn" href="integrity.html">Research integrity ledger</a></div>
</div>
<figure class="illus">{spiral_svg()}<figcaption class="cap">Illustration: a trajectory approaching a limit cycle, computed from r = 1 + 1.35 e<sup>−0.21 t</sup>. Not data.</figcaption></figure>
</div></div></section>

<section class="rule-top"><div class="wrap">
<div class="sec-head"><p class="kicker">Structure</p><h2>Research informs infrastructure. Infrastructure supports products.</h2></div>
{tiers_html()}
<p class="small" style="margin-top:1.2rem;max-width:46rem">The arrows describe intent and dependency, not delivery. A research line is not a product, and not every result is implemented in the tiers below it. Each page says what is done, what is under way and what is only prospective.</p>
</div></section>

<section class="rule-top"><div class="wrap">
<div class="sec-head"><p class="kicker">How to read this site</p><h2>Four kinds of statement, kept apart.</h2></div>
{four}
<p class="small" style="margin-top:1.2rem">A claim moves between these categories only when its evidence changes. Corrections, limits and withdrawn claims stay on the <a href="integrity.html">integrity ledger</a>.</p>
</div></section>

<section class="band"><div class="wrap two">
<div><p class="kicker">Product platform</p><h2>AI4</h2></div>
<div><p>AI4 is the applied artificial intelligence product platform developed by dm3-lab. AI4 Immigration is its first application area; it does not define the company or the platform.</p>
<p>The first application is a working prototype tested on synthetic cases. It is not a released product.</p>
<p><a class="btn" href="ai4.html">About AI4</a></p></div>
</div></section>

<section><div class="wrap">
<div class="sec-head"><p class="kicker">Current status</p><h2>Where the work stands.</h2></div>
{home_status}
<p class="cap" style="margin-top:.8rem">Status statements are dated. The authoritative records are linked from each page.</p>
</div></section>

<section class="rule-top"><div class="wrap three">
<div class="col-rule"><h3>Open source</h3><p>Lean sources, scripts and manuscripts are public. <a href="publications.html#repos">Repositories</a></p></div>
<div class="col-rule"><h3>Reproducibility</h3><p>CI receipts, pinned toolchains and check scripts. <a href="reproducibility.html">Records</a></p></div>
<div class="col-rule"><h3>Collaboration</h3><p>Research collaboration, institutional pilots and investment inquiries. <a href="collaborate.html">Write to the laboratory</a></p></div>
</div></section>
"""
page("index.html", "dm3-lab — mathematics, formal verification and applied AI",
     "dm3-lab is an independent laboratory for computational mathematics, formal verification and applied artificial intelligence. AI4 is its product platform.", index_body)

# ----------------------------------------------------------------------------- research
def connect(text):
    return '<p class="note-box"><strong>Connection to the rest of the lab.</strong> %s</p>' % text

research_body = head("dm3-lab — Research", "Foundational mathematics and applied science.",
    "Five research lines. Each section separates what has been done, what is under way and what is not claimed. Results appear in the ledger only when a check exists for them.") + \
block("po", "01", "Principia Orthogona", chip("progress", "Ongoing") + " " + chip("unaudited", "Core theorems unaudited"),
  f"""<div class="two"><div>
<p><strong>The foundation series.</strong> The dm³ system, a class of dissipative dynamical systems with a hyperbolic limit cycle defined by eight axioms, with an operator algebra and an embedding in contact geometry, is set out in <em>Generative Contact Mechanics</em>, the lab’s foundation text. It was submitted to a journal in 2026; no acceptance is claimed. Further monographs are deposited on Zenodo under the series name.</p>
<p><strong>Why contact geometry.</strong> A Hamiltonian flow on a symplectic manifold preserves volume and cannot have an attracting limit cycle. A contact flow can dissipate.</p>
<p><strong>Done.</strong> A script checks the identification of the contact form with the Gibbs form with the heat term removed. It is an algebraic identity, so the check is a sanity test.</p>
<p><strong>Not claimed.</strong> The four theorems of the foundation text have not been independently audited or formalized.</p>
{connect("Supplies the mathematical language the laboratory works in. No product on this site depends on it.")}</div>
<figure class="illus">{helix_svg()}<figcaption class="cap">Illustration: a curve winding upward over a circle, the kind of orbit a contact flow can carry. Computed, not data.</figcaption></figure></div>""") + \
block("euler", "02", "Euler mathematical formalization", chip("verified", "Kernel check passed in CI") + " " + chip("open", "External review outstanding"),
  f"""<p>A Lean 4 formalization of Euler’s 1747 statement on sums of two integers whose prime factors are all congruent to 1 modulo 4. The mathematical result it targets is due to other authors; the formalization is dm3-lab’s.</p>
<p><a href="euler.html">Objective, status and attribution →</a> · <a href="reproducibility.html#euler">Full technical record →</a></p>
{connect("Euler is where the laboratory met its verification problems in practice: checking that a formal statement says what the source says, composing separately built libraries, and keeping a receipt for every step. These motivated the infrastructure work on AXLE, PHAT and SLU.")}""") + \
block("math", "03", "Computational and applied mathematics", chip("progress", "Ongoing"),
  f"""<p><strong>Under way.</strong> Lean formalization of a toy dm³ flow; a draft paper on contact links of orthogonal quiver varieties (version 0.1, not deposited, no link to the dm³ systems claimed); reproducible numerical scripts published with the papers that use them.</p>
<p><strong>Not claimed.</strong> Results that are not yet in the <a href="integrity.html">ledger</a>.</p>
{connect("Gives the verification infrastructure real mathematics to check, including the failures.")}""") + \
block("econ", "04", "Economics and institutional research", chip("prospective", "Design stage"),
  f"""<p>A draft audit design, the <em>Forced Urgency Gap</em> pilot (draft 0.1, July 2026), proposes to measure how time pressure turns into price for urban residents, using public data for Newark and New York. It is a design for a study. It reports no results and nothing about it is in the ledger.</p>
{connect("Independent of the product work. It would be published under the same status rules as every other line.")}""") + \
block("phys", "05", "Physics and chemistry", chip("progress", "Ongoing"),
  f"""<p><strong>Chemistry.</strong> A model of why two zeolites with the same acid chemistry select different products, with a Lean-checked core. The paper is deliberately narrow: what could not be derived was cut, and what is open is stated as open. Its quantitative fit to measured selectivities is still open, and the lab is looking for a catalysis partner to test published, falsifiable predictions (see <a href="collaborate.html">collaboration</a>).</p>
<p><strong>Physics.</strong> Criticality thresholds in one-dimensional multiplying media with aperiodic structure; code and manuscript are public.</p>
{connect("The selectivity model is the lab’s most complete example of a claim with a status attached to every step. It is not part of any product.")}""")
page("research.html", "Research — dm3-lab",
     "dm3-lab research: Principia Orthogona, Euler mathematical formalization, computational and applied mathematics, economics and institutional research, physics and chemistry.", research_body)

# ----------------------------------------------------------------------------- euler (institutional)
euler_body = head("Research · Euler mathematical formalization", "Euler’s 1747 statement, formalized in Lean 4.",
  f"A machine-checked formalization effort. Status as of {ASOF}: the Lean kernel check passed in continuous integration (run 10); external review is outstanding.") + f"""
<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">Objective</p><h2>What the project sets out to do.</h2></div>
<div class="narrow">
<p>The classical statement is that every positive integer congruent to 2 modulo 4 is a sum of two positive integers whose prime factors are all congruent to 1 modulo 4. The number 1 counts, which covers 2 = 1 + 1. The formal theorem is <code>F8Final.euler_1747_unconditional</code>.</p>
<p>The aim is a kernel-checked proof with only the three standard axioms (propext, Classical.choice, Quot.sound), together with a verified link between the formal statement and the theorem it is meant to express.</p>
</div></div></section>

<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">Current verified status</p><h2>Three layers, not one claim.</h2></div>
<div class="tablewrap"><table><thead><tr><th>Layer</th><th>Status</th><th>Where it stands</th></tr></thead><tbody>
<tr><td class="item">Lean kernel check</td><td class="stat"><span class="chip c-verified">Passed in CI</span></td><td>In run 10 the final theorem compiled with only the three standard axioms, the exact statement was asserted to the kernel, two deliberately wrong statements were rejected, and a theorem using an unauthorized axiom was rejected by the allow-list. This is a continuous-integration result read from the run record; it does not settle the layers below.</td></tr>
<tr><td class="item">Fidelity to the original theorem</td><td class="stat"><span class="chip c-checked">Checked by reading</span></td><td>The formal definition was compared with the wording of the source theorem. The kernel-checked restatement in run 10 shows the Lean predicate equals the stated one; whether that predicate expresses the source theorem is the part checked by reading.</td></tr>
<tr><td class="item">Independent external review</td><td class="stat"><span class="chip c-open">Outstanding</span></td><td>No outside referee has reviewed the formalization or the source argument. Reviewers are sought; see <a href="collaborate.html">collaboration</a>.</td></tr>
</tbody></table></div>
<p class="cap" style="margin-top:.8rem">The full step-by-step record, including the failed workflow runs and how each was corrected, is in the <a href="reproducibility.html#euler">reproducibility record</a>.</p></div></section>

<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">Attribution</p><h2>Whose mathematics this is.</h2></div>
<div class="narrow">
<p>The mathematical theorem is Theorem 1.1 of a preprint by Howe, Huffman, Kohlmeyer and Kruer (hexagonmath.org, November 2026). That preprint has not been refereed and was produced primarily by an AI system under human direction. The Lean development relies on an external Ramanujan–Petersson formalization, pinned at a fixed commit and not independently audited by dm3-lab. Credit for the mathematics belongs to those authors. dm3-lab’s contribution is the formalization, the statement-fidelity work and the verification infrastructure.</p>
</div></div></section>

<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">Research significance</p><h2>Why it matters to the laboratory.</h2></div>
<div class="narrow">
<p>If the source argument stands and the remaining kernel gate passes, a long-standing statement would have a machine-checked proof. That depends on the review still outstanding, and it is not claimed here.</p>
<p>Independently of that outcome, the project is a worked case of auditing an AI-produced mathematical source against a formal statement. It exposed three distinct problems that the laboratory now studies as infrastructure: whether a formal statement says what its source says, whether separately built libraries can be composed, and whether a verification pipeline can be trusted not to hide its own failures.</p>
</div></div></section>

<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">Records</p><h2>Where to look.</h2></div>
<div class="two"><ul class="plain">
<li><a href="reproducibility.html#euler">Full technical record</a> — pipeline, run history and toolchain pins</li>
<li><a href="https://github.com/TOTOGT/DM3-lab/actions/workflows/f8-unconditional-euler.yml">Workflow runs</a> — logs and receipts</li>
<li><a href="integrity.html">Research integrity ledger</a></li></ul>
<ul class="plain">
<li><a href="euler/index.html">Worked example (16 November 2026)</a> — an earlier record, kept as written</li>
<li><a href="euler/Euler1747-referee-brief-v8.pdf">Referee brief, version 8</a> (PDF)</li>
<li><a href="https://github.com/TOTOGT/DM3-lab/tree/main/euler">euler/ in the repository</a></li></ul></div></div></section>
"""
page("euler.html", "Euler mathematical formalization — dm3-lab",
     "Objective, current verified status, attribution and significance of dm3-lab's Lean 4 formalization of Euler's 1747 statement. The Lean kernel check passed in continuous integration (run 10); external review is outstanding.", euler_body)

# ----------------------------------------------------------------------------- infrastructure
infra_body = head("dm3-lab — Infrastructure", "Tools for checking claims.",
  "Infrastructure is what makes a mathematical or applied claim inspectable by someone else. It is built from the research and is meant to support the products. Most of it is research or design; the status of each part is stated.") + block("axle", "01", "AXLE", chip("unaudited", "Counts unaudited"),
  """<p>AXLE is a Lean 4 corpus and the tooling around it: a registry of theorems, a verifier that rebuilds the corpus and reads per-declaration axiom reports, and a rule that only the three standard axioms are accepted.</p>
<p><strong>Figures as the founder states them (July 2026):</strong> 1,071 theorems proved and 90 with <code>sorry</code> across the corpus; a registry of 1,161 entries. These counts have not been independently reproduced. A credentialed third party who can run the build and confirm them is sought.</p>
<p><strong>Role in products.</strong> The design of AI4 Immigration names AXLE as the intended place where its rules would be stated and checked. In the current prototype the rules are checked by executable tests, not by AXLE or Lean; formalizing them is a stated next step.</p>
<p><strong>Not claimed.</strong> That a counted theorem says what its name says. A passing check shows the kernel accepted the statement as written.</p>""") + block("phat", "02", "PHAT", chip("progress", "Ongoing experiments") + " " + chip("negative", "No advantage shown"),
  """<p>A research programme asking whether accumulated, verified mathematics can become the language in which the next questions are posed. Lean remains the independent verification layer. Every measured comparison to date is negative or inconclusive, and the whole record is public.</p>
<p><a href="phat.html">Programme and research record →</a></p>""") + block("slu", "03", "SLU", chip("prospective", "Design stage"),
  """<p>A design for formal mathematics that carries human language, notation and executable code as one object, so that mathematics does not become unreadable to people as it becomes readable to machines. No implementation exists and nothing has been tested.</p>
<p><a href="phat.html#slu">Design note →</a></p>""") + block("zk", "04", "Prospective zero-knowledge certification", chip("prospective", "Prospective · not implemented"),
  """<p>The question under consideration is whether a party could be convinced that a formal claim holds without receiving the whole proof or the data behind it. This is a prospective research direction. No prototype, library or product exists, and nothing on this site should be read as offering it.</p>""") + block("review", "05", "Formal-claim review", chip("prospective", "Proposed service · under validation"),
  """<p>A proposed review of a formal claim: record the intended statement and its allowed inputs, inspect assumptions, quantifiers and vacuous conclusions, reproduce the proof under a pinned build, and issue a review record with findings and remaining uncertainty. It builds on the Euler work and on AXLE’s axiom reports. The lab has not published terms, and it has not established that buyers want this.</p>""")
page("infrastructure.html", "Infrastructure — dm3-lab",
     "dm3-lab infrastructure: AXLE, PHAT, SLU, and prospective zero-knowledge certification.", infra_body)

# ----------------------------------------------------------------------------- products
products_body = head("dm3-lab — Products", "AI4 and its applications.",
  "AI4 is the applied artificial intelligence product platform developed by dm3-lab. AI4 Immigration is its first application area, not a separate definition of the company.") + f"""
<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">Status</p><h2>Prototype stage.</h2></div>
<div class="rows">
{row("01", "AI4 platform", "A product platform for applied AI in which a language model reads and explains, and checkable rules decide. The pattern was worked out in the first application and is meant to generalize.", chip("progress", "Design and prototype"), '<a href="ai4.html#platform">Details</a>')}
{row("02", "AI4 Immigration", "The first application area: helping a person prepare an immigration case and checking the draft package against the rules it depends on. A working prototype exists, tested on synthetic cases. It is not a released product and it is not legal advice.", chip("progress", "Prototype"), '<a href="ai4.html#immigration">Details</a>')}
{row("03", "Future domain-specific applications", "Other domains in which the same pattern might apply. Roadmap only. No development is claimed beyond the first application.", chip("prospective", "Roadmap only"), '<a href="ai4.html#future">Details</a>')}
</div>
<p class="small" style="margin-top:1.2rem;max-width:46rem">This site publishes no pricing, customers, revenue or valuations for any product. Research results are not product claims, and products do not borrow the research ledger’s credibility; see <a href="integrity.html">what has been checked</a>.</p>
</div></section>
"""
page("products.html", "Products — dm3-lab",
     "dm3-lab products: the AI4 platform, AI4 Immigration, and future domain-specific applications.", products_body)

# ----------------------------------------------------------------------------- ai4
ai4_body = head("Products · AI4", "The AI4 platform and AI4 Immigration.",
  "AI4 is the applied artificial intelligence product platform developed by dm3-lab. AI4 Immigration is its first application area. This page describes only what has been built and tested.") + block("platform", "01", "AI4 platform", chip("progress", "Design and prototype"),
  """<p><strong>The pattern.</strong> A language model reads documents and answers and turns them into structured facts. Rules are written once and applied by checkable logic, not by the model. The output shows what passes, what conflicts and which rule applies. The first application follows this pattern; the platform is meant to carry it to other domains.</p>
<p><strong>Not claimed.</strong> That a language model is already connected: in the current prototype the extractor is rule-based, and the language-model interface is a design. That a platform exists separately from this first application. No performance, accuracy or outcome claims are made.</p>""") + block("immigration", "02", "AI4 Immigration", chip("progress", "Prototype · synthetic cases only") + " " + chip("checked", "Tests pass"),
  """<p><strong>What the prototype does.</strong> It asks for facts in English, Spanish or Portuguese and stores each value with the user’s exact words as provenance. It checks completeness, conditional sections, field formats, date arithmetic and contradictions, lists the supporting documents a form calls for, and writes a draft PDF for the user to review. It never chooses a form, an eligibility category or a strategy, and it contains no signing or submission code; an automated test asserts this.</p>
<p><strong>Forms covered.</strong> AR-11 is fully mapped. I-751 and I-829 are partial: identity and address fields and the main date windows. The date rules for I-751 and I-829 come from the official instructions; the AR-11 timing rule is still unverified.</p>
<p><strong>Tests.</strong> 41 automated tests pass. They check executable rules. They are not a Lean proof, and a Lean statement of the date and conditional-section logic is a stated next step.</p>
<p><strong>What it is not.</strong> It is not a released product, it is not legal advice, and it has not been evaluated with real applicants or reviewed by an attorney or accredited representative. It has been run on synthetic cases only. The translations are machine-drafted and need native review. The name is provisional.</p>""") + block("future", "03", "Future domain-specific applications", chip("prospective", "Roadmap only"),
  """<p>Other domains in which the same pattern might apply have been listed as possibilities: legal and family forms, mortgage and home-equity lending, insurance, housing, benefits and education. They are a list of ideas. No work on them is claimed, and none is offered.</p>""") + """
<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">Interest</p><h2>Institutions and investors.</h2></div>
<div class="narrow"><p>Institutions interested in a scoped pilot, and investors, can write to the laboratory. See <a href="collaborate.html">collaboration</a>. No pilot, customer or partnership is claimed on this site.</p></div></div></section>
"""
page("ai4.html", "AI4 — dm3-lab",
     "AI4 is dm3-lab's applied AI product platform. AI4 Immigration, its first application area, is a prototype tested on synthetic cases; it is not legal advice.", ai4_body)

# ----------------------------------------------------------------------------- founder
founder_body = head("Founder", "Pablo Nogueira Grossi.",
  "Founder and principal of dm3-lab. Biographical details below are as supplied by the founder from his own résumé; they have not been independently verified by this site.") + f"""
<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">Role</p><h2>Leadership.</h2></div>
<div class="narrow"><p>Pablo Nogueira Grossi founded and leads dm3-lab and is the sole member of G6 LLC, a New Jersey limited liability company formed in 2025 that operates the laboratory. He is the principal investigator on the lab’s research and is responsible for every statement on this site. The lab has a single full member of staff at present: no team is claimed.</p></div></div></section>

<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">Background</p><h2>Banking, compliance and mathematics.</h2></div>
<dl class="facts narrow">
<dt>Banking</dt><dd>International banking and relationship management: Banco do Brasil (Brasília and New York), cross-border trade finance and foreign exchange; JPMorgan Chase (New York), relationship-management analyst and securities-finance analyst, FINRA-registered representative.</dd>
<dt>Education sector</dt><dd>Academic coordinator and school director at English-language schools in Elizabeth, New Jersey, responsible for operations, enrollment and federal compliance for international-student programs.</dd>
<dt>Education</dt><dd>BBA in Finance (2015) and BA in Economics (2013), Zicklin School of Business, Baruch College, CUNY. Earlier bachelor’s degree in Brasília, Brazil.</dd>
<dt>Languages</dt><dd>English and Portuguese.</dd>
<dt>Research</dt><dd>Author of the Principia Orthogona series and of the lab’s Lean 4 development. ORCID <a href="https://orcid.org/0009-0000-6496-2186">0009-0000-6496-2186</a>. Code at <a href="https://github.com/TOTOGT">github.com/TOTOGT</a>.</dd>
</dl></div></section>

<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">Why it matters here</p><h2>Two habits carried over.</h2></div>
<div class="two">
<div class="col-rule"><h3>Documents, rules and audit trails</h3><p>Years in regulated finance and in federally supervised education programs, where a process failure is a regulatory failure. This is the background behind the design of AI4 Immigration, which treats a form and its rules as something to be checked, not guessed.</p></div>
<div class="col-rule"><h3>Publishing the failures</h3><p>The laboratory’s habit of keeping corrections visible is the principal’s: his own corpus was audited, claims that did not hold were withdrawn, and the withdrawals are on the <a href="integrity.html">integrity ledger</a>.</p></div></div></div></section>

<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">Contact</p><h2>Reach the principal.</h2></div>
<p class="narrow"><a href="mailto:{EMAIL}">{EMAIL}</a> · Newark, New Jersey. For collaboration, pilots or investment, see <a href="collaborate.html">collaboration</a>.</p></div></section>
"""
page("founder.html", "Founder — dm3-lab",
     "Pablo Nogueira Grossi, founder and principal of dm3-lab.", founder_body)

# ----------------------------------------------------------------------------- collaborate
collab_body = head("Collaborate", "Research collaboration, institutional pilots and investment inquiries.",
  "dm3-lab is an early-stage laboratory. This site publishes no revenue, valuations, customers or partnerships, because none are being claimed.") + f"""
<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">Research collaboration</p><h2>What would help most.</h2></div>
<div class="rows">
{row("01", "Referees for Euler", "Mathematicians willing to review the Euler formalization and the statement-fidelity argument, and the source preprint it rests on.", chip("open", "Sought"), "")}
{row("02", "A witness for AXLE", "A credentialed third party who can run the build and confirm the corpus’s theorem counts independently.", chip("open", "Sought"), "")}
{row("03", "A catalysis partner", "A laboratory with contact-time DRIFTS capability to test three published, falsifiable predictions on zeolite selectivity. Protocols and pass/fail criteria are public.", chip("open", "Sought"), "")}
{row("04", "Hosts and co-authors", "Universities and mathematical research institutes for visiting or joint work on the contact-geometry and formal-verification lines.", chip("open", "Sought"), "")}
</div></div></section>

<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">Institutional pilots</p><h2>Scoped, small, written down.</h2></div>
<div class="narrow">
<p>Organizations such as legal-aid groups, community and non-profit institutions, universities and employers can write to ask about a scoped pilot of AI4 Immigration or of the formal-claim review described on the <a href="infrastructure.html#review">infrastructure page</a>. Any pilot would begin with written scope, data handling and limits, and would not involve real applicants’ data until those are agreed.</p>
<p>The prototype has been tested only on synthetic cases and is not legal advice. No pilot is claimed on this site.</p></div></div></section>

<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">Investment inquiries</p><h2>Funders and investors.</h2></div>
<div class="narrow">
<p>Funders and investors are welcome to write. Please say who you are, what you are interested in (research, infrastructure or AI4), and what you would need to see. The laboratory will answer with the status of the relevant work and its records. This site does not publish valuations, revenue, customers, round terms or partnerships.</p></div></div></section>

<section class="rule-top" id="contact"><div class="wrap"><div class="sec-head"><p class="kicker">Contact</p><h2>Write to the laboratory.</h2></div>
<dl class="facts narrow">
<dt>Email</dt><dd><a href="mailto:{EMAIL}">{EMAIL}</a></dd>
<dt>Principal</dt><dd>Pablo Nogueira Grossi · ORCID <a href="https://orcid.org/0009-0000-6496-2186">0009-0000-6496-2186</a></dd>
<dt>Location</dt><dd>Newark, New Jersey</dd>
<dt>Code</dt><dd><a href="https://github.com/TOTOGT">github.com/TOTOGT</a></dd>
<dt>Entity</dt><dd>dm3-lab is operated by G6 LLC.</dd>
</dl>
<p class="small narrow" style="margin-top:1.2rem">Please say which line of work you are writing about, and whether you are asking for review, access, a pilot or an investment conversation.</p></div></section>
"""
page("collaborate.html", "Collaboration and contact — dm3-lab",
     "Research collaboration, institutional pilots and investment inquiries at dm3-lab, and how to contact the laboratory.", collab_body)

runs = [("#1", "f49a2b7", "Failed", "c-negative", "Workflow introduced; not summarised here."),
        ("#2", "a4202ca", "Failed", "c-negative", "Proof-term repairs; not summarised here."),
        ("#3", "07dcad2", "Failed", "c-negative", "Proof-body repair; not summarised here."),
        ("#4", "a90b16a", "Cancelled", "c-unaudited", "Cancelled after about 5 h 54 min."),
        ("#5", "927442f", "Passed", "c-verified", "Restore of the certified checkpoint in the final job (2 min)."),
        ("#6", "9901be0", "Failed", "c-negative", "Proof body for one lemma."),
        ("#7", "568de3f", "Failed", "c-negative", "Composition failed because two libraries declare the same root-level name, phiSh. An infrastructure (composability) failure, not a proof failure."),
        ("#8", "8672846", "Failed", "c-negative", "Theorem compiled with only standard axioms; the workflow’s gate compared a printed type signature as text and rejected a correct signature written in another binder form. A defect in the gate."),
        ("#9", "eae7fd9", "Failed", "c-negative", "Theorem compiled again and the corrected gate passed. A verification harness that started four separate Lean processes exceeded its time limit. A defect in the workflow design."),
        ("#10", "46c6cae", "Passed", "c-verified", "Single-process verification harness (560 s wall time, mostly import). Final theorem compiled with only standard axioms; statement assertion passed; negative controls rejected; evidence preserved before the harness; verdict job succeeded. 40 min 27 s in total."),
        ("#11", "2b80ada", "Preflight rejected", "c-unaudited", "Manual trigger on main, 19 seconds. Classified PREFLIGHT_REJECTED: the workflow’s branch guard refused to run outside the CI branch (“wrong branch main”), as designed. No compilation was attempted. Not a mathematical or certification failure, and not a certification attempt.")]
runs_html = '<div class="tablewrap"><table><thead><tr><th>Run</th><th>Commit</th><th>Outcome</th><th>What it showed</th></tr></thead><tbody>' + "".join(
    '<tr><td class="item">%s</td><td><code>%s</code></td><td class="stat"><span class="chip %s">%s</span></td><td>%s</td></tr>' % (a, b, d, c, e) for a, b, c, d, e in runs) + '</tbody></table></div>'

# --------------------------------------------------------------------------- phat
phat_rows = [("v0.1", "Reversible encoding", "Encoding shown to be reversible.", "c-verified", "Demonstrated"),
 ("v0.2", "Composition of expressions", "Prototype; no performance claim.", "c-progress", "Prototype"),
 ("v0.3", "Structural encoding against xz on an archival Euler package", "PHAT plus xz does not beat Lean plus xz.", "c-negative", "Negative"),
 ("v0.4", "Generative rule against ordinary Lean abstraction", "Ordinary parameterized Lean and a Lean metaprogram beat PHAT once its interpreter is counted.", "c-negative", "Negative"),
 ("v0.4b", "Shared-infrastructure size study, 133 AXLE files, 67 held out", "PHAT payloads are 1.3% larger than raw Lean plus xz; a same-budget dictionary baseline is 24% smaller. The decoder is lossless on all 67 held-out files.", "c-negative", "Negative"),
 ("v0.5 pass 1", "Dependency retrieval on AXLE", "Top-20 dependency recall at most 9%. The known-versus-frontier representation was demonstrated.", "c-open", "Partial"),
 ("v0.5 Exp. 3", "30 Mathlib targets: automation, AI with retrieval, AI with PHAT vocabulary", "Automation solved 14 of 30; both AI arms then solved 16 of 16. The PHAT arm cost slightly more. The benchmark is saturated.", "c-negative", "Negative, saturated"),
 ("v0.6", "Cumulative-knowledge pilot, 12 connected tasks", "12 of 12 verified in both arms. Context loaded fell 70.7%; total tokens fell 0.24%.", "c-open", "Context only"),
 ("v0.7", "Frontier engine, three research cycles", "13 verified theorems in each arm; tokens within 1.1%; no kernel-level reuse across cycles in either arm.", "c-open", "Inconclusive")]
phat_table = '<div class="tablewrap"><table><thead><tr><th>Version</th><th>Tested</th><th>Result</th><th>Status</th></tr></thead><tbody>' + "".join(
  '<tr><td class="item">%s</td><td>%s</td><td>%s</td><td class="stat"><span class="chip %s">%s</span></td></tr>' % (a, b, c, d, e) for a, b, c, d, e in phat_rows) + '</tbody></table></div>'

phat_body = head("PHAT and SLU", "Beyond formalization: a research programme, not a product.",
  "Transmit only what is new. Reconstruct what is known. Verify what is claimed. PHAT asks whether formalized mathematics can become the language in which the next questions are posed.") + f"""
<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">What this page claims</p><h2>And what it does not.</h2></div>
<div class="narrow"><p>PHAT does not claim to outperform Lean. Every measured comparison to date is negative, inconclusive, or limited to context size. The experiments are small pilots by one researcher and have not been independently reviewed. That is what this page invites.</p>
<p>The manifesto is frozen at version 2: later work is recorded in the research record, not by editing it.</p></div></div></section>

<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">Architecture</p><h2>Four permanent layers.</h2></div>
<div class="two"><div><p>Knowledge, interpretation, expression and verification are kept separate. An expression never carries its interpreter. Complexity lives in the shared language, not in each expression, and the Lean kernel remains independent of everything above it.</p>
<p>An unsuccessful search returns <code>UNRESOLVED_BY_SYSTEM</code>, never “unknown to mathematics”. Admission to certified knowledge requires kernel verification.</p></div>
<figure class="illus">{layers_svg()}<figcaption class="cap">Layers as stated in the manifesto.</figcaption></figure></div></div></section>

<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">Research record</p><h2>Every result kept, including the negative ones.</h2></div>
{phat_table}
<p class="cap" style="margin-top:.8rem">Limits common to all rows: small pilots, one researcher, one model family, one run per cell; tasks in v0.6 and v0.7 were authored by the researcher; no novelty check against the literature has been done on any discovered statement.</p>
<p><a href="https://totogt.github.io/geometry/phat/">The full PHAT page</a> · <a href="https://totogt.github.io/geometry/phat/research-record.html">Research record</a></p></div></section>

<section class="rule-top" id="slu"><div class="wrap"><div class="sec-head"><p class="kicker">SLU</p><h2>Human-readable formal mathematics.</h2></div>
<div class="narrow">
<p>{chip("prospective", "Design stage · not implemented")}</p>
<p><strong>Position.</strong> SLU is not a translation layer added after the mathematics is written. It is a native dimension of formal mathematical code, alongside notation and the executable Lean representation. Mathematics should not become inaccessible to people because it became accessible to machines: verification establishes correctness; readability preserves understanding.</p>
<p><strong>Six properties kept separate.</strong> Validity (is it proved), fidelity (does it express the intended mathematics), readability (can a person understand it), identity (is the object unambiguously identified), composability (can it coexist with other verified knowledge) and compressibility (can it be rebuilt without repetition). A result can have one without the others; the Lean kernel addresses validity only.</p>
<p><strong>Evidence behind the framing.</strong> The Euler composition failure in run 7 arose from two unrelated constructions sharing one root-level name, which is a failure of identity and composability, independent of validity.</p>
<p><strong>Open questions.</strong> How the agreement of the human-language, notation and Lean fields is checked, and by whom; what identity means across libraries; how readability and compressibility are measured. No SLU or PHAT Lean implementation exists, and nothing here has been tested.</p>
</div></div></section>
"""
page("phat.html", "PHAT and SLU — dm3-lab",
     "PHAT and SLU: a research programme on knowledge compression and human-readable formal mathematics. Every measured comparison is negative or inconclusive.", phat_body)

# --------------------------------------------------------------------------- integrity
ledger = open(os.path.join(ROOT, "assets", "ledger_table.html"), encoding="utf-8").read()
additions = """<div class="tablewrap"><table><thead><tr><th>Claim</th><th>Status</th><th>What the record is, and its limits</th><th>Source</th></tr></thead><tbody>
<tr><td class="item">Euler 1747: the final theorem compiles in CI with only the three standard axioms</td><td class="stat"><span class="chip c-checked">Checked by CI</span></td><td>Read from the logs of runs 8 and 9: the declaration-specific axiom reports list propext, Classical.choice and Quot.sound. This is compilation evidence. It is not certification: the additional statement assertion and negative controls had not completed.</td><td>Actions, runs 8 and 9</td></tr>
<tr><td class="item">Euler 1747: Lean kernel check in CI</td><td class="stat"><span class="chip c-verified">Passed in CI</span></td><td>Run 10 passed every gate of the workflow: 89 of 89 modules, certified checkpoint reused, final theorem with only the three standard axioms, exact statement assertion, negative controls rejected. Read from the run page on 7 December 2026; the receipt archive was not yet downloaded and inspected. Not a statement about the source theorem’s mathematics, which is unrefereed.</td><td>Actions, run 10</td></tr>
<tr><td class="item">Euler 1747: the source theorem (Howe, Huffman, Kohlmeyer, Kruer)</td><td class="stat"><span class="chip c-unaudited">Unrefereed</span></td><td>A preprint from November 2026, produced primarily by an AI system under human direction. Its analytic part has not been checked outside its authors.</td><td>hexagonmath.org</td></tr>
<tr><td class="item">Euler 1747: workflow failures in runs 7, 8 and 9</td><td class="stat"><span class="chip c-withdrawn">Corrected</span></td><td>Run 7: a name collision between two libraries. Run 8: a gate that compared a printed signature as text. Run 9: a harness time limit. None was a finding against the mathematics. Each was corrected by changing the workflow, not by weakening a check.</td><td><a href="reproducibility.html#euler">Reproducibility record</a></td></tr>
<tr><td class="item">PHAT: no measured advantage over ordinary Lean</td><td class="stat"><span class="chip c-negative">Negative or inconclusive</span></td><td>Versions 0.3, 0.4, 0.4b and 0.5 negative; 0.6 context only; 0.7 inconclusive. Small pilots, one researcher.</td><td><a href="phat.html">PHAT page</a></td></tr>
<tr><td class="item">AXLE theorem counts</td><td class="stat"><span class="chip c-unaudited">Unaudited</span></td><td>Stated by the founder in July 2026; not independently reproduced.</td><td><a href="infrastructure.html#axle">Infrastructure page</a></td></tr>
<tr><td class="item">SLU; zero-knowledge verification</td><td class="stat"><span class="chip c-prospective">Prospective</span></td><td>Design discussion. Not implemented. Nothing tested.</td><td><a href="infrastructure.html">Infrastructure page</a></td></tr>
<tr><td class="item">AI4 Immigration prototype</td><td class="stat"><span class="chip c-checked">Tests pass</span> <span class="chip c-progress">Prototype</span></td><td>41 automated tests pass on synthetic cases in a preliminary local run. The tests check executable rules; they are not a Lean proof. Not a released product; not evaluated with real applicants; not legal advice.</td><td><a href="ai4.html#immigration">AI4 page</a></td></tr>
</tbody></table></div>"""

history = """<ul class="plain">
<li><strong>7 December 2026.</strong> The site was restructured into Research, Infrastructure, Products, Founder, Record and Collaborate, and the homepage redesigned. The previous homepage (last revised 30 October 2026) is kept unchanged at <a href="index-2026-10-30.html">index-2026-10-30.html</a>. The ledger below is the 30 October ledger, unmodified, followed by the additions above.</li>
<li><strong>30 October 2026.</strong> The earlier April 2026 homepage was retired to <a href="index-legacy.html">index-legacy.html</a>. It stated goals and sales offers that later pages do not repeat; where they differ, the ledger governs.</li>
<li><strong>Revision of the foundation text.</strong> The paper’s page was revised so that Theorem A(ii) no longer claims the winding integral is an integer.</li>
<li><strong>V5 narrowing.</strong> The Coherence Bridge across seven domains, the helical-phase prediction, the extrudate-shape corollary and the clean-energy extension were withdrawn. A shared functional form is not a shared invariant.</li>
</ul>"""

integrity_body = head("Research integrity", "Status ledger and corrections.",
  "What each claim is, how it was checked, and what the check does not show. Withdrawn claims and corrections stay here. Nothing in this ledger is erased when it is superseded.") + f"""
<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">Vocabulary</p><h2>How to read a status.</h2></div>
<div class="narrow">
<p><strong>Verified</strong> means the Lean kernel accepted the statement as written; a statement can be weaker than its name. <strong>Checked by script</strong> means a program ran a test that could fail. <strong>Derived</strong> means a complete pen-and-paper derivation, not formalized. <strong>Unaudited</strong> means stated but not independently checked. <strong>Pending</strong> means a check is under way. <strong>Open</strong> means not done. <strong>Withdrawn</strong> means cut and not carried forward. Dates and counts are as recorded in the sources named in the last column.</p></div></div></section>

<section class="rule-top" id="additions"><div class="wrap"><div class="sec-head"><p class="kicker">Additions since 30 October 2026</p><h2>December 2026.</h2></div>
{additions}</div></section>

<section class="rule-top" id="ledger"><div class="wrap"><div class="sec-head"><p class="kicker">Ledger of 30 October 2026</p><h2>Preserved without change.</h2></div>
<p class="small narrow">The table below is the ledger exactly as published on 30 October 2026, including its original wording. Where later work changes a status, the change is recorded above, not here.</p>
<div class="tablewrap">{ledger}</div></div></section>

<section class="rule-top" id="history"><div class="wrap"><div class="sec-head"><p class="kicker">History</p><h2>Corrections and withdrawals.</h2></div>
<div class="narrow">{history}</div></div></section>

<section class="rule-top" id="check"><div class="wrap"><div class="sec-head"><p class="kicker">Check it yourself</p><h2>Commands.</h2></div>
<div class="narrow"><p>The commands below are the ones the author used. They need your own toolchain, and a clean run says only that the file compiled on the day you ran it.</p>
<pre><code>git clone https://github.com/TOTOGT/geometry
cd geometry
python3 gcm-framework-verify.py     # the Gibbs-form check and the corpus counts

lake build CatGT                    # the Lean file, under the toolchain in lean-toolchain
# then, in a file that imports it:
# #print axioms &lt;theorem name&gt;   # expect only propext, Classical.choice, Quot.sound</code></pre>
<p class="small">A passing check is not proof that a theorem says what its name says. Every new theorem is read for what it states, not what it is called, before it is treated as settled.</p></div></div></section>
"""
page("integrity.html", "Research integrity ledger — dm3-lab",
     "The dm3-lab status ledger: what each claim is, how it was checked, its limits, and the corrections and withdrawals on the record.", integrity_body)

# ----------------------------------------------------------------------------- reproducibility
repro_body = head("Record · Reproducibility", "Records you can check.",
  f"CI receipts, pinned toolchains, check scripts, and the complete history of the Euler verification workflow, failures included. Status as of {ASOF}.") + f"""
<section class="rule-top" id="general"><div class="wrap"><div class="sec-head"><p class="kicker">General</p><h2>What is kept, and how to check it.</h2></div>
<div class="two"><ul class="plain">
<li><strong>CI receipts.</strong> Every Euler workflow run publishes logs and receipt artifacts. Receipts carry pinned toolchain versions, source hashes and declaration-specific axiom reports.</li>
<li><strong>Axiom discipline.</strong> Only propext, Classical.choice and Quot.sound are accepted. A gate rejects anything else, and negative controls show that the gate can fail.</li>
<li><strong>Ledger checker.</strong> <code>check_site.py</code> in the repository checks this site against its sources and fails on doctored inputs.</li></ul>
<ul class="plain">
<li><strong>PHAT research record.</strong> <a href="https://totogt.github.io/geometry/phat/research-record.html">Versioned results, including negative ones</a>.</li>
<li><strong>AI4 Immigration prototype.</strong> 41 automated tests, run locally; they check executable rules only. See <a href="ai4.html#immigration">AI4</a>.</li>
<li><strong>Archives.</strong> Superseded homepages are kept: <a href="archive.html">site archive</a>.</li></ul></div></div></section>

<section class="rule-top" id="euler"><div class="wrap"><div class="sec-head"><p class="kicker">Euler formalization</p><h2>Technical record.</h2></div>
<div class="narrow"><p>Summary for general readers: <a href="euler.html">Euler page</a>. This section holds the pipeline, the run history and the pins. The formal theorem is <code>F8Final.euler_1747_unconditional</code>; certification is pending.</p></div>

<h3 style="margin-top:2rem">Three layers</h3>
<div class="tablewrap"><table><thead><tr><th>Layer</th><th>Status</th><th>Evidence and limits</th></tr></thead><tbody>
<tr><td class="item">Lean kernel check</td><td class="stat"><span class="chip c-verified">Passed in CI</span></td><td>Run 10: final theorem compiled with declaration-specific axiom reports listing only propext, Classical.choice and Quot.sound; the statement assertion and negative controls A and B (rejected by the kernel) and C (rejected by the axiom allow-list) behaved as required; verdict job succeeded. Read from the run page; the receipt archive is preserved as an artifact.</td></tr>
<tr><td class="item">Fidelity of the formal statement to the original theorem</td><td class="stat"><span class="chip c-checked">Checked by reading</span></td><td>The formal predicate was compared with the wording of Theorem 1.1. The kernel-checked restatement in run 10 shows the Lean predicate equals the stated one; whether that predicate expresses the source theorem is the part checked by reading.</td></tr>
<tr><td class="item">Independent external mathematical review</td><td class="stat"><span class="chip c-open">Outstanding</span></td><td>No outside referee has reviewed the formalization or the source argument.</td></tr>
</tbody></table></div>

<h3 style="margin-top:2rem">Verification pipeline</h3>
<div class="pipe">
<div><h3>1. Dependency chain</h3><p>89 modules built with per-module receipts.</p><span class="chip c-checked">Passed in run 9</span></div>
<div><h3>2. Certified checkpoint</h3><p>A previously certified build is restored, not rebuilt, and probed for reuse.</p><span class="chip c-checked">Passed in run 9</span></div>
<div><h3>3. Final theorem</h3><p>Compiled afresh with declaration-specific axiom reports.</p><span class="chip c-checked">Passed in runs 8 and 9</span></div>
<div><h3>4. Statement assertion and controls</h3><p>One Lean process; wrong statements must be rejected, an unauthorized axiom must fail the allow-list.</p><span class="chip c-verified">Passed in run 10</span></div>
<div><h3>5. External review</h3><p>Independent mathematicians read the statement and the argument.</p><span class="chip c-open">Outstanding</span></div>
</div>
<p class="cap" style="margin-top:.8rem">“Passed” means the named gate in the named run succeeded, as read from the run record. That says nothing yet about the theorem as a whole.</p>

<h3 style="margin-top:2rem">Run history, including the failures</h3>
{runs_html}
<div class="callout"><strong>Reading the history.</strong> The failures in runs 7, 8 and 9 were failures of the verification infrastructure, not findings against the mathematics: a name collision between libraries, a text comparison in a gate, and a time limit. They are kept because the way a result was reached is part of the result. The authoritative list is the Actions page.</div>

<h3 style="margin-top:2rem">Records and pins</h3>
<div class="two"><ul class="plain">
<li><a href="https://github.com/TOTOGT/DM3-lab/actions/workflows/f8-unconditional-euler.yml">Workflow runs</a> — every run, with step logs and receipts</li>
<li><a href="https://github.com/TOTOGT/DM3-lab/actions/runs/47831471234">Run 9</a> — the last completed run when this page was prepared</li>
<li><a href="https://github.com/TOTOGT/DM3-lab/actions/runs/47867017691">Run 10</a> — passed all gates, 7 December 2026</li>
<li><a href="https://github.com/TOTOGT/DM3-lab/tree/f8-unconditional-euler-ci">Branch f8-unconditional-euler-ci</a></li></ul>
<ul class="plain">
<li><a href="euler/index.html">Worked example (16 November 2026)</a>, kept as written</li>
<li><a href="euler/Euler1747-referee-brief-v8.pdf">Referee brief, version 8</a> (PDF)</li>
<li><a href="https://github.com/TOTOGT/DM3-lab/tree/main/euler">euler/ in the repository</a></li></ul></div>
<p class="small" style="margin-top:1.2rem">Toolchain pins: Lean v4.35.0, Mathlib at commit 56a0058, the Ramanujan–Petersson development at commit dd91d58, Stacks at commit c496df0. The CI build restores a certified checkpoint instead of rebuilding a dependency closure of tens of thousands of modules, so it is not expected to run on a laptop; the receipts are the record for that build.</p>
</div></section>
"""
page("reproducibility.html", "Reproducibility record — dm3-lab",
     "CI receipts, pinned toolchains and the complete Euler verification run history, including failures.", repro_body)

# --------------------------------------------------------------------------- publications
pubs = [("Generative Contact Mechanics (GCM)", "Nogueira Grossi, P.", "Foundation text of the dm³ system. Zenodo, 2026. Submitted to a journal; no acceptance claimed.", '<a href="https://doi.org/10.5281/zenodo.20230610">doi:10.5281/zenodo.20230610</a>', chip("unaudited", "Theorems unaudited")),
        ("The Self-Trapping Selectivity Principle", "Nogueira Grossi, P.", "Zeolite shape selectivity with a Lean-checked core. Version 6, 24 September 2026.", '<a href="https://doi.org/10.5281/zenodo.22929142">doi:10.5281/zenodo.22929142</a>', chip("verified", "Core verified")),
        ("Contact links of orthogonal quiver varieties", "Nogueira Grossi, P.", "Early draft, version 0.1, with scripts that check lens-space links and ADE data. No link to the dm³ systems is claimed.", "Not deposited", chip("progress", "Draft")),
        ("The Generative Time Circuit Theorem (GTCT)", "Nogueira Grossi, P.", "Monograph deposited by G6 LLC. Not in the ledger; no checked result is claimed here.", '<a href="https://github.com/TOTOGT/GTCT">TOTOGT/GTCT</a>', chip("unaudited", "Not in ledger")),
        ("Criticality thresholds in one-dimensional multiplying media", "Nogueira Grossi, P.", "Code, figures and manuscript on media with n-Bonacci aperiodic structure. See the repository for the full title.", '<a href="https://github.com/TOTOGT/dnls">TOTOGT/dnls</a>', chip("unaudited", "Not in ledger"))]
pub_rows = "".join('<tr><td class="item">%s<br><span class="small" style="font-weight:400">%s</span></td><td>%s</td><td>%s</td><td class="stat">%s</td></tr>' % (a, b, c, d, e) for a, b, c, d, e in pubs)
repos = [("DM3-lab", "This site, the Euler formalization and its CI workflows.", "https://github.com/TOTOGT/DM3-lab"),
         ("geometry", "The Principia Orthogona series and the PHAT page.", "https://github.com/TOTOGT/geometry"),
         ("io", "Lean 4 formalization of the self-trapping selectivity model, with per-theorem axiom audits in CI.", "https://github.com/TOTOGT/io"),
         ("AXLE", "The AXLE corpus and registry.", "https://github.com/TOTOGT/AXLE"),
         ("GTCT", "The Generative Time Circuit Theorem monograph.", "https://github.com/TOTOGT/GTCT"),
         ("dnls", "Code and manuscript on criticality thresholds in aperiodic media.", "https://github.com/TOTOGT/dnls"),
         ("3M", "A toy ODE study on contact 3-manifolds.", "https://github.com/TOTOGT/3M"),
         ("jacobian-replay", "Historical Jacobian source and a reproducible verification package.", "https://github.com/TOTOGT/jacobian-replay"),
         ("alpoge-replay-runner", "A replay runner for an externally released Lean development. No result is claimed.", "https://github.com/TOTOGT/alpoge-replay-runner")]
repo_rows = "".join('<li><a href="%s">TOTOGT/%s</a> — %s</li>' % (u, n, d) for n, d, u in repos)

pub_body = head("Publications and records", "Papers, open-source repositories and reproducibility records.",
  "Everything listed is public. A listing is not an endorsement of its claims: the ledger records what has been checked.") + f"""
<section class="rule-top" id="papers"><div class="wrap"><div class="sec-head"><p class="kicker">Publications</p><h2>Papers and manuscripts.</h2></div>
<div class="tablewrap"><table><thead><tr><th>Title</th><th>Description</th><th>Identifier</th><th>Status</th></tr></thead><tbody>{pub_rows}</tbody></table></div></div></section>

<section class="rule-top" id="repos"><div class="wrap"><div class="sec-head"><p class="kicker">Open source</p><h2>Repositories.</h2></div>
<ul class="plain narrow">{repo_rows}</ul>
<p class="small" style="margin-top:1rem">Licences are stated in each repository. Papers deposited on Zenodo carry the licenses shown on their respective records.</p></div></section>


"""
page("publications.html", "Publications and records — dm3-lab",
     "Papers, open-source repositories and reproducibility records published by dm3-lab.", pub_body)
# --------------------------------------------------------------------------- archive
arch_body = head("Archive", "Earlier versions of this site.",
  "Superseded pages are kept unchanged, so that what was said at the time can still be read.") + """
<section class="rule-top"><div class="wrap"><div class="tablewrap"><table><thead><tr><th>Page</th><th>Dated</th><th>Note</th></tr></thead><tbody>
<tr><td class="item"><a href="index-2026-10-30.html">Homepage, October 2026</a></td><td>Last revised 30 October 2026; archived 7 December 2026</td><td>The lab front page with the status ledger. Byte-for-byte copy of the former <code>index.html</code>. Its ledger is reproduced unchanged on the <a href="integrity.html#ledger">integrity page</a>.</td></tr>
<tr><td class="item"><a href="index-legacy.html">Homepage, April 2026</a></td><td>April 2026; retired 30 October 2026</td><td>States goals and sales offers that later pages do not repeat. Where it differs from the ledger, the ledger governs.</td></tr>
</tbody></table></div></div></section>
"""
page("archive.html", "Site archive — dm3-lab", "Superseded versions of the dm3-lab homepage, kept unchanged.", arch_body)
print("built")
