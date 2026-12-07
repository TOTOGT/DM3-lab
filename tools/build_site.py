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

NAV = [("research.html", "Research"), ("euler.html", "Euler"), ("phat.html", "PHAT and SLU"),
       ("platform.html", "AI4 platform"), ("integrity.html", "Research integrity"),
       ("publications.html", "Publications"), ("partners.html", "Partnerships")]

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
    nav = "".join('<a href="%s"%s>%s</a>' % (h, ' aria-current="page"' if h == fname else "", t) for h, t in NAV)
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
<main id="main">
{body}
</main>
<footer class="site-footer"><div class="wrap">
  <div class="foot-grid">
    <div><h4>dm3-lab</h4>
      <p>An independent laboratory for computational mathematics, formal verification and artificial intelligence. Newark, New Jersey.</p>
      <p><a href="mailto:{EMAIL}">{EMAIL}</a></p></div>
    <div><h4>Laboratory</h4><ul>
      <li><a href="research.html">Research portfolio</a></li><li><a href="euler.html">Euler 1747 formalization</a></li>
      <li><a href="phat.html">PHAT and SLU</a></li><li><a href="platform.html">AI4 platform</a></li></ul></div>
    <div><h4>Record</h4><ul>
      <li><a href="integrity.html">Research integrity ledger</a></li><li><a href="publications.html">Publications and repositories</a></li>
      <li><a href="partners.html">Partnerships and contact</a></li><li><a href="archive.html">Site archive</a></li></ul></div>
  </div>
  <div class="legal">dm3-lab is operated by G6 LLC, Newark, NJ. Page last revised {ASOF_ISO}. Text on this site: CC BY-NC-ND 4.0, as the papers; Lean sources and scripts carry the licence stated in their repositories.
  Written with substantial assistance from Claude (Anthropic) and checked by scripts and the Lean kernel; the principal is responsible for every statement.</div>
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

# --------------------------------------------------------------------------- home
four = """<div class="four">
<div><h3>Completed research</h3><p>Results whose checks have been run and whose limits are written beside them. Listed in the integrity ledger.</p></div>
<div><h3>Ongoing experiments</h3><p>Work in progress, including negative and inconclusive results, which are kept.</p></div>
<div><h3>Prospective capabilities</h3><p>Directions under consideration. Not implemented and not offered.</p></div>
<div><h3>Commercial products</h3><p>What dm3-lab builds for use outside the laboratory, described separately from research.</p></div>
</div>"""

def row(n, title, desc, status, links):
    return f'<div class="row"><div class="n">{n}</div><div><h3>{title}</h3><p>{desc}</p></div><div class="meta">{status}<br><br>{links}</div></div>'

portfolio = "".join([
    row("01", "Computational mathematics and contact geometry",
        "The dm³ system: dissipative dynamics with a limit cycle, studied through contact geometry. A foundation text, an operator algebra, and a Lean-checked formalization of selected parts.",
        chip("progress", "Ongoing"), '<a href="research.html#contact">Details</a> · <a href="integrity.html">Ledger</a>'),
    row("02", "AXLE formal verification infrastructure",
        "A Lean 4 corpus and the tooling to register, count and re-check theorems with per-declaration axiom reports.",
        chip("unaudited", "Counts unaudited"), '<a href="research.html#axle">Details</a>'),
    row("03", "Euler mathematical formalization",
        "A Lean 4 formalization of Euler’s 1747 statement, built in continuous integration with a recorded receipt for every step. Certification is not claimed.",
        chip("pending", "Certification pending"), '<a href="euler.html">Status and record</a>'),
    row("04", "PHAT: knowledge compression and generative mathematics",
        "A research programme on whether accumulated verified mathematics can serve as the language in which new questions are posed. Every measured comparison so far is negative or inconclusive, and is reported.",
        chip("progress", "Ongoing experiments"), '<a href="phat.html">Programme and record</a>'),
    row("05", "SLU: human-readable formal mathematical language",
        "A design for formal mathematics that carries human language, notation and executable code as one object. Design stage; no implementation exists.",
        chip("prospective", "Design stage"), '<a href="phat.html#slu">Design note</a>'),
    row("06", "Applied research in economics, physics and chemistry",
        "A model of zeolite shape selectivity with a Lean-checked core; physics of aperiodic multiplying media. Economics is named as scope only.",
        chip("progress", "Ongoing"), '<a href="research.html#applied">Details</a> · <a href="publications.html">Papers</a>'),
    row("07", "Zero-knowledge verification",
        "A prospective direction: whether a claim could be convinced without revealing its full proof or data. Not implemented. No prototype exists.",
        chip("prospective", "Prospective"), '<a href="research.html#zk">What this means</a>'),
])

status_rows = """<div class="tablewrap"><table>
<thead><tr><th>Subject</th><th>Status</th><th>As of 7 December 2026</th></tr></thead><tbody>
<tr><td class="item">Euler 1747 formalization</td><td class="stat"><span class="chip c-pending">Certification pending</span></td><td>The final workflow, run 10, was in progress when this page was prepared. Until every gate has passed and a record is published, the theorem is not described here as certified. <a href="euler.html">Details</a></td></tr>
<tr><td class="item">PHAT experiments v0.1 to v0.7</td><td class="stat"><span class="chip c-negative">Negative or inconclusive</span></td><td>No measured advantage over ordinary Lean has been shown. One researcher, small pilots, no independent review yet. <a href="phat.html">Details</a></td></tr>
<tr><td class="item">AXLE theorem counts</td><td class="stat"><span class="chip c-unaudited">Unaudited</span></td><td>Figures are the founder’s; an independent witness for the counts is sought. <a href="partners.html">Details</a></td></tr>
<tr><td class="item">SLU and zero-knowledge verification</td><td class="stat"><span class="chip c-prospective">Prospective</span></td><td>Design discussion only. Neither is implemented.</td></tr>
<tr><td class="item">AI4 platform</td><td class="stat"><span class="chip c-progress">Product platform</span></td><td>Developed by dm3-lab. Immigration is one application, not the whole business. <a href="platform.html">Details</a></td></tr>
</tbody></table></div>"""

index_body = f"""
<section class="hero"><div class="wrap"><div class="hero-grid">
<div>
<p class="kicker">Independent laboratory · Newark, New Jersey</p>
<h1>Computational mathematics, formal verification and artificial intelligence.</h1>
<p class="lede">dm3-lab studies mathematics that can be checked by machine, builds the infrastructure to check it, and develops the AI4 platform that carries this standard into commercial products. Every claim on this site carries a status and a source.</p>
<div class="actions"><a class="btn primary" href="research.html">Research portfolio</a><a class="btn" href="integrity.html">Research integrity ledger</a></div>
</div>
<figure class="illus">{spiral_svg()}<figcaption class="cap">Illustration: a trajectory approaching a limit cycle, computed from r = 1 + 1.35 e<sup>−0.21 t</sup>. Not data.</figcaption></figure>
</div></div></section>

<section class="rule-top"><div class="wrap">
<div class="sec-head"><p class="kicker">How to read this site</p><h2>Four kinds of statement, kept apart.</h2></div>
{four}
<p class="small" style="margin-top:1.2rem">A claim moves between these categories only when its evidence changes. Corrections, limits and withdrawn claims stay on the record on the <a href="integrity.html">integrity ledger</a>.</p>
</div></section>

<section class="rule-top"><div class="wrap">
<div class="sec-head"><p class="kicker">Research portfolio</p><h2>Seven lines of work.</h2></div>
<div class="rows">{portfolio}</div>
</div></section>

<section class="band"><div class="wrap two">
<div><p class="kicker">Product platform</p><h2>AI4</h2></div>
<div><p>AI4 is the product platform developed by dm3-lab. Immigration is one application of it, not the whole of the business.</p>
<p>The laboratory’s habits apply to the product: claims are stated with their status, and what is not yet shown is said to be not yet shown.</p>
<p><a class="btn" href="platform.html">About AI4</a></p></div>
</div></section>

<section><div class="wrap">
<div class="sec-head"><p class="kicker">Current status</p><h2>Where the work stands.</h2></div>
{status_rows}
<p class="cap" style="margin-top:.8rem">Status statements are dated. The authoritative records are linked from each page: the integrity ledger, the CI run pages and the research record.</p>
</div></section>

<section class="rule-top"><div class="wrap three">
<div class="col-rule"><h3>Open source</h3><p>Lean sources, scripts and manuscripts are public. <a href="publications.html#repos">Repositories</a></p></div>
<div class="col-rule"><h3>Reproducibility</h3><p>CI receipts, pinned toolchains and check scripts. <a href="publications.html#repro">Records</a></p></div>
<div class="col-rule"><h3>Partnerships sought</h3><p>Independent review, verification witnesses, research hosts and commercial partners. <a href="partners.html">Partnerships and contact</a></p></div>
</div></section>
"""
page("index.html", "dm3-lab — mathematics, formal verification and AI",
     "dm3-lab is an independent laboratory for computational mathematics, formal verification and artificial intelligence. AI4 is its product platform.", index_body)

# --------------------------------------------------------------------------- research
def block(id_, kicker, h, chips, text):
    return f'<section class="rule-top" id="{id_}"><div class="wrap"><div class="sec-head"><p class="kicker">{kicker}</p><div><h2>{h}</h2><p>{chips}</p></div></div><div class="narrow">{text}</div></div></section>'

research_body = head("Research portfolio", "What the laboratory works on, and how far each line has got.",
    "Each section separates what has been done, what is under way, and what is not claimed. Results appear in the status ledger only when a check exists for them.") + \
block("contact", "01", "Computational mathematics and contact geometry",
  chip("progress", "Ongoing") + " " + chip("unaudited", "Core theorems unaudited"),
  f"""<div class="two"><div>
<p><strong>The dm³ system.</strong> A class of dissipative dynamical systems with a hyperbolic limit cycle, defined by eight axioms, with an operator algebra and an embedding in contact geometry. The foundation text, <em>Generative Contact Mechanics</em>, was submitted to a journal in 2026; no acceptance is claimed here.</p>
<p><strong>Why contact geometry.</strong> A Hamiltonian flow on a symplectic manifold preserves volume and cannot have an attracting limit cycle. A contact flow can dissipate.</p>
<p><strong>Done.</strong> A script checks the identification of the contact form with the Gibbs form with the heat term removed. It is an algebraic identity, so the check is a sanity test.</p>
<p><strong>Under way.</strong> Lean formalization of a toy dm³ flow. Results that are not yet in the ledger are not claimed.</p>
<p><strong>Not claimed.</strong> The four theorems of the foundation text have not been independently audited or formalized.</p></div>
<figure class="illus">{helix_svg()}<figcaption class="cap">Illustration: a curve winding upward over a circle, the kind of orbit a contact flow can carry. Computed, not data.</figcaption></figure></div>""") + \
block("axle", "02", "AXLE formal verification infrastructure",
  chip("unaudited", "Counts unaudited"),
  """<p>AXLE is a Lean 4 corpus and the tooling around it: a registry of theorems, a verifier that rebuilds the corpus and reads per-declaration axiom reports, and a rule that only the three standard axioms (propext, Classical.choice, Quot.sound) are accepted.</p>
<p><strong>Figures as the founder states them (July 2026):</strong> 1,071 theorems proved and 90 with <code>sorry</code> across the corpus; a registry of 1,161 entries. These counts have not been independently reproduced. A credentialed third party who can run the build and confirm them is sought.</p>
<p><strong>Not claimed.</strong> That a counted theorem says what its name says. A passing check shows the kernel accepted the statement as written.</p>""") + \
block("euler", "03", "Euler mathematical formalization", chip("pending", "Certification pending"),
  """<p>A Lean 4 formalization of Euler’s 1747 statement on sums of two integers whose prime factors are all congruent to 1 modulo 4, with continuous-integration receipts for each step. The mathematical result it targets is due to other authors; the formalization is dm3-lab’s.</p>
<p><a href="euler.html">Status, evidence and run history →</a></p>""") + \
block("phat", "04", "PHAT: knowledge compression and generative mathematics", chip("progress", "Ongoing experiments") + " " + chip("negative", "No advantage shown"),
  """<p>A programme asking whether accumulated, verified mathematics can become the language in which the next questions are posed. Lean is the independent verification layer and PHAT does not replace it.</p>
<p><a href="phat.html">Programme and research record →</a></p>""") + \
block("slu", "05", "SLU: human-readable formal mathematical language", chip("prospective", "Design stage"),
  """<p>The position: formal mathematics should carry human language, notation and executable code as one object, so that mathematics does not become unreadable to people as it becomes readable to machines. No SLU implementation exists and nothing has been tested.</p>
<p><a href="phat.html#slu">Design note →</a></p>""") + \
block("applied", "06", "Applied research in economics, physics and chemistry", chip("progress", "Ongoing"),
  """<p><strong>Chemistry.</strong> A model of why two zeolites with the same acid chemistry select different products, with a Lean-checked core. The paper is deliberately narrow: what could not be derived was cut, and what is open is stated as open. A quantitative fit to measured selectivities is still open.</p>
<p><strong>Physics.</strong> Criticality thresholds in one-dimensional multiplying media with aperiodic structure; code and manuscript are public.</p>
<p><strong>Economics.</strong> Named as scope. There is no checked economics result on this site.</p>
<p>See <a href="integrity.html">the ledger</a> for the exact status of each result.</p>""") + \
block("zk", "07", "Zero-knowledge verification", chip("prospective", "Prospective · not implemented"),
  """<p>The question under consideration is whether a party could be convinced that a formal claim holds without receiving the whole proof or the data behind it. This is a prospective research direction. No prototype, library or product exists, and nothing on this site should be read as offering it.</p>""")
page("research.html", "Research portfolio — dm3-lab",
     "The research portfolio of dm3-lab: contact geometry, AXLE, Euler formalization, PHAT, SLU, applied research and a prospective zero-knowledge direction.", research_body)

# --------------------------------------------------------------------------- euler
runs = [("#1", "f49a2b7", "Failed", "c-negative", "Workflow introduced; not summarised here."),
        ("#2", "a4202ca", "Failed", "c-negative", "Proof-term repairs; not summarised here."),
        ("#3", "07dcad2", "Failed", "c-negative", "Proof-body repair; not summarised here."),
        ("#4", "a90b16a", "Cancelled", "c-unaudited", "Cancelled after about 5 h 54 min."),
        ("#5", "927442f", "Passed", "c-verified", "Restore of the certified checkpoint in the final job (2 min)."),
        ("#6", "9901be0", "Failed", "c-negative", "Proof body for one lemma."),
        ("#7", "568de3f", "Failed", "c-negative", "Composition failed because two libraries declare the same root-level name, phiSh. An infrastructure (composability) failure, not a proof failure."),
        ("#8", "8672846", "Failed", "c-negative", "Theorem compiled with only standard axioms; the workflow’s gate compared a printed type signature as text and rejected a correct signature written in another binder form. A defect in the gate."),
        ("#9", "eae7fd9", "Failed", "c-negative", "Theorem compiled again and the corrected gate passed. A verification harness that started four separate Lean processes exceeded its time limit. A defect in the workflow design."),
        ("#10", "46c6cae", "In progress when prepared", "c-pending", "Single-process verification harness, with the compilation evidence preserved before the harness starts.")]
runs_html = '<div class="tablewrap"><table><thead><tr><th>Run</th><th>Commit</th><th>Outcome</th><th>What it showed</th></tr></thead><tbody>' + "".join(
    '<tr><td class="item">%s</td><td><code>%s</code></td><td class="stat"><span class="chip %s">%s</span></td><td>%s</td></tr>' % (a, b, d, c, e) for a, b, c, d, e in runs) + '</tbody></table></div>'

euler_body = head("Euler mathematical formalization", "Euler’s 1747 statement, formalized in Lean 4. Certification pending.",
  f"A step-by-step record of what has been checked, what has not, and how the workflow itself was corrected. Status as of {ASOF}.") + f"""
<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">The statement</p><h2>What is being formalized.</h2></div>
<div class="narrow">
<p>The formal theorem is <code>F8Final.euler_1747_unconditional</code>: for every natural number n with n ≡ 2 (mod 4) there are a and b, each positive with every prime divisor congruent to 1 modulo 4, such that a + b = n. The number 1 counts, which covers 2 = 1 + 1.</p>
<p>The mathematical theorem is Theorem 1.1 of a preprint by Howe, Huffman, Kohlmeyer and Kruer (hexagonmath.org, November 2026). That preprint has not been refereed and was produced primarily by an AI system under human direction. The Lean development uses an external Ramanujan–Petersson formalization, pinned at a fixed commit and not independently audited by dm3-lab. Credit for the mathematics belongs to those authors; dm3-lab’s contribution is the formalization and its verification infrastructure.</p>
</div></div></section>

<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">Three layers</p><h2>Certification is not one claim.</h2></div>
<div class="tablewrap"><table><thead><tr><th>Layer</th><th>Status</th><th>Evidence and limits</th></tr></thead><tbody>
<tr><td class="item">Unconditional Lean kernel certification</td><td class="stat"><span class="chip c-pending">Pending</span></td><td>In two CI runs the final theorem compiled and its declaration-specific axiom reports listed only propext, Classical.choice and Quot.sound. The additional verification gate, which asserts the exact statement to the kernel and rejects deliberately wrong controls, has not yet completed. It is the subject of run 10. Until that run and its receipts are read in full, no certification is claimed.</td></tr>
<tr><td class="item">Fidelity of the formal statement to the original theorem</td><td class="stat"><span class="chip c-checked">Checked by reading</span></td><td>The definition of the formal predicate was compared with the wording of Theorem 1.1. A kernel-checked restatement is part of the pending gate. A formal statement can be weaker or different from the theorem it names, which is why this layer is separate.</td></tr>
<tr><td class="item">Independent external mathematical review</td><td class="stat"><span class="chip c-open">Outstanding</span></td><td>No outside referee has reviewed the formalization or the source preprint’s argument. Reviewers are sought; see <a href="partners.html">partnerships</a>.</td></tr>
</tbody></table></div></div></section>

<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">Verification pipeline</p><h2>Five stages.</h2></div>
<div class="pipe">
<div><h3>1. Dependency chain</h3><p>89 modules built with per-module receipts.</p><span class="chip c-checked">Passed in run 9</span></div>
<div><h3>2. Certified checkpoint</h3><p>A previously certified build is restored, not rebuilt, and probed for reuse.</p><span class="chip c-checked">Passed in run 9</span></div>
<div><h3>3. Final theorem</h3><p>Compiled afresh with declaration-specific axiom reports.</p><span class="chip c-checked">Passed in runs 8 and 9</span></div>
<div><h3>4. Statement assertion and controls</h3><p>One Lean process; wrong statements must be rejected, an unauthorized axiom must fail the allow-list.</p><span class="chip c-pending">Run 10</span></div>
<div><h3>5. External review</h3><p>Independent mathematicians read the statement and the argument.</p><span class="chip c-open">Outstanding</span></div>
</div>
<p class="cap" style="margin-top:.8rem">“Passed” means the named gate in the named run succeeded, as read from the run record. That says nothing yet about the theorem as a whole.</p>
</div></section>

<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">Run history</p><h2>Including the failures.</h2></div>
{runs_html}
<div class="callout"><strong>Reading the history.</strong> The failures in runs 7, 8 and 9 were failures of the verification infrastructure, not findings against the mathematics: a name collision between libraries, a text comparison in a gate, and a time limit. They are kept because the way a result was reached is part of the result. The authoritative list is the Actions page, linked below.</div>
</div></section>

<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">Records</p><h2>Where to look.</h2></div>
<div class="two"><ul class="plain">
<li><a href="https://github.com/TOTOGT/DM3-lab/actions/workflows/f8-unconditional-euler.yml">Workflow runs</a> — every run, with step logs and receipts</li>
<li><a href="https://github.com/TOTOGT/DM3-lab/actions/runs/47831471234">Run 9</a> — the last completed run</li>
<li><a href="https://github.com/TOTOGT/DM3-lab/actions/runs/47867017691">Run 10</a> — the run in progress when this page was prepared</li>
<li><a href="https://github.com/TOTOGT/DM3-lab/tree/f8-unconditional-euler-ci">Branch f8-unconditional-euler-ci</a> — the CI branch</li></ul>
<ul class="plain">
<li><a href="euler/index.html">Worked example (16 November 2026)</a> — an earlier step-by-step record, kept as written</li>
<li><a href="euler/Euler1747-referee-brief-v8.pdf">Referee brief, version 8</a> (PDF)</li>
<li><a href="https://github.com/TOTOGT/DM3-lab/tree/main/euler">euler/ in the repository</a></li>
<li><a href="integrity.html">Research integrity ledger</a></li></ul></div>
<p class="small" style="margin-top:1.2rem">Toolchain pins for the CI build: Lean v4.35.0, Mathlib at commit 56a0058, the Ramanujan–Petersson development at commit dd91d58, Stacks at commit c496df0.</p>
</div></section>
"""
page("euler.html", "Euler 1747 formalization — dm3-lab",
     "Status, evidence and run history of the Lean 4 formalization of Euler’s 1747 statement. Certification pending.", euler_body)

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
     "PHAT, a research programme on cumulative mathematical intelligence, and SLU, a design for human-readable formal mathematics. Includes the full negative-results record.", phat_body)

# --------------------------------------------------------------------------- platform
platform_body = head("Product platform", "AI4.",
  "AI4 is the product platform developed by dm3-lab. Immigration is one application of it, not the whole of the business.") + f"""
<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">Status</p><h2>What this page says, and does not say.</h2></div>
<div class="narrow">
<p>{chip("progress", "Product platform")}</p>
<p>Product documentation, availability and terms are not published on this site yet. They are provided on request. Nothing here should be read as a claim about performance, accuracy or outcomes.</p>
<p>Applications of AI4 are kept distinct from the platform. Immigration is one such application. Other applications are announced separately, if and when they exist.</p>
</div></div></section>

<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">Standard</p><h2>The laboratory’s habits apply to the product.</h2></div>
<div class="three">
<div class="col-rule"><h3>Status first</h3><p>A capability is described as available only when it is. Prospective capabilities are labelled prospective.</p></div>
<div class="col-rule"><h3>Records kept</h3><p>Corrections and limits stay public, as on the <a href="integrity.html">integrity ledger</a>.</p></div>
<div class="col-rule"><h3>Research separate</h3><p>Research results and commercial offerings are described on different pages, so that one is not borrowed to support the other.</p></div>
</div></div></section>

<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">Services</p><h2>Verification engagements.</h2></div>
<div class="narrow"><p>{chip("prospective", "Under development")}</p>
<p>dm3-lab intends to offer formal-verification and audit work built on its Lean infrastructure: independent re-checking of formal developments, axiom audits and reproducibility records. No engagement terms are published yet. Enquiries are welcome.</p>
<p><a class="btn primary" href="partners.html">Partnerships and contact</a></p></div></div></section>
"""
page("platform.html", "AI4 platform — dm3-lab",
     "AI4 is the product platform developed by dm3-lab. Immigration is one application, not the whole business.", platform_body)

# --------------------------------------------------------------------------- integrity
ledger = open(os.path.join(ROOT, "assets", "ledger_table.html"), encoding="utf-8").read()
additions = """<div class="tablewrap"><table><thead><tr><th>Claim</th><th>Status</th><th>What the record is, and its limits</th><th>Source</th></tr></thead><tbody>
<tr><td class="item">Euler 1747: the final theorem compiles in CI with only the three standard axioms</td><td class="stat"><span class="chip c-checked">Checked by CI</span></td><td>Read from the logs of runs 8 and 9: the declaration-specific axiom reports list propext, Classical.choice and Quot.sound. This is compilation evidence. It is not certification: the additional statement assertion and negative controls had not completed.</td><td>Actions, runs 8 and 9</td></tr>
<tr><td class="item">Euler 1747: unconditional Lean certification</td><td class="stat"><span class="chip c-pending">Pending</span></td><td>Run 10 is the first run of the single-process verification gate. No certification is claimed until it and its receipts have been read in full.</td><td>Actions, run 10</td></tr>
<tr><td class="item">Euler 1747: the source theorem (Howe, Huffman, Kohlmeyer, Kruer)</td><td class="stat"><span class="chip c-unaudited">Unrefereed</span></td><td>A preprint from November 2026, produced primarily by an AI system under human direction. Its analytic part has not been checked outside its authors.</td><td>hexagonmath.org</td></tr>
<tr><td class="item">Euler 1747: workflow failures in runs 7, 8 and 9</td><td class="stat"><span class="chip c-withdrawn">Corrected</span></td><td>Run 7: a name collision between two libraries. Run 8: a gate that compared a printed signature as text. Run 9: a harness time limit. None was a finding against the mathematics. Each was corrected by changing the workflow, not by weakening a check.</td><td><a href="euler.html">Euler page</a></td></tr>
<tr><td class="item">PHAT: no measured advantage over ordinary Lean</td><td class="stat"><span class="chip c-negative">Negative or inconclusive</span></td><td>Versions 0.3, 0.4, 0.4b and 0.5 negative; 0.6 context only; 0.7 inconclusive. Small pilots, one researcher.</td><td><a href="phat.html">PHAT page</a></td></tr>
<tr><td class="item">AXLE theorem counts</td><td class="stat"><span class="chip c-unaudited">Unaudited</span></td><td>Stated by the founder in July 2026; not independently reproduced.</td><td><a href="research.html#axle">Research page</a></td></tr>
<tr><td class="item">SLU; zero-knowledge verification</td><td class="stat"><span class="chip c-prospective">Prospective</span></td><td>Design discussion. Not implemented. Nothing tested.</td><td><a href="research.html">Research page</a></td></tr>
</tbody></table></div>"""

history = """<ul class="plain">
<li><strong>7 December 2026.</strong> The homepage was redesigned. The previous homepage (last revised 30 October 2026) is kept unchanged at <a href="index-2026-10-30.html">index-2026-10-30.html</a>. The ledger below is the 30 October ledger, unmodified, followed by the additions above.</li>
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
<p class="small" style="margin-top:1rem">Licences are stated in each repository. Text on this site is CC BY-NC-ND 4.0, as the papers.</p></div></section>

<section class="rule-top" id="repro"><div class="wrap"><div class="sec-head"><p class="kicker">Reproducibility</p><h2>Records you can check.</h2></div>
<div class="two"><ul class="plain">
<li><strong>CI receipts.</strong> Every Euler workflow run publishes its logs and receipt artifacts: <a href="https://github.com/TOTOGT/DM3-lab/actions/workflows/f8-unconditional-euler.yml">workflow runs</a>. Receipts carry pinned toolchain versions, source hashes and declaration-specific axiom reports.</li>
<li><strong>Pinned toolchains.</strong> Lean v4.35.0 with Mathlib at a fixed commit for the Euler build; the selectivity model is checked under its repository’s own pins.</li>
<li><strong>Axiom discipline.</strong> Only propext, Classical.choice and Quot.sound are accepted. A gate script rejects anything else, and negative controls show that the gate can fail.</li></ul>
<ul class="plain">
<li><strong>Ledger checker.</strong> <code>check_site.py</code> in the repository checks this site’s ledger against its sources and fails on doctored inputs.</li>
<li><strong>PHAT research record.</strong> <a href="https://totogt.github.io/geometry/phat/research-record.html">Versioned results, including negative ones</a>.</li>
<li><strong>Archives.</strong> The superseded homepages are kept: <a href="archive.html">site archive</a>.</li></ul></div>
<p class="small" style="margin-top:1.2rem">The Euler CI build restores a certified checkpoint instead of rebuilding a dependency closure of tens of thousands of modules, so it is not expected to run on a laptop. The receipts are the reproducibility record for that build.</p></div></section>
"""
page("publications.html", "Publications and records — dm3-lab",
     "Papers, open-source repositories and reproducibility records published by dm3-lab.", pub_body)

# --------------------------------------------------------------------------- partners
partners_body = head("Partnerships and contact", "Institutional partnerships sought.",
  "dm3-lab does not claim any partnership on this site. The following are the kinds of collaboration it is looking for.") + f"""
<section class="rule-top"><div class="wrap"><div class="sec-head"><p class="kicker">Sought</p><h2>Five kinds of partner.</h2></div>
<div class="rows">
{row("01", "Universities and mathematical research institutes", "Referees for the Euler formalization and its source theorem; independent audit of the foundation text’s four theorems; a host for visiting or joint work.", chip("open", "Sought"), "")}
{row("02", "Formal-methods and Lean groups", "A credentialed witness to rebuild the AXLE corpus and confirm its theorem counts; review of the verification gate design; upstream contributions where they fit.", chip("open", "Sought"), "")}
{row("03", "Research funders", "Support for operating the laboratory and for the experiments recorded on the PHAT page, including prospective collection where existing data cannot answer a question.", chip("open", "Sought"), "")}
{row("04", "Commercial partners", "Organisations interested in applications of the AI4 platform, or in formal-verification and audit engagements.", chip("open", "Sought"), "")}
{row("05", "Applied scientists", "Chemists and physicists with measured data for the selectivity model and the aperiodic-media work, which both wait on it.", chip("open", "Sought"), "")}
</div></div></section>

<section class="rule-top" id="contact"><div class="wrap"><div class="sec-head"><p class="kicker">Contact</p><h2>Write to the laboratory.</h2></div>
<dl class="facts narrow">
<dt>Email</dt><dd><a href="mailto:{EMAIL}">{EMAIL}</a></dd>
<dt>Principal</dt><dd>Pablo Nogueira Grossi · ORCID <a href="https://orcid.org/0009-0000-6496-2186">0009-0000-6496-2186</a></dd>
<dt>Location</dt><dd>Newark, New Jersey</dd>
<dt>Code</dt><dd><a href="https://github.com/TOTOGT">github.com/TOTOGT</a></dd>
<dt>Entity</dt><dd>dm3-lab is operated by G6 LLC.</dd>
</dl>
<p class="small narrow" style="margin-top:1.2rem">Please say which line of work you are writing about, and whether you are asking for review, access or collaboration.</p></div></section>
"""
page("partners.html", "Partnerships and contact — dm3-lab",
     "Institutional partnerships sought by dm3-lab, and how to contact the laboratory.", partners_body)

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
