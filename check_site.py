#!/usr/bin/env python3
"""
check_site.py -- checks the dm3-lab pages against rules and sources instead of trusting the sentences.

  [1] structure (all pages): status chips use an allowed class; every in-page link target exists;
      links are https:, mailto:, #anchor or relative files that exist.
  [2] wording: phrases the V5 narrowing withdrew appear only on integrity.html; no page claims the
      Euler formalization is certified; the Euler page says certification is pending.
  [3] archive: index-2026-10-30.html is byte-identical to the 2026-10-30 homepage (sha256 pinned);
      the preserved ledger table is byte-identical to the table inside that archive.
  [4] sources (needs sibling clones ../io and ../geometry; skipped with a notice if absent):
      DOIs, the 200000 trial count, the commit hash, the scripts named in the ledger.
  Controls: each check type is also run on a doctored input and must FAIL there.

Run:  python3 check_site.py
"""
import hashlib, os, re, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
PAGES = ['index','research','infrastructure','products','ai4','euler','reproducibility','phat','integrity','publications','founder','collaborate','archive']
def rd(f): return open(os.path.join(HERE, f), encoding='utf-8').read()
HTML = {n: rd(n + '.html') for n in PAGES}
FAIL = []
def check(name, ok, note=''):
    print('  [%s] %s' % ('PASS' if ok else 'FAIL', name) + (('  -- ' + note) if note and not ok else ''))
    if not ok: FAIL.append(name)
def control(name, would_pass):
    print('  [%s] control: %s' % ('OK  ' if not would_pass else 'BLIND', name))
    if would_pass: FAIL.append('blind control: ' + name)

ALLOWED = {'verified','checked','derived','open','unaudited','withdrawn','progress','pending','prospective','negative'}
def chips_ok(html):
    used = set(re.findall(r'class="chip c-([a-z]+)"', html))
    return used <= ALLOWED
def links_ok(html):
    ids = set(re.findall(r'\bid="([^"]+)"', html))
    for h in re.findall(r'href="([^"]*)"', html):
        if h.startswith('#'):
            if h[1:] not in ids: return False
        elif h.startswith('https://') or h.startswith('mailto:'): pass
        elif '://' in h or ':' in h: return False
        else:
            f = h.split('#')[0]
            if f and not os.path.exists(os.path.join(HERE, f)): return False
    return True
WITHDRAWN = r'Coherence Bridge|helical attractor|helical phase|unified theory|Millennium'
def wording_ok(html): return not re.search(WITHDRAWN, html, re.I)
CERT = r'fully certified|certification complete|has been certified|is certified|now certified|certified unconditional'
def cert_ok(html): return not re.search(CERT, html, re.I)

print('[1] structure')
for n in PAGES:
    check('%s.html: chips allowed' % n, chips_ok(HTML[n]))
    check('%s.html: links resolve' % n, links_ok(HTML[n]))
control('an unknown chip class must fail', chips_ok('<span class="chip c-proven">x</span>'))
control('a dead #anchor must fail', links_ok('<a href="#nowhere">x</a><div id="a"></div>'))
control('an http: link must fail', links_ok('<a href="http://example.com">x</a>'))
control('a link to a missing file must fail', links_ok('<a href="no-such-file.html">x</a>'))
print('[2] wording')
for n in PAGES:
    if n != 'integrity':
        check('%s.html: no withdrawn phrase outside the integrity page' % n, wording_ok(HTML[n]))
    check('%s.html: no claim that Euler is certified' % n, cert_ok(HTML[n]))
check('euler.html reports the CI kernel check and that external review is outstanding', 'passed in continuous integration' in HTML['euler'] and 'outstanding' in HTML['euler'])
check('euler.html keeps the three layers separate', all(k in HTML['euler'] for k in ('Lean kernel check','Fidelity to the original theorem','Independent external review')))
check('euler.html carries no run-by-run failure history (moved to reproducibility.html)', 'phiSh' not in HTML['euler'] and '568de3f' not in HTML['euler'] and '568de3f' in HTML['reproducibility'])
check('run 11 is recorded as PREFLIGHT_REJECTED, not a failure of the mathematics', 'PREFLIGHT_REJECTED' in HTML['reproducibility'] and 'Not a mathematical or certification failure' in HTML['reproducibility'])
check('reproducibility.html holds the run history and pins', 'Run history' in HTML['reproducibility'] and '56a0058' in HTML['reproducibility'])
check('ai4.html says not legal advice and synthetic cases only', 'not legal advice' in HTML['ai4'] and 'synthetic' in HTML['ai4'])
check('ai4.html and products.html name AI4 as the platform and Immigration as first application', all('first application' in HTML[p] for p in ('ai4','products')))
check('infrastructure.html lists AXLE, PHAT, SLU, zero-knowledge as stated', all(k in HTML['infrastructure'] for k in ('AXLE','PHAT','SLU','zero-knowledge')))
check('home page shows Research, Infrastructure, Products tiers', all(k in HTML['index'] for k in ('dm3-lab — Research','dm3-lab — Infrastructure','dm3-lab — Products')))
check('index.html reports Euler as a CI check with external review outstanding', 'Kernel check passed in CI' in HTML['index'] and 'external review is outstanding' in HTML['index'])
check('zero-knowledge is labelled prospective and not implemented', 'Not implemented' in HTML['index'] or 'Not implemented' in HTML['research'] or 'not implemented' in HTML['research'])
control('a doctored page that claims certification must fail', cert_ok(HTML['euler'] + ' The theorem is certified.'))
control('a doctored page with a withdrawn phrase must fail', wording_ok(HTML['research'] + ' the Coherence Bridge unifies seven fields'))
print('[2b] privacy and unverified claims')
PHONE = r'\(?\b\d{3}\)?[ .-]\d{3}[ .-]\d{4}\b'
STREET = r'\b\d{1,5} [A-Z][a-z]+ (Street|St\.|Avenue|Ave\.|Road|Rd\.|Boulevard|Blvd)\b'
MONEY = r'[$€£]\s?\d|\b\d+\s?(million|billion|USD|EUR)\b|valued at|valuation of|\b\d+ customers\b|\bARR\b|MRR'
for n in PAGES:
    if n == 'archive': continue
    check('%s.html: no phone number or street address' % n, not re.search(PHONE, HTML[n]) and not re.search(STREET, HTML[n]))
    check('%s.html: no currency amount, revenue, valuation or customer count' % n, not re.search(MONEY, HTML[n]))
control('a phone number must be caught', not re.search(PHONE, 'call 201-555-0123'))
control('a currency amount must be caught', not re.search(MONEY, 'raising $300k'))
control('a street address must be caught', not re.search(STREET, 'lives at 12 Main Street'))
print('[3] archive')
arch = open(os.path.join(HERE, 'index-2026-10-30.html'), 'rb').read()
check('archived homepage is byte-identical to the 2026-10-30 homepage',
      hashlib.sha256(arch).hexdigest() == '2c681d88f3541726453fc5dd9930317a7e032ae270eddee358944ce307f3b7cb')
tbl = re.search(r'<table.*?</table>', arch.decode('utf-8'), re.S).group(0)
check('integrity.html holds the 2026-10-30 ledger table unchanged', tbl in HTML['integrity'])
check('the April 2026 homepage still exists', os.path.exists(os.path.join(HERE, 'index-legacy.html')))
control('a one-byte change to the archive must fail', hashlib.sha256(arch + b' ').hexdigest() == '2c681d88f3541726453fc5dd9930317a7e032ae270eddee358944ce307f3b7cb')
print('[4] sources')
io, geo = os.path.join(HERE, '..', 'io'), os.path.join(HERE, '..', 'geometry')
def read(p):
    try: return open(p, encoding='utf-8', errors='replace').read()
    except OSError: return None
PUB = HTML['publications']
if not (os.path.isdir(io) and os.path.isdir(geo)):
    print('  [SKIP] sibling clones ../io and ../geometry not found; source checks not run')
else:
    gcm = read(os.path.join(geo, 'gcm-framework.html')); gv = read(os.path.join(geo, 'gcm-framework-verify.py'))
    iop = read(os.path.join(io, 'index.html'))
    LED = HTML['integrity']
    check('GCM DOI 20230610 is on the GCM page and on this site', '10.5281/zenodo.20230610' in (gcm or '') and '10.5281/zenodo.20230610' in PUB)
    check('V6 DOI 22929142 is on the io page and on this site', '10.5281/zenodo.22929142' in (iop or '') and '10.5281/zenodo.22929142' in PUB)
    check('GCM verifier uses 200000 trials', 'range(200000)' in (gv or '') and '200,000' in LED)
    check('GCM page lists eight axioms and four theorems', 'Eight Axioms' in (gcm or '') and 'Theorem D' in (gcm or ''))
    for f in ('fixed_norm_width_check.py', 'cage_threshold_check.py'):
        check('io/scripts/%s exists and is named in the ledger' % f, os.path.exists(os.path.join(io, 'scripts', f)) and f in LED)
    try:
        out = subprocess.run(['git', '--no-optional-locks', '-C', io, 'cat-file', '-t', '6127948'], capture_output=True, text=True).stdout.strip()
        check('io commit 6127948 exists', out == 'commit')
    except Exception as e:
        check('io commit 6127948 exists', False, str(e))
    check('io page says 28/28 for the current file', '<strong>28/28</strong>' in (iop or '') and '28 of 28' in LED)
    control('a wrong DOI must fail', '10.5281/zenodo.99999999' in (gcm or ''))
print()
if FAIL: print('FAILED:', FAIL); sys.exit(1)
print('ALL CHECKS PASSED. This checks the pages against rules and sources; it does not re-run any Lean or any experiment.')
