#!/usr/bin/env python3
"""R8: compare two declaration inventories (Euler side vs RamanujanPetersson/Stacks side) and report EVERY name declared
independently on both sides. usage: decl_collisions.py EULER.tsv RP.tsv EULER.tsv.modules RP.tsv.modules OUT.txt
The two sides list disjoint module sets, so any shared full name is an independent declaration with an identical name
(Lean's import would stop at the first one). Shared dependencies (modules imported on both sides, e.g. Mathlib) are listed separately."""
import sys, collections
eu, rp, eum, rpm, out = sys.argv[1:6]
def load(p):
    d = collections.defaultdict(list)
    for l in open(p, encoding="utf-8", errors="replace"):
        f = l.rstrip("\n").split("\t")
        if len(f) >= 5: d[f[0]].append(f[1:])
    return d
E, R = load(eu), load(rp)
shared = sorted(set(E) & set(R))
pub = [n for n in shared if all(x[2] == "pub" for x in E[n] + R[n])]
priv = [n for n in shared if n not in pub]
em = {l.strip() for l in open(eum)}; rm = {l.strip() for l in open(rpm)}
both = sorted(em & rm)
roots = collections.Counter(m.split(".")[0] for m in both)
with open(out, "w") as o:
    o.write("# declaration-name collision inventory (elaborated environments)\n")
    o.write("euler-side names: %d | rp-side names: %d | identical full names: %d (public %d, private-mangled %d)\n" % (len(E), len(R), len(shared), len(pub), len(priv)))
    o.write("modules imported by both environments: %d, by root: %s\n" % (len(both), dict(roots)))
    non_lib = [m for m in both if m.split(".")[0] not in ("Mathlib", "Init", "Std", "Lean", "Batteries", "Aesop", "Qq", "Plausible", "ImportGraph", "ProofWidgets", "LeanSearchClient", "Cli")]
    o.write("modules imported by both that are not Mathlib/core/Batteries-family: %s\n" % non_lib)
    o.write("## COLLISIONS (name | euler module(s) | rp module(s))\n")
    for n in pub:
        o.write("%s | %s | %s\n" % (n, ",".join(sorted({x[1] for x in E[n]})), ",".join(sorted({x[1] for x in R[n]}))))
print(open(out).read()[:6000])
sys.exit(0)
