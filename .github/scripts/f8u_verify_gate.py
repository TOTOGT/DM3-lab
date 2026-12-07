#!/usr/bin/env python3
"""R9 gate checks for the F8Final compiler output and the F8Verify output.

usage: f8u_verify_gate.py final <F8Final.out>      (theorem-name line, three axiom reports, allow-list, error, sorry)
       f8u_verify_gate.py verify <F8Verify.out>    (F8Verify compiled; two axiom reports on the assertion theorems; allow-list)
       f8u_verify_gate.py axioms <file> NAME...    (generic: each NAME has an allowed-axioms-only report)
Exit 0 = PASS, 1 = FAIL. The printed theorem signature is deliberately NOT compared as text:
the type is asserted by the Lean kernel in F8Verify.lean.
"""
import re, sys

STD = {"propext", "Classical.choice", "Quot.sound"}


def axiom_failures(t, names):
    fail = []
    for name in names:
        m = re.search(r"'%s' depends on axioms: \[([^\]]*)\]" % re.escape(name), t)
        if not m:
            fail.append("missing axiom report " + name)
            continue
        ax = {a.strip() for a in m.group(1).split(",") if a.strip()}
        if not ax <= STD:
            fail.append("extra axioms in %s: %s" % (name, sorted(ax - STD)))
    return fail


def common_failures(t):
    fail = []
    if re.search(r"error", t, re.I):
        fail.append("error text")
    if re.search(r"(^|[^A-Za-z_])sorry", t):
        fail.append("sorry text")
    return fail


def check_final(t):
    fail = common_failures(t)
    if not re.search(r"^F8Final\.euler_1747_unconditional\s*:", t, re.M):
        fail.append("theorem name line 'F8Final.euler_1747_unconditional :' missing")
    fail += axiom_failures(t, ("RPCert.singlePrimeRP_certified", "F8Final.singlePrime_adapter",
                               "F8Final.euler_1747_unconditional"))
    return fail


def check_verify(t):
    fail = common_failures(t)
    fail += axiom_failures(t, ("F8Verify.eulerGood_is_A", "F8Verify.statement_matches"))
    return fail


if __name__ == "__main__":
    mode, path = sys.argv[1], sys.argv[2]
    t = open(path, encoding="utf-8").read()
    if mode == "final":
        fail = check_final(t)
    elif mode == "verify":
        fail = check_verify(t)
    elif mode == "axioms":
        fail = axiom_failures(t, sys.argv[3:])
    else:
        sys.exit(2)
    print("GATE[%s]" % mode, "PASS" if not fail else "FAIL", fail)
    sys.exit(1 if fail else 0)
