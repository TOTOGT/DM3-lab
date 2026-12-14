#!/usr/bin/env python3
"""Gate checks for the F8Final compiler output and the consolidated F8Verify output (R10).

usage: f8u_verify_gate.py final <F8Final.out>      (theorem-name line, three axiom reports, allow-list, error, sorry)
       f8u_verify_gate.py verify <F8Verify.out>    (consolidated F8Verify output: positives, controls A/B markers, control C, DONE)
       f8u_verify_gate.py axioms <file> NAME...    (generic: each NAME has an allowed-axioms-only report)
Exit 0 = PASS, 1 = FAIL. The printed theorem signature is deliberately NOT compared as text:
the type is asserted by the Lean kernel in F8Verify.lean.
"""
import re, sys

STD = {"propext", "Classical.choice", "Quot.sound"}


def axiom_set(t, name):
    """Require exactly one complete, line-anchored report for a target."""
    prefix = r"^'" + re.escape(name) + r"' "
    starts = list(re.finditer(prefix[1:] + r"(?:depends on axioms:|does not depend on any axioms)", t))
    if len(starts) != 1 or (starts[0].start() != 0 and t[starts[0].start() - 1] != "\n"):
        return None
    tail = t[starts[0].start():]
    if re.match(prefix + r"does not depend on any axioms[ \t]*$", tail, re.M):
        return set()
    m = re.match(prefix + r"depends on axioms:[ \t\r\n]*\[([^\[\]]*)\][ \t]*$", tail, re.M)
    if not m:
        return None
    body = m.group(1).strip()
    if not body:
        return None
    names = [a.strip() for a in body.split(",")]
    if any(not a or re.search(r"\s", a) for a in names) or len(names) != len(set(names)):
        return None
    return set(names)


def axiom_failures(t, names):
    fail = []
    for name in names:
        ax = axiom_set(t, name)
        if ax is None:
            fail.append("missing, duplicate or malformed axiom report " + name)
        elif not ax <= STD:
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
    # positive assertions keep only the standard axioms
    fail += axiom_failures(t, ("F8Verify.eulerGood_is_A", "F8Verify.statement_matches"))
    # progress and controls A/B (rejection for the intended type mismatch is verified inside Lean; the markers prove it ran)
    for marker in ("F8V PROGRESS start", "F8V CONTROL A REJECTED", "F8V CONTROL B REJECTED", "F8V PROGRESS DONE"):
        if marker not in t:
            fail.append("missing marker: " + marker)
    # control C: its report must exist, show the unauthorized axiom, and be REJECTED by the allow-list
    axc = axiom_set(t, "F8Verify.NegC.t")
    if axc is None:
        fail.append("control C: report for F8Verify.NegC.t missing")
    elif "F8Verify.NegC.cheat" not in axc:
        fail.append("control C: unauthorized axiom not visible in its report")
    elif not axiom_failures(t, ("F8Verify.NegC.t",)):
        fail.append("control C: unauthorized axiom was NOT rejected by the allow-list")
    return fail


def timings(t):
    ms = [int(x) for x in re.findall(r"mono_ms=(\d+)", t)]
    return (max(ms) - min(ms)) if len(ms) >= 2 else None


if __name__ == "__main__":
    mode, path = sys.argv[1], sys.argv[2]
    t = open(path, encoding="utf-8").read()
    if mode == "final":
        fail = check_final(t)
    elif mode == "verify":
        fail = check_verify(t)
        print("in_process_elaboration_ms=%s" % timings(t))
    elif mode == "axioms":
        fail = axiom_failures(t, sys.argv[3:])
    else:
        sys.exit(2)
    print("GATE[%s]" % mode, "PASS" if not fail else "FAIL", fail)
    sys.exit(1 if fail else 0)
