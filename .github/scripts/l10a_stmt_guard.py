#!/usr/bin/env python3
"""L10a statement-preservation guard.

Fails unless, relative to the Milestone 2 base commit, the ONLY change under euler/lean/EulerLean and euler/lean/agents is the
exact set of EIGHT single-line proof-term edits listed in ALLOWED (R2: five; R3: three Finset.prod_le_prod -> Finset.prod_le_prod₀), none of which lies inside a declaration header (the text from a
declaration keyword up to its first ':='). Any other edit, any statement change, any extra file fails closed.
"""
import re, subprocess, sys, hashlib

BASE = sys.argv[1]
ALLOWED = {
    "euler/lean/EulerLean/StageA4o.lean": {
        2526: ("  apply Set.ncard_image_of_injOn", "  apply Set.InjOn.ncard_image"),
        2592: ("  have hsplit := Finset.filter_card_add_filter_neg_card_eq_card (s := S)",
               "  have hsplit := Finset.card_filter_add_card_filter_not (s := S)"),
        2657: ("    apply Set.ncard_image_of_injOn", "    apply Set.InjOn.ncard_image"),
    },
    "euler/lean/EulerLean/ED/Stage83cut.lean": {
        3702: ("  exact Set.ncard_image_of_injOn (F_injOn n)", "  exact Set.InjOn.ncard_image (F_injOn n)"),
        3859: ("    rw [Set.ncard_image_of_injOn hinj, hU, Set.ncard_coe_finset, card_Dset 1 one_ne_zero]",
               "    rw [Set.InjOn.ncard_image hinj, hU, Set.ncard_coe_finset, card_Dset 1 one_ne_zero]"),
        # R3: Mathlib 56a00585 renamed the ordered-semiring lemma (h0 : 0 <= f i) (h1 : f i <= g i) to Finset.prod_le_prod₀
        990: ("        apply Finset.prod_le_prod", "        apply Finset.prod_le_prod₀"),
        2087: ("    Finset.prod_le_prod (fun q _ => Nat.zero_le _) hterm", "    Finset.prod_le_prod₀ (fun q _ => Nat.zero_le _) hterm"),
    },
    "euler/lean/EulerLean/ED/EDc0.lean": {
        280: ("  exact Finset.prod_le_prod (fun q _ => by positivity) (fun q _ => w_ge_succ hX _)",
              "  exact Finset.prod_le_prod₀ (fun q _ => by positivity) (fun q _ => w_ge_succ hX _)"),
    },
}
assert sum(len(v) for v in ALLOWED.values()) == 8, "the allowed set must contain exactly eight proof-term edits"
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
                  r"(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|axiom|opaque)\b")


def git(*a):
    return subprocess.check_output(["git", *a], text=True, errors="replace")


def headers(lines):
    spans, i = [], 0
    while i < len(lines):
        if DECL.match(lines[i]):
            j = i
            while j < len(lines) - 1 and ":=" not in lines[j] and not lines[j].rstrip().endswith(" where"):
                j += 1
            spans.append((i, j)); i = j + 1
        else:
            i += 1
    return spans


def main():
    changed = [l for l in git("diff", "--name-only", BASE, "HEAD", "--", "euler/lean/EulerLean", "euler/lean/agents").splitlines() if l]
    bad = [f for f in changed if f not in ALLOWED]
    if bad:
        print("GUARD FAIL: unexpected changed files:", bad); return 1
    missing = [f for f in ALLOWED if f not in changed]
    if missing:
        print("GUARD FAIL: expected edits absent:", missing); return 1
    for f, edits in ALLOWED.items():
        old = git("show", f"{BASE}:{f}").split("\n")
        new = git("show", f"HEAD:{f}").split("\n")
        if len(old) != len(new):
            print("GUARD FAIL: line count differs", f, len(old), len(new)); return 1
        diff = {i + 1: (o, n) for i, (o, n) in enumerate(zip(old, new)) if o != n}
        if diff != edits:
            print("GUARD FAIL: line edits differ from the allowed set", f); print(diff); return 1
        spans = headers(old)
        for ln in edits:
            if any(a <= ln - 1 <= b for a, b in spans):
                print("GUARD FAIL: edit inside a declaration header", f, ln); return 1
        if [old[a:b + 1] for a, b in headers(old)] != [new[a:b + 1] for a, b in headers(new)]:
            print("GUARD FAIL: declaration headers differ", f); return 1
        print("headers compared:", len(spans), "identical;", len(edits), "proof-term lines edited in", f)
        print("sha256 base", hashlib.sha256("\n".join(old).encode()).hexdigest(), "head", hashlib.sha256("\n".join(new).encode()).hexdigest())
    total = sum(len(v) for v in ALLOWED.values())
    if total != 8:
        print("GUARD FAIL: cumulative proof-term edits are", total, "not 8"); return 1
    print("cumulative proof-term edits relative to the Milestone 2 base:", total)
    print("STATEMENT_GUARD_PASS")
    return 0


raise SystemExit(main())
