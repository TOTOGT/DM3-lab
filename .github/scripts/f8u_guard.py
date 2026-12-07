#!/usr/bin/env python3
"""F8-unconditional statement/proof-body preservation guard (fails closed).
Relative to BASE (the L10a head 7c791ef):
  * no existing file under euler/lean may change (no M/D);
  * the ONLY added files under euler/lean are the 51 recorded modules (byte-identical to the verified Lean 4.32 sources,
    sha256 in f8u_src432.sha256) plus EulerLean/ED/F8Join.lean;
  * no forbidden token (sorry, admit, axiom, native_decide, unsafe, opaque, implemented_by) in any added module;
  * rp-cert is byte-identical to the certified L9 tree (tree 77082df4... of f432f33);
  * additions outside euler/lean are limited to .github/, f8-final/, rp-cert/.
Any 4.35 compatibility edit must be a LATER commit that edits this guard's register explicitly."""
import hashlib, re, subprocess, sys
BASE = sys.argv[1]
RP_TREE = "77082df4f0419c880d9e2f4259b184646f16b924"
def sh(*a): return subprocess.check_output(a, text=True)
# R8 (after CI run 47748426723: F8Final import failed, root-level `phiSh` is declared both by HurwitzTwo and by StacksFrontier ModuleAdjunction): identifier rename register REN below.
#   Each entry (new, old) is a pure identifier substitution; reversing it textually must reproduce the registered 4.32 hash exactly, so no other byte may differ.
# R6 (after CI run 47738936061: HurwitzL8d one_mem_strictPeriods_Gamma0 17:2 unsolved goals on Mathlib 56a00585): proof-body repair of that theorem only, registered below.
# R5 (after CI run 47628577358: HurwitzL8b summable_E rw [this] pattern mismatch at 157:6): form-independent proof tail, registered below.
# Proof-body change register (R2, after CI run 47616332084: HurwitzTheta, EulerP2J failed on Mathlib 56a00585). Only these exact edits are allowed;
# the registered 4.32 hash must be recovered by reversing them. No declaration header changes.
REG = {
 "euler/lean/EulerLean/ED/HurwitzTheta.lean": [("  rw [Fin.prod_univ_four]\n  show f 0 y.1.1 * f 1 y.1.2 * f 2 y.2.1 * f 3 y.2.2 = _\n  ring\n", "  simp [Fin.prod_univ_four, e4]; ring\n")],
 "euler/lean/EulerLean/ED/EulerP2J.lean": [
  ("  fin_cases i <;> fin_cases j <;> simp [red2, sl2T, gT, sT] <;> first | rfl | decide\n", "  fin_cases i <;> fin_cases j <;> simp [red2, sl2T, gT, sT]\n"),
  ("  fin_cases i <;> fin_cases j <;> simp [red2, sl2S, gS, sS] <;> first | rfl | decide\n", "  fin_cases i <;> fin_cases j <;> simp [red2, sl2S, gS, sS]\n")],
 "euler/lean/EulerLean/ED/HurwitzCosets.lean": [
  ('    have e2 : (lamEquiv hp k).1 i = ((k.1 i : ℤ) : ℝ) / (2 * (p : ℝ) ^ 2) := by\n      first\n        | rfl\n        | simp only [lamEquiv, Equiv.ofBijective_apply]\n    rw [e2]\n    have hk := key (p : ℂ) ((k.1 i : ℤ) : ℂ) ((r i : ℤ) : ℂ) hpc\n    push_cast\n    first\n      | linear_combination hk\n      | (field_simp; ring; done)\n', "    simp only [lamEquiv, Equiv.ofBijective_apply]\n    push_cast\n    field_simp\n    ring\n"),
  ('  have key : ∀ (P a b : ℂ), P ≠ 0 →\n      (P * (a / (2 * P ^ 2)) + b / (2 * P)) ^ 2 = (a + b) ^ 2 / (4 * P ^ 2) := by\n    intro P a b hP\n    have h : P * P⁻¹ = 1 := mul_inv_cancel₀ hP\n    linear_combination (a * P⁻¹ / 2 * ((P * (a / (2 * P ^ 2)) + b / (2 * P)) + (a + b) / (2 * P))) * h\n', "")],
 "euler/lean/EulerLean/ED/HurwitzL8b.lean": [('  have key : ∀ u : Lam 1,\n      cexp (2 * π * I * τ * ∑ i, ((((lamEquiv (p := 1) one_ne_zero u).1 i : ℝ)) : ℂ) ^ 2) = E τ u.1 := by\n    intro u\n    have e : ∀ i, ((((lamEquiv (p := 1) one_ne_zero u).1 i : ℝ)) : ℂ) = ((u.1 i : ℤ) : ℂ) / 2 := by\n      intro i\n      have e0 : (lamEquiv (p := 1) one_ne_zero u).1 i = ((u.1 i : ℤ) : ℝ) / (2 * ((1 : ℕ) : ℝ) ^ 2) := by\n        first\n          | rfl\n          | simp only [lamEquiv, Equiv.ofBijective_apply]\n      rw [e0]\n      first\n        | (push_cast; ring)\n        | (push_cast; field_simp; done)\n        | (push_cast; field_simp; ring)\n    have hs : ∑ i, ((((lamEquiv (p := 1) one_ne_zero u).1 i : ℝ)) : ℂ) ^ 2\n        = (∑ i, ((u.1 i : ℤ) : ℂ) ^ 2) / 4 := by\n      rw [Finset.sum_div]\n      refine Finset.sum_congr rfl fun i _ => ?_\n      rw [e i]; ring\n    have hc : (((∑ i, u.1 i ^ 2 : ℤ)) : ℂ) = ∑ i, ((u.1 i : ℤ) : ℂ) ^ 2 := by\n      first\n        | (push_cast; done)\n        | (push_cast; rfl)\n        | simp\n    unfold E\n    first\n      | (rw [hs, hc]; congr 1; ring)\n      | (rw [hs]; congr 1; push_cast; ring)\n      | (congr 1; rw [hs]; push_cast; ring)\n  refine h.congr fun u => ?_\n  first\n    | exact key u\n    | (simp only [Function.comp]; exact key u)\n', '  refine h.congr fun u => ?_\n  unfold E\n  simp only [Function.comp, lamEquiv, Equiv.ofBijective_apply]\n  congr 1\n  push_cast\n  have : ∑ x, ((((u.1 x : ℤ) : ℂ)) / (2 * 1 ^ 2)) ^ 2 = (∑ x, ((u.1 x : ℤ) : ℂ) ^ 2) / 4 := by\n    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_; ring\n  rw [this]; ring\n')],
 "euler/lean/EulerLean/ED/HurwitzL8d.lean": [('  · refine Units.ext (Matrix.ext fun i j => ?_)\n    have key : ((Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T :\n          Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j\n        = (((↑ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ℝ) := by\n      first\n        | rfl\n        | (rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]; rfl)\n        | simp only [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,\n            RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, algebraMap_int_eq]\n        | simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe]\n        | simp [Matrix.SpecialLinearGroup.mapGL]\n    rw [key]\n    fin_cases i <;> fin_cases j <;> first\n      | simp [ModularGroup.coe_T]\n      | norm_num [ModularGroup.coe_T]\n      | simp [ModularGroup.T]\n', '  · ext i j\n    fin_cases i <;> fin_cases j <;> simp [ModularGroup.T, Matrix.SpecialLinearGroup.mapGL]\n')],
}
REN = {p: [("EulerLean.Hurwitz.phiSh", "phiSh")] for p in (
 "euler/lean/EulerLean/ED/HurwitzTwo.lean", "euler/lean/EulerLean/ED/HurwitzIso.lean",
 "euler/lean/EulerLean/ED/HurwitzIso2.lean", "euler/lean/EulerLean/ED/HurwitzL8a.lean")}
fail = []
diff = [l.split("\t") for l in sh("git", "diff", "--name-status", BASE, "HEAD").splitlines()]
rec = {}
for l in open(".github/scripts/f8u_src432.sha256"):
    h, n = l.split(); rec["euler/lean/EulerLean/ED/" + n] = h
allowed_new = set(rec) | {"euler/lean/EulerLean/ED/F8Join.lean"}
for st, *paths in diff:
    p = paths[-1]
    if p.startswith("euler/lean/"):
        if st != "A": fail.append("non-add change under euler/lean: %s %s" % (st, p))
        elif p not in allowed_new: fail.append("unexpected added file: " + p)
    elif not (p.startswith(".github/") or p.startswith("f8-final/") or p.startswith("rp-cert/")):
        fail.append("change outside allowed paths: %s %s" % (st, p))
added = {p[-1] for st, *p in diff if st == "A" and p[-1].startswith("euler/lean/")}
for p in sorted(allowed_new - added): fail.append("missing expected file: " + p)
tok = re.compile(r"\b(sorry|admit|native_decide|unsafe|opaque|implemented_by)\b|^\s*(private\s+)?axiom\b", re.M)
for p in sorted(added):
    data = open(p, "rb").read()
    if p in rec:
        txt = data.decode()
        for new, old in REG.get(p, []):
            if txt.count(new) != 1: fail.append("registered edit missing/duplicated in " + p)
            txt = txt.replace(new, old)
        for new, old in REN.get(p, []):
            if txt.count(new) < 1: fail.append("registered rename missing in " + p)
            txt = txt.replace(new, old)
        if hashlib.sha256(txt.encode()).hexdigest() != rec[p]: fail.append("hash differs from 4.32 source beyond the register: " + p)
    s = re.sub(r"/-.*?-/", "", data.decode(), flags=re.S); s = re.sub(r"--.*", "", s)
    m = tok.search(s)
    if m: fail.append("forbidden token %r in %s" % (m.group(0).strip(), p))
if sh("git", "rev-parse", "HEAD:rp-cert").strip() != RP_TREE: fail.append("rp-cert tree differs from certified L9 tree")
print("added modules checked:", len(added), "| registered 4.32 hashes:", len(rec))
print("GUARD", "PASS" if not fail else "FAIL")
for f in fail: print(" -", f)
sys.exit(1 if fail else 0)
