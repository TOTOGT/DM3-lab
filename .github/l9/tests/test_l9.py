#!/usr/bin/env python3
"""Synthetic regression tests for the L9 diagnostic helpers (no network, no Lean). Run: python3 .github/l9/tests/test_l9.py"""
import os, io, sys, json, tarfile, tempfile, subprocess, unittest, hashlib, zipfile
H = os.path.join(os.path.dirname(__file__), "..")
def run(*a, stdin=None):
    r = subprocess.run([sys.executable, *a], input=stdin, capture_output=True); return r.returncode, r.stdout.decode(errors="replace")
D = lambda *a, **k: run(os.path.join(H, "l9_diag.py"), *a, **k)

class T(unittest.TestCase):
    def setUp(self): self.d = tempfile.mkdtemp()
    def p(self, *x): return os.path.join(self.d, *x)
    # 1 digest mismatch / unavailable / match
    def test_digest(self):
        z = self.p("a.zip"); zipfile.ZipFile(z, "w").writestr("x", "hello"); h = hashlib.sha256(open(z, "rb").read()).hexdigest()
        for rep, want in (("sha256:" + h, 0), ("sha256:" + "0" * 64, 3), (None, 4)):
            json.dump({"digest": rep, "size_in_bytes": 1}, open(self.p("m.json"), "w")); self.assertEqual(D("digest", z, self.p("m.json"))[0], want, rep)
    # 2 empty tar metadata
    def test_empty_tar(self):
        buf = io.BytesIO(); tarfile.open(fileobj=buf, mode="w").close()
        self.assertEqual(D("tarmeta", self.p("e.jsonl"), stdin=buf.getvalue())[0], 1)
        self.assertEqual(D("tarmeta", self.p("e2.jsonl"), stdin=b"not a tar")[0], 2)
        open(self.p("empty.jsonl"), "w").close(); os.makedirs(self.p("r")); self.assertNotEqual(D("verify", self.p("empty.jsonl"), self.p("r"), self.p("o"))[0], 0)
    def _tree(self, **kw):
        r = self.p("r"); os.makedirs(r + "/b/lib", exist_ok=True)
        open(r + "/b/lib/x.olean", "wb").write(b"olean12345")
        if kw.get("wrongtype"): os.makedirs(r + "/b/lib/y.ilean")
        else: open(r + "/b/lib/y.ilean", "wb").write(b"abc")
        if kw.get("short"): open(r + "/b/lib/x.olean", "wb").write(b"olean")
        if kw.get("extra"): open(r + "/b/lib/z.junk", "wb").write(b"x")
        ents = [{"n": "b", "t": "5", "s": 0, "l": ""}, {"n": "b/lib", "t": "5", "s": 0, "l": ""}, {"n": "b/lib/x.olean", "t": "0", "s": 10, "l": ""}, {"n": "b/lib/y.ilean", "t": "0", "s": 3, "l": ""}]
        open(self.p("m.jsonl"), "w").write("\n".join(json.dumps(e) for e in ents)); return r
    def test_verify(self):
        r = self._tree(); self.assertEqual(D("verify", self.p("m.jsonl"), r, self.p("o"))[0], 0)
    def test_verify_failures(self):
        for kw in ({"wrongtype": 1}, {"short": 1}, {"extra": 1}):
            import shutil; shutil.rmtree(self.p("r"), ignore_errors=True); r = self._tree(**kw)
            self.assertEqual(D("verify", self.p("m.jsonl"), r, self.p("o"))[0], 1, kw)
    # 4 + inventory fixtures
    def _inv_tree(self, with_c=True, trace=b"{}", extra_mod=True):
        s = self.p("rp"); b = self.p("b")
        os.makedirs(s + "/RPCert", exist_ok=True); os.makedirs(s + "/.lake/packages/Stacks/Stacks", exist_ok=True)
        open(s + "/RPCert/SinglePrime.lean", "w").write("import Stacks.A\nimport Stacks.B\n"); open(s + "/RPCert/Axioms.lean", "w").write("import RPCert.SinglePrime\n")
        for m in "AB": open(f"{s}/.lake/packages/Stacks/Stacks/{m}.lean", "w").write("import Init\n")
        def mk(root, mod, exts, tr):
            for e in exts:
                d = f"{root}/lib/lean/{os.path.dirname(mod)}" if e not in ("c",) else f"{root}/ir/{os.path.dirname(mod)}"; os.makedirs(d, exist_ok=True)
                open(f"{d}/{os.path.basename(mod)}.{e}", "wb").write(b"olean-----" if e == "olean" else tr if e == "trace" else b"xx")
        full = ["olean", "ilean", "c", "trace"]
        mk(b + "/.lake/build", "RPCert/SinglePrime", full, trace); mk(b + "/.lake/build", "RPCert/Axioms", full, trace)
        mk(b + "/.lake/packages/Stacks/.lake/build", "Stacks/A", full, trace)
        mk(b + "/.lake/packages/Stacks/.lake/build", "Stacks/B", full if with_c else ["olean", "ilean", "trace"], trace)
        return s, b
    def test_inventory_complete_and_missing_artifact(self):
        s, b = self._inv_tree(with_c=True); self.assertEqual(D("inventory", "--src", s, "--build", b, "--out", self.p("i"))[0], 0)
        j = json.load(open(self.p("i.json"))); self.assertEqual(sum(j["remaining"].values()), 0)
        import shutil; shutil.rmtree(self.p("rp")); shutil.rmtree(self.p("b"))
        s, b = self._inv_tree(with_c=False); D("inventory", "--src", s, "--build", b, "--out", self.p("i2"))
        j = json.load(open(self.p("i2.json"))); self.assertEqual(j["remaining"].get("Stacks"), 1); self.assertEqual(j["status_counts"]["Stacks"]["MISSING_OUTPUT"], 1)
    def test_inventory_invalid_record(self):
        s, b = self._inv_tree(trace=b""); D("inventory", "--src", s, "--build", b, "--out", self.p("i3"))
        j = json.load(open(self.p("i3.json"))); self.assertEqual(sum(j["remaining"].values()), 4); self.assertIn("RECORD_INVALID", j["status_counts"]["Stacks"])
    # 3 + 5 projection
    def _proj(self, inv, env):
        json.dump(inv, open(self.p("inv.json"), "w")); open(self.p("m.env"), "w").write("\n".join(f"{k}={v}" for k, v in env.items()))
        rc, out = run(os.path.join(H, "l9_project.py"), self.p("inv.json"), self.p("m.env"), self.p("none.tsv"), self.p("none2.tsv"), self.p("p.txt")); self.assertEqual(rc, 0); return out
    ENV = {"usable_bytes": 150 * 2**30, "base_used_bytes": 40 * 2**30, "vol_physical_bytes": 20 * 2**30, "vol_logical_bytes": 80 * 2**30, "archive_bytes": 7 * 2**30,
           "sim_archive_bytes": 7 * 2**30, "sim_logical_bytes": 80 * 2**30, "compat_ok": "1", "sources_ok": "1", "sim_ok": "1", "integrity_ok": "1", "digest_verified": "1"}
    def test_missing_statistics_is_unknown(self):
        inv = {"label": "x", "logical_bytes": 80 * 2**30, "remaining": {"Stacks": 10}, "stats": {}, "unresolved": 0}
        out = self._proj(inv, self.ENV); self.assertIn("UNKNOWN", out); self.assertNotIn("fits", out.split("scenario")[-1])
    def test_failed_compat_invalidates(self):
        inv = {"label": "x", "logical_bytes": 80 * 2**30, "remaining": {"Stacks": 1}, "stats": {"Stacks": {"p50": 1, "mean": 1, "p90": 1, "max": 1}}}
        out = self._proj(inv, dict(self.ENV, compat_ok="0")); self.assertIn("PROJECTION INVALID", out); self.assertNotIn("median-size", out)
        out = self._proj(inv, dict(self.ENV, sources_ok="0")); self.assertIn("PROJECTION INVALID", out)
    def test_equal_to_capacity_is_not_a_fit(self):
        inv = {"label": "x", "logical_bytes": 80 * 2**30, "remaining": {"Stacks": 0}, "stats": {"Stacks": {"p50": 1, "mean": 1, "p90": 1, "max": 1}}}
        out = self._proj(inv, dict(self.ENV, usable_bytes=int(131 * 2**30 + 2 + 10 * 2**30)))
        self.assertIn("plain NO", out)
    INV = {"label": "x", "logical_bytes": 80 * 2**30, "remaining": {"Stacks": 0}, "stats": {"Stacks": {"p50": 1, "mean": 1, "p90": 1, "max": 1}}, "unresolved": 0, "parser_disagreements": 0, "built_not_in_closure": 0}
    def test_failed_save_sim_partial_archive_is_unknown(self):
        out = self._proj(self.INV, dict(self.ENV, sim_ok="0", sim_archive_bytes=1000))   # tiny partial archive would look like a fantastic ratio
        self.assertIn("UNKNOWN", out); self.assertNotIn("fits", out); self.assertNotIn("1/80000", out)
    def test_failed_integrity_is_conditional(self):
        out = self._proj(self.INV, dict(self.ENV, integrity_ok="0"))
        self.assertIn("NOT verified", out); self.assertIn("CONDITIONAL fits", out)
        self.assertNotIn("plain fits", out); self.assertNotIn("compressed fits", out)
        out = self._proj(self.INV, {k: v for k, v in self.ENV.items() if k != "integrity_ok"}); self.assertIn("CONDITIONAL", out)
    def test_incomplete_closure_is_conditional(self):
        for k in ("unresolved", "parser_disagreements", "built_not_in_closure"):
            out = self._proj(dict(self.INV, **{k: 3}), self.ENV); self.assertIn("dependency closure incomplete", out); self.assertIn("CONDITIONAL fits", out); self.assertNotIn("plain fits", out)
        out = self._proj(self.INV, self.ENV); self.assertIn("plain fits", out)   # clean case stays unqualified
    def test_restore_peak_formula(self):
        # base 40, state 80 logical, archive 7 (ratio 7/80), no remaining modules -> end 80, A = 7
        # plain restore = 40 + max(2*7, 80 + 1.5) = 121.5 ; compressed (vol ratio 0.25 -> 20) = 40 + max(14, 20 + 1.5) = 61.5
        out = self._proj(self.INV, self.ENV); row = [l for l in out.splitlines() if l.startswith("median-size")][0].split()
        self.assertEqual((row[2], row[3]), ("121.5", "61.5"))
        out = self._proj(self.INV, dict(self.ENV, archive_bytes=50 * 2**30)); row = [l for l in out.splitlines() if l.startswith("median-size")][0].split()   # huge archive: zip+parts dominates
        self.assertEqual(row[3], "%.1f" % (40 + 2 * 50.0 * (80 / 80)))   # A = end * (50/80) * ... see formula: A=50 GiB -> 40 + 100
    def test_milestones_default_not_reached(self):
        open(self.p("ms.tsv"), "w").write("M01\tPASS\tok\n"); rc, out = D("milestones", self.p("ms.tsv"), self.p("o"))
        self.assertIn("NOT REACHED", out); self.assertIn("PASS", out)
if __name__ == "__main__": unittest.main(verbosity=2)
