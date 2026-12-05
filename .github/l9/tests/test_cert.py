#!/usr/bin/env python3
"""Synthetic tests for l9_cert.py (no network, no Lean). Fixtures are written to match the Lake 4.35.0 output format read from its source;
they are NOT captured from a real run, so the first real run is what validates the text parsing (exit codes, the primary signal, do not depend on text)."""
import os, sys, tempfile, subprocess, unittest, json
H = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
def run(*a):
    r = subprocess.run([sys.executable, os.path.join(H, "l9_cert.py"), *a], capture_output=True); return r.returncode, r.stdout.decode(errors="replace")

class T(unittest.TestCase):
    def setUp(self): self.d = tempfile.mkdtemp()
    def p(self, n): return os.path.join(self.d, n)
    def env(self, name):
        with open(self.p(name)) as f: return dict(l.split("=", 1) for l in f.read().splitlines() if "=" in l)
    def w(self, name, txt):
        with open(self.p(name), "w") as f: f.write(txt)

    def test_up_to_date(self):
        self.w("l", "All targets up-to-date (29739 jobs).\n"); self.assertEqual(run("lakecheck", self.p("l"), "0", self.p("e"))[0], 0)
        e = self.env("e"); self.assertEqual(e["probe_state"], "UP_TO_DATE"); self.assertEqual(e["probe_jobs"], "29739"); self.assertEqual(e["probe_ood"], "0")
        self.assertEqual(run("probegate", self.p("e"), "1500")[0], 0)

    def test_out_of_date_small_and_large(self):
        cap = ["RamanujanPetersson.A:leanArts", "RamanujanPetersson.B:leanArts", "Stacks.X:leanArts", "RPCert.SinglePrime:leanArts"]
        txt = "✖ [10/50] Building Stacks.X\nerror: target is out-of-date and needs to be rebuilt\nSome required targets logged failures:\n" + "".join(f"- {c}\n" for c in cap)
        self.w("l", txt); run("lakecheck", self.p("l"), "3", self.p("e")); e = self.env("e")
        self.assertEqual((e["probe_state"], e["probe_ood"], e["probe_jobs"], e["probe_guard"]), ("OUT_OF_DATE_LISTED", "4", "50", "ARM"))
        self.assertEqual(json.loads(e["probe_ood_by_root"]), {"RamanujanPetersson": 2, "Stacks": 1, "RPCert": 1})
        rc, out = run("probegate", self.p("e"), "1500"); self.assertEqual(rc, 0); self.assertIn("GUARDED", out); self.assertIn("not a proven count", out)   # proceeds ONLY guarded: the list is not shown to be the stale closure
        self.assertEqual(run("probegate", self.p("e"), "3")[0], 1)         # above the limit: stop
        self.assertIn("at least", run("probegate", self.p("e"), "3")[1])
        self.w("l2", "Some required targets logged failures:\n" + "".join(f"- Mathlib.M{i}:leanArts\n" for i in range(2000)))
        run("lakecheck", self.p("l2"), "3", self.p("e2")); self.assertEqual(run("probegate", self.p("e2"), "1500")[0], 1)

    def test_error_timeout_unconfirmed(self):
        self.w("l", "error: could not load workspace\n"); run("lakecheck", self.p("l"), "1", self.p("e")); self.assertEqual(self.env("e")["probe_state"], "ERROR")
        self.assertEqual(run("probegate", self.p("e"), "1500")[0], 1)
        run("lakecheck", self.p("l"), "124", self.p("e")); self.assertEqual(self.env("e")["probe_state"], "TIMEOUT"); self.assertEqual(run("probegate", self.p("e"), "1500")[0], 0)
        run("lakecheck", self.p("l"), "0", self.p("e")); self.assertEqual(self.env("e")["probe_state"], "UP_TO_DATE_UNCONFIRMED")
        self.assertEqual(run("probegate", self.p("missing.env"), "1500")[0], 1)    # no probe result at all: stop

    def test_exit3_without_recognized_entries_is_unknown_not_zero(self):
        # the defect found in review: exit 3 with an unrecognized format used to count as 0 stale targets and pass the limit
        for txt in ("Some required targets logged failures:\n", "error: something unexpected\nbuild failed\n", "", "Some required targets logged failures:\n* odd format Foo\n"):
            self.w("l", txt); run("lakecheck", self.p("l"), "3", self.p("e")); e = self.env("e")
            self.assertEqual((e["probe_state"], e["probe_ood"], e["probe_guard"]), ("OUT_OF_DATE_UNPARSED", "-1", "ARM"))
            rc, out = run("probegate", self.p("e"), "1500"); self.assertEqual(rc, 0); self.assertIn("UNKNOWN", out); self.assertIn("INCONCLUSIVE", out); self.assertIn("GUARDED", out)
        self.w("l", "All targets up-to-date (5 jobs).\n"); run("lakecheck", self.p("l"), "0", self.p("e")); self.assertEqual(self.env("e")["probe_guard"], "OFF")
        for rc in ("124", "0"):   # timeout / exit 0 without summary: proceed only guarded
            self.w("l", "nothing\n"); run("lakecheck", self.p("l"), rc, self.p("e")); self.assertEqual(self.env("e")["probe_guard"], "ARM"); self.assertIn("GUARDED", run("probegate", self.p("e"), "1500")[1])

    def test_survivors_detects_session_cwd_and_fd_holders(self):
        import time, signal
        d = os.path.join(self.d, "mnt"); os.makedirs(d)
        # (1) a detached process in ANOTHER session holding its cwd inside the mount, (2) one holding an open file there, (3) a build-session member elsewhere
        a = subprocess.Popen(["setsid", "sleep", "60"], cwd=d)
        f = open(os.path.join(d, "x"), "w"); b = subprocess.Popen(["setsid", "sleep", "60"], stdout=f, cwd="/")
        c = subprocess.Popen(["setsid", "bash", "-c", "sleep 60 & wait"], cwd="/"); time.sleep(0.6)
        try:
            sid_c = int(subprocess.check_output(["ps", "-o", "sid=", "-p", str(c.pid)]).split()[0])
            rc, out = run("survivors", str(sid_c), d)
            self.assertEqual(rc, 1)
            self.assertIn("holds-cwd", out); self.assertIn("holds-fd", out); self.assertIn("build-session", out)
            self.assertGreaterEqual(len(out.strip().splitlines()), 4)     # sleep(cwd), sleep(fd), bash, its sleep child
        finally:
            for pr in (a, b, c): pr.kill()
            subprocess.run(["pkill", "-KILL", "-s", str(sid_c)]); f.close()
        time.sleep(0.5)
        for pr in (a, b, c): pr.wait()
        self.assertEqual(run("survivors", str(sid_c), d)[0], 0)           # all gone (zombies are not survivors)

    def test_content_verification_catches_same_size_corruption(self):
        import tarfile, io
        root = os.path.join(self.d, "ws"); os.makedirs(root + "/a/b")
        for n, data in (("a/b/f1.olean", b"olean" + os.urandom(5000)), ("a/f2", b"x" * 100000), ("a/empty", b"")): open(os.path.join(root, n), "wb").write(data)
        os.symlink("f2", root + "/a/ln")
        tarp = os.path.join(self.d, "t.tar"); subprocess.run(["tar", "-cf", tarp, "-C", root, "a"], check=True)
        def hash_archive(path, out): return subprocess.run([sys.executable, os.path.join(H, "l9_cert.py"), "hashtar", out], stdin=open(path, "rb"), capture_output=True).returncode
        self.assertEqual(hash_archive(tarp, self.p("A")), 0); self.assertEqual(run("hashtree", root, self.p("L"), "a")[0], 0)
        self.assertEqual(run("cmphash", self.p("A"), self.p("L"), self.p("R"))[0], 0)
        # same-size, same-magic corruption of the LIVE file after archiving: structure (type, size, magic) is unchanged, content is not
        p = root + "/a/b/f1.olean"; b = bytearray(open(p, "rb").read()); b[3000] ^= 1; open(p, "wb").write(bytes(b))
        self.assertEqual(run("hashtree", root, self.p("L2"), "a")[0], 0)
        rc, out = run("cmphash", self.p("A"), self.p("L2"), self.p("R2")); self.assertEqual(rc, 1); self.assertIn("CONTENT-differs-same-size\ta/b/f1.olean", out)
        # same-size corruption inside the ARCHIVE stream (as a read error or a race could produce) is caught the same way
        raw = bytearray(open(tarp, "rb").read()); i = raw.index(b"x" * 100) + 50; raw[i] = ord("y"); open(self.p("bad.tar"), "wb").write(bytes(raw))
        b[3000] ^= 1; open(p, "wb").write(bytes(b))   # restore live file
        self.assertEqual(hash_archive(self.p("bad.tar"), self.p("A3")), 0); self.assertEqual(run("hashtree", root, self.p("L3"), "a")[0], 0)
        rc, out = run("cmphash", self.p("A3"), self.p("L3"), self.p("R3")); self.assertEqual(rc, 1); self.assertIn("a/f2", out)
        # a missing/extra file is reported too
        os.remove(root + "/a/f2"); run("hashtree", root, self.p("L4"), "a"); self.assertEqual(run("cmphash", self.p("A"), self.p("L4"), self.p("R4"))[0], 1)

    def test_buildstats(self):
        self.w("b", "✔ [1/300] Built RPCert.SinglePrime:leanArts (12s)\n✔ [2/300] Built RamanujanPetersson.A\n✔ [3/300] Unpacked Mathlib.X\n"
                    "✖ [4/300] Building Stacks.Bad\nBuild completed successfully (300 jobs).\n")
        run("buildstats", self.p("b"), self.p("o")); e = self.env("o")
        self.assertEqual(e["lake_jobs_total"], "300"); self.assertEqual(json.loads(e["lake_verbs"]), {"Built": 2, "Unpacked": 1, "Building": 1})
        self.assertEqual(json.loads(e["lake_built_by_root"]), {"RPCert": 1, "RamanujanPetersson": 1}); self.assertEqual(e["lake_failed_lines"], "1"); self.assertEqual(e["lake_completed_line"], "1")

    def test_milestones(self):
        self.w("t", "C00\tPASS\tok\nC14\tFAIL\tx\n"); run("milestones", self.p("t"), self.p("o")); out = open(self.p("o")).read()
        self.assertIn("C00 helpers and self-tests", out); self.assertRegex(out, r"C01 .*NOT REACHED"); self.assertRegex(out, r"C14 .*FAIL")
        self.assertEqual(len(out.strip().splitlines()), 20); self.assertIn("C16 successor checkpoint verified (structure + sha256 of every file)", out)

if __name__ == "__main__": unittest.main(verbosity=1)
