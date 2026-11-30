#!/usr/bin/env python3
"""Batch verifier (p3): for each target row `Module decl decl ...` in $TARGETS
  1. builds Module with build_cached.py (dependency-sensitive cache), keeps its compile log;
  2. fails on any compiler error, and on `sorry` / `declaration uses` warnings in the log of each module listed in $NEW_MODULES;
  3. writes a sibling check module AxChk_<Module>.lean (`import Module` + `#print axioms <decl>` lines; never committed, removed afterwards),
     builds it, and gates the exact reports with check_axioms_apos.check_reports (allow-list fixed in that file; this script cannot widen it);
  4. writes out/<Module>.{compile.log,axchk.log,gate.json,status.json,source.sha256} and out/batch-status.json.
Always continues to the next row after a failure; exit code 1 iff any row failed. Source files are never modified."""
import hashlib, json, os, pathlib, re, subprocess, sys
sys.path.insert(0, "agents")
from build_cached import make_plan          # noqa: E402
from check_axioms_apos import check_reports # noqa: E402

OUT = pathlib.Path(os.environ.get("OUT_DIR", "../../out")); OUT.mkdir(parents=True, exist_ok=True)
NEW = set(os.environ.get("NEW_MODULES", "").split())
ED = pathlib.Path("EulerLean/ED")

def build(target):
    r = subprocess.run([sys.executable, "agents/build_cached.py", "--project", ".", "--target", target], capture_output=True, text=True)
    try: rep = json.loads(r.stdout)
    except Exception: rep = {"ok": False, "error": (r.stdout + r.stderr)[-4000:]}
    return r.returncode == 0 and rep.get("ok", False), rep, r.stdout + r.stderr

def read_log(p):
    try: return pathlib.Path(p).read_text(errors="replace")
    except Exception as e: return f"<unreadable log {p}: {e}>"

rows = [l.split() for l in os.environ["TARGETS"].splitlines() if l.strip()]
batch = {"commit": os.environ.get("GITHUB_SHA"), "run_id": os.environ.get("GITHUB_RUN_ID"),
         "lean_toolchain": pathlib.Path("lean-toolchain").read_text().strip(),
         "lake_manifest_sha256": hashlib.sha256(pathlib.Path("lake-manifest.json").read_bytes()).hexdigest(), "targets": {}}
for row in rows:
    mod, decls = row[0], row[1:]; st = {"module": mod, "decls": decls, "verdict": "FAILED", "reasons": []}
    src = ED / f"{mod}.lean"; st["source_sha256"] = hashlib.sha256(src.read_bytes()).hexdigest()
    (OUT / f"{mod}.source.sha256").write_text(f"{st['source_sha256']}  {src.name}\n")
    try:
        ok, rep, raw = build(mod); (OUT / f"{mod}.build-report.json").write_text(raw)
        if not ok: st["reasons"].append("module build failed")
        logtxt = read_log(rep.get("target_log", "")) if ok else read_log(rep.get("log", ""))
        (OUT / f"{mod}.compile.log").write_text(logtxt)
        if ok:
            work = pathlib.Path(rep["target_log"]).parent
            for m in sorted({x["module"] for x in make_plan(pathlib.Path("."), mod)["modules"]} & (NEW | {mod})):
                t = read_log(work / f"{m}.out")
                (OUT / f"{m}.module.log").write_text(t)
                if re.search(r"\bsorry\b|declaration uses|error", t): st["reasons"].append(f"sorry/error text in {m} log")
            chk = f"AxChk_{mod}"; sib = ED / f"{chk}.lean"
            sib.write_text(f"import {mod}\n" + "".join(f"#print axioms {d}\n" for d in decls))
            try:
                ok2, rep2, raw2 = build(chk)
                t2 = read_log(rep2.get("target_log", "")) if ok2 else (read_log(rep2.get("log", "")) if rep2.get("log") else raw2)
                (OUT / f"{mod}.axchk.log").write_text(t2)
                if not ok2: st["reasons"].append("axiom-check module failed to build")
                res = check_reports(t2, decls); (OUT / f"{mod}.gate.json").write_text(json.dumps(res, indent=1))
                if not res["ok"]: st["reasons"].append("axiom gate rejected")
                st["gate"] = res
            finally:
                if sib.exists(): sib.unlink()
    except Exception as e:
        st["reasons"].append(f"exception: {e!r}")
    if not st["reasons"]: st["verdict"] = "VERIFIED"
    (OUT / f"{mod}.status.json").write_text(json.dumps(st, indent=1)); batch["targets"][mod] = {k: st[k] for k in ("verdict", "reasons", "source_sha256")}
(OUT / "batch-status.json").write_text(json.dumps(batch, indent=1)); print(json.dumps(batch, indent=1))
sys.exit(0 if all(t["verdict"] == "VERIFIED" for t in batch["targets"].values()) else 1)
