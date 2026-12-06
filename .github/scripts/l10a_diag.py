#!/usr/bin/env python3
"""L10a dependency-aware DIAGNOSTIC build (not a certification).

Classifies every module of the plan as
  PASS     compiled (or restored from the module cache) with no compiler failure,
  FAIL     the module's own compilation failed (primary errors listed),
  BLOCKED  not attempted because an imported module is FAIL or BLOCKED.
A BLOCKED module is never compiled, so it cannot produce misleading downstream errors.
Independent modules (no failed ancestor) are still compiled after a failure.

Reuses agents/build_cached.py unchanged (plan, cache format, compiler call), one module per call.
Certification is NOT decided here: the workflow still runs the unchanged strict build and gate afterwards,
and only when this diagnostic reports every module PASS.
"""
from __future__ import annotations
import argparse, json, os, re, subprocess, sys
from pathlib import Path

ERR = re.compile(r"^(?P<file>\S+\.lean):(?P<line>\d+):(?P<col>\d+): error: (?P<msg>.*)$", re.M)


def run_diag(plan: dict, cache: Path, work: Path, environment: dict, build, compiler=None) -> dict:
    status, roots, rows = {}, {}, []
    for item in plan["modules"]:
        name, deps = item["module"], item["imports"]
        bad = [d for d in deps if status[d] != "PASS"]
        row = {"module": name, "imports": deps}
        if bad:
            status[name] = "BLOCKED"
            roots[name] = sorted({r for d in bad for r in roots[d]})
            row.update(status="BLOCKED", blocked_by=sorted(bad), root_failures=roots[name])
            rows.append(row)
            continue
        sub = {"project": plan["project"], "target": name, "modules": [item]}
        kwargs = {"base_env": environment}
        if compiler is not None:
            kwargs["compiler"] = compiler
        res = build(sub, cache, work, **kwargs)
        if res["ok"]:
            status[name] = "PASS"
            roots[name] = []
            row.update(status="PASS", cache_hit=res["modules"][0]["cache_hit"])
        else:
            status[name] = "FAIL"
            roots[name] = [name]
            out = Path(res["log"])
            text = out.read_text(encoding="utf-8", errors="replace") if out.is_file() else ""
            ms = list(ERR.finditer(text))
            errs = [{"line": int(m["line"]), "col": int(m["col"]), "msg": m["msg"],
                     "context": text[m.start():min(ms[i + 1].start() if i + 1 < len(ms) else len(text), m.start() + 3000)]}
                    for i, m in enumerate(ms)]
            row.update(status="FAIL", exit_code=res["exit_code"], primary_error_count=len(errs),
                       primary_errors=errs[:200], log=str(out))
        rows.append(row)
    counts = {k: sum(1 for r in rows if r["status"] == k) for k in ("PASS", "FAIL", "BLOCKED")}
    return {"diagnostic_only": True, "target": plan["target"], "module_count": len(rows),
            "counts": counts, "all_pass": counts["PASS"] == len(rows) and len(rows) > 0, "modules": rows}


def markdown(rep: dict) -> str:
    c = rep["counts"]
    lines = ["## L10a dependency-aware diagnostic (NOT a certification)",
             "PASS %d / FAIL %d / BLOCKED %d of %d modules" % (c["PASS"], c["FAIL"], c["BLOCKED"], rep["module_count"]), "",
             "| module | status | detail |", "|---|---|---|"]
    for r in rep["modules"]:
        if r["status"] == "PASS":
            d = "cache" if r.get("cache_hit") else "compiled"
        elif r["status"] == "FAIL":
            d = "%d primary errors" % r["primary_error_count"]
        else:
            d = "blocked by " + ", ".join(r["blocked_by"]) + "; root: " + ", ".join(r["root_failures"])
        lines.append("| %s | %s | %s |" % (r["module"], r["status"], d))
    for r in rep["modules"]:
        if r["status"] == "FAIL":
            lines += ["", "### FAIL %s" % r["module"]]
            lines += ["- %d:%d %s" % (e["line"], e["col"], e["msg"]) for e in r["primary_errors"][:40]]
            for e in r["primary_errors"][:3]:
                lines += ["", "```", e.get("context", ""), "```"]
    return "\n".join(lines) + "\n"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--project", type=Path, required=True)
    ap.add_argument("--target", required=True)
    ap.add_argument("--json-out", type=Path, required=True)
    ap.add_argument("--expect-modules", type=int)
    a = ap.parse_args()
    sys.path.insert(0, str(a.project.resolve() / "agents"))
    from build_cached import make_plan, build
    plan = make_plan(a.project, a.target)
    if a.expect_modules is not None and len(plan["modules"]) != a.expect_modules:
        print(json.dumps({"ok": False, "error": "module count %d != %d" % (len(plan["modules"]), a.expect_modules)})); return 1
    project = Path(plan["project"])
    expected = (project / "lean-toolchain").read_text().strip().split(":v")[-1]
    actual = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=project, text=True)
    if f"version {expected}," not in actual:
        print(json.dumps({"ok": False, "error": "compiler/toolchain mismatch"})); return 1
    environment = dict(os.environ)
    environment["LEAN_PATH"] = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=project, text=True).strip()
    cache = (project / ".ci-module-cache").resolve()
    work = (project / ".ci-module-work" / "diag").resolve()
    rep = run_diag(plan, cache, work, environment, build)
    a.json_out.write_text(json.dumps(rep, indent=2))
    md = markdown(rep)
    print(md)
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as f: f.write(md)
    return 0 if rep["all_pass"] and rep["module_count"] == (a.expect_modules or rep["module_count"]) else 1


if __name__ == "__main__":
    raise SystemExit(main())
