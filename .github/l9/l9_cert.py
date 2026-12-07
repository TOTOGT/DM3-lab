#!/usr/bin/env python3
"""L9 btrfs certification-recovery helpers. Parse-only: reads logs, writes only the report paths it is given. Never touches build trees.
  lakecheck  <log> <rc> <out.env>   classify a `lake build --no-build` run (the REUSE PROBE) from Lake's own exit code and output
  probegate  <probe.env> <max_ood>  exit 0 = proceed to the real build, 1 = stop before any compile time is spent
  survivors  <sid> <path>...        list live processes of the build session / holding cwd, exe or fds under the given paths / named lean|lake; rc 1 if any
  hashtar    <out.jsonl>            stdin = tar stream: sha256 of every regular file (streamed, nothing extracted)
  hashtree   <root> <out.jsonl> <rel>...  sha256 of every regular file under the given workspace-relative paths (the live tree)
  cmphash    <archive.jsonl> <live.jsonl> <report>  byte-for-byte comparison of the two hash lists; rc 1 on any difference
  buildstats <log> <out.env>        per-verb / per-package counts of Lake's own progress lines in a real build log
  milestones <tsv> <out>            per-milestone PASS/FAIL/PARTIAL/NOT REACHED table (stage c1 ids)
Lake 4.35.0 facts these rely on (read from src/lake/Lake/Build/Run.lean and Job/Basic.lean at tag v4.35.0, NOT executed here):
  - `--no-build` exits with code 3 when any target needs rebuilding, 0 when all are up to date, and prints
    "All targets up-to-date (N jobs)." on success or "Some required targets logged failures:" followed by "- <caption>" lines;
  - non-ANSI progress lines look like "<icon> [k/N] <Verb> <caption>", Verb in {Built, Building, Unpacked, Fetched, Replayed, Reused, Ran};
    without --verbose only jobs whose action is at least `unpack` (Unpacked, Fetched, Built) or that logged output are printed.
"""
import os, re, sys, json, collections

PROG = re.compile(r"^\S+ \[(\d+)/(\d+)\](?: \(Optional\))? (Built|Building|Unpacked|Unpacking|Fetched|Fetching|Replayed|Replaying|Reused|Reusing|Ran|Running|Canceled) (.*?)(?: \([0-9.]+m?s\))?$")
UTD = re.compile(r"All targets up-to-date \((\d+) jobs?\)")
OK_BUILD = re.compile(r"Build completed successfully \((\d+) jobs?\)")

def root_of(caption):
    return re.split(r"[.:/ ]", caption.strip(), 1)[0] or "?"

def read(p):
    try: return open(p, errors="replace").read().splitlines()
    except OSError: return []

def cmd_lakecheck(a):
    rc = int(a.rc); lines = read(a.log)
    jobs = 0; ood = []; in_fail = False
    for ln in lines:
        m = UTD.search(ln)
        if m: jobs = max(jobs, int(m.group(1)))
        m = PROG.match(ln)
        if m: jobs = max(jobs, int(m.group(2)))
        if ln.startswith("Some required targets logged failures:"): in_fail = True; continue
        if in_fail:
            if ln.startswith("- "): ood.append(ln[2:].strip())
            elif ln.strip(): in_fail = False
    by = collections.Counter(root_of(c) for c in ood)
    if rc == 0 and any(UTD.search(l) for l in lines): state = "UP_TO_DATE"
    elif rc == 0: state = "UP_TO_DATE_UNCONFIRMED"      # exit 0 but Lake's summary line was not found: reported, not trusted as a pass of the text check
    elif rc == 3 and ood: state = "OUT_OF_DATE_LISTED"   # Lake says something is stale AND the failure list was recognized: a stale-TARGET count exists
    elif rc == 3: state = "OUT_OF_DATE_UNPARSED"         # Lake says something is stale but no failure-list entry was recognized: the count is UNKNOWN, not zero
    elif rc in (124, 137): state = "TIMEOUT"
    else: state = "ERROR"
    guard = "OFF" if state == "UP_TO_DATE" else "ARM"    # every proceed other than a confirmed up-to-date state runs the early rebuild guard
    with open(a.out, "w") as o:
        print(f"probe_state={state}", file=o); print(f"probe_rc={rc}", file=o); print(f"probe_jobs={jobs}", file=o)
        print(f"probe_ood={len(ood) if state in ('OUT_OF_DATE_LISTED', 'UP_TO_DATE') else -1}", file=o); print(f"probe_guard={guard}", file=o); print("probe_ood_by_root=" + json.dumps(dict(by), sort_keys=True), file=o)
        print("probe_ood_sample=" + json.dumps(ood[:12]), file=o)
    print(open(a.out).read(), end="")
    return 0

def load_env(p):
    d = {}
    for ln in read(p):
        if "=" in ln: k, v = ln.split("=", 1); d[k] = v
    return d

def cmd_probegate(a):
    """exit 0 = proceed to the bounded build, 1 = stop. First output line is the verdict text; the word GUARDED means the early rebuild guard must be armed.
    A listed count is the number of targets in Lake's failure list for a --no-build run. It is NOT shown to be the complete stale closure (a failed target's dependents
    may not be listed), so it can only STOP a run (too many listed), never establish reuse by itself."""
    e = load_env(a.env); st = e.get("probe_state", "MISSING"); n = int(e.get("probe_ood", "-1") or -1); mx = int(a.max)
    if st == "UP_TO_DATE": print("PROBE: every target is up to date according to Lake itself; the real build will confirm and run the axiom gate"); return 0
    if st == "OUT_OF_DATE_LISTED" and n > mx: print(f"PROBE STOP: Lake lists {n} out-of-date targets, above the limit {mx} (the list may be incomplete, so the true figure is at least this): reuse of the restored state is NOT established; no compile time is spent"); return 1
    if st == "OUT_OF_DATE_LISTED": print(f"PROBE GUARDED: Lake lists {n} out-of-date target(s) (limit {mx}); this is the reported failure list, not a proven count of the stale closure: proceeding only with the early rebuild guard armed"); return 0
    if st == "OUT_OF_DATE_UNPARSED": print("PROBE INCONCLUSIVE GUARDED: Lake exited 3 (something is stale) but no failure-list entry was recognized, so the number of stale targets is UNKNOWN: proceeding only with the early rebuild guard armed"); return 0
    if st == "TIMEOUT": print("PROBE INCONCLUSIVE GUARDED (timeout): reuse is not established; proceeding only with the early rebuild guard armed (the real build repeats the same freshness checks)"); return 0
    if st == "UP_TO_DATE_UNCONFIRMED": print("PROBE INCONCLUSIVE GUARDED: exit 0 without Lake's summary line; proceeding only with the early rebuild guard armed"); return 0
    print(f"PROBE STOP: state {st} (workspace could not be checked)"); return 1

def cmd_buildstats(a):
    lines = read(a.log); verbs = collections.Counter(); per = collections.defaultdict(collections.Counter); tot = 0; last = 0; failed = []
    for ln in lines:
        m = PROG.match(ln)
        if not m: continue
        tot = max(tot, int(m.group(2))); last = max(last, int(m.group(1))); verb, cap = m.group(3), m.group(4)
        verbs[verb] += 1; per[root_of(cap)][verb] += 1
        if verb in ("Building", "Unpacking", "Fetching", "Running", "Replaying", "Reusing"): failed.append(cap)
    done = any(OK_BUILD.search(l) for l in lines)
    with open(a.out, "w") as o:
        print(f"lake_jobs_total={tot}", file=o); print(f"lake_progress_last={last}", file=o)
        print("lake_verbs=" + json.dumps(dict(verbs), sort_keys=True), file=o)
        print("lake_built_by_root=" + json.dumps({k: v.get("Built", 0) for k, v in sorted(per.items()) if v.get("Built", 0)}, sort_keys=True), file=o)
        print(f"lake_failed_lines={len(failed)}", file=o); print(f"lake_completed_line={int(done)}", file=o)
    print(open(a.out).read(), end="")
    return 0

# ---------- process quiescence ----------
def _stat(pid):
    try:
        t = open(f"/proc/{pid}/stat").read(); r = t[t.rindex(")") + 2:].split()
        return r[0], int(r[1]), int(r[3])      # state, ppid, session
    except (OSError, ValueError, IndexError): return None

def _under(p, roots):
    return any(p == r or p.startswith(r.rstrip("/") + "/") for r in roots)

def cmd_survivors(a):
    roots = [os.path.realpath(p) for p in a.paths] + list(a.paths); me = set(); pid = os.getpid()
    while pid > 1:      # never report this process or its ancestors (the step shell, the runner)
        me.add(pid); st = _stat(pid); pid = st[1] if st else 0
    try: sid = int(a.sid)
    except ValueError: sid = -1
    uid = os.getuid(); found = []
    for d in os.listdir("/proc"):
        if not d.isdigit() or int(d) in me: continue
        st = _stat(d)
        if not st or st[0] in ("Z", "X"): continue        # zombies hold nothing and cannot be signalled further
        why = []
        if sid > 0 and st[2] == sid: why.append("build-session")
        try:
            comm = open(f"/proc/{d}/comm").read().strip()
            if comm in ("lean", "lake") and os.stat(f"/proc/{d}").st_uid == uid: why.append("named-" + comm)
        except OSError: pass
        for link in ("cwd", "root", "exe"):
            try:
                if _under(os.readlink(f"/proc/{d}/{link}"), roots): why.append("holds-" + link)
            except OSError: pass
        try:
            for fd in os.listdir(f"/proc/{d}/fd"):
                try:
                    if _under(os.readlink(f"/proc/{d}/fd/{fd}"), roots): why.append("holds-fd"); break
                except OSError: pass
        except OSError: pass
        if why:
            try: cmd = open(f"/proc/{d}/cmdline", "rb").read().replace(b"\0", b" ").decode(errors="replace").strip()[:100]
            except OSError: cmd = "?"
            found.append((int(d), st[0], ",".join(why), cmd))
    for f in sorted(found): print("\t".join(map(str, f)))
    return 1 if found else 0

# ---------- byte-for-byte content verification ----------
import hashlib, tarfile, concurrent.futures
CH = 4 * 1024 * 1024

def _hash_fileobj(f):
    h = hashlib.sha256(); n = 0
    while True:
        b = f.read(CH)
        if not b: break
        h.update(b); n += len(b)
    return h.hexdigest(), n

def cmd_hashtar(a):
    n = 0
    with tarfile.open(fileobj=sys.stdin.buffer, mode="r|") as tf, open(a.out, "w") as o:
        for m in tf:
            name = m.name.lstrip("./") if m.name.startswith("./") else m.name
            if m.isreg():
                f = tf.extractfile(m); hx, sz = _hash_fileobj(f)
                if sz != m.size: print(f"short read {name}: {sz} != {m.size}", file=sys.stderr); return 1
                print(json.dumps({"p": name, "k": "f", "s": sz, "h": hx}), file=o); n += 1
            elif m.issym(): print(json.dumps({"p": name, "k": "l", "t": m.linkname}), file=o)
            elif m.islnk(): print(json.dumps({"p": name, "k": "h", "t": m.linkname}), file=o)
    print(f"hashtar: {n} regular files hashed"); return 0

def cmd_hashtree(a):
    files = []; out = []
    for rel in a.rels:
        base = os.path.join(a.root, rel)
        for dp, dn, fn in os.walk(base, followlinks=False):
            for x in fn:
                full = os.path.join(dp, x); r = os.path.relpath(full, a.root)
                if os.path.islink(full): out.append({"p": r, "k": "l", "t": os.readlink(full)})
                elif os.path.isfile(full): files.append((r, full))
    def one(t):
        with open(t[1], "rb") as f: hx, sz = _hash_fileobj(f)
        return {"p": t[0], "k": "f", "s": sz, "h": hx}
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
        res = list(ex.map(one, files))
    with open(a.out, "w") as o:
        for r in res + out: print(json.dumps(r), file=o)
    print(f"hashtree: {len(res)} regular files hashed"); return 0

def _load(p):
    d = {}
    for ln in read(p):
        if ln.strip(): j = json.loads(ln); d[j["p"]] = j
    return d

def cmd_cmphash(a):
    A = _load(a.archive); L = _load(a.live); bad = []; nf = 0; nb = 0
    def real(j):
        seen = 0
        while j and j["k"] == "h" and seen < 8: j = A.get(j["t"]); seen += 1
        return j
    for p in sorted(set(A) | set(L)):
        x, y = real(A.get(p)) if p in A else None, L.get(p)
        if p not in A: bad.append(("only-live", p)); continue
        if p not in L: bad.append(("only-archive", p)); continue
        if x is None: bad.append(("dangling-hardlink", p)); continue
        if x["k"] != y["k"]: bad.append(("type", p)); continue
        if x["k"] == "l":
            if x["t"] != y["t"]: bad.append(("link-target", p))
        elif x["s"] != y["s"]: bad.append(("size", p))
        elif x["h"] != y["h"]: bad.append(("CONTENT-differs-same-size" , p))
        else: nf += 1; nb += x["s"]
    with open(a.report, "w") as o:
        print(f"files identical by sha256: {nf} ({nb} bytes); differences: {len(bad)}", file=o)
        for k, p in bad[:50]: print(f"{k}\t{p}", file=o)
    print(open(a.report).read(), end="")
    return 1 if bad else 0

IDS = ["C00 helpers and self-tests", "C01 monitor and watchdog", "C02 btrfs and tools", "C03 compatibility key", "C04 volume sparse + compression active",
       "C05 Lake layout self-test (real pinned Lake, bind mount)", "C06 checkpoint download + digest", "C07 zip CRC", "C08 compatibility gate (key, pins, manifest, revisions)",
       "C09 extraction onto compressed volume", "C10 integrity (zstd frames, structure, olean magic)", "C11 bind mounts at the Lake paths", "C12 reuse probe (lake build --no-build)",
       "C13 hygiene", "C14 bounded build", "C15 checkpoint save", "C16 successor checkpoint verified (structure + sha256 of every file)", "C17 SAVE RECORDED before any cleanup", "C18 successor checkpoint uploaded",
       "C19 axiom gate"]

def cmd_milestones(a):
    last = {}
    for ln in read(a.tsv):
        p = ln.split("\t")
        if len(p) >= 2: last[p[0]] = (p[1], p[2] if len(p) > 2 else "")
    with open(a.out, "w") as o:
        for i in IDS:
            s, d = last.get(i.split()[0], ("NOT REACHED", "")); print(f"{i:<66} {s:<12} {d}", file=o)
    print(open(a.out).read(), end="")
    return 0

if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser(); sp = ap.add_subparsers(dest="c", required=True)
    s = sp.add_parser("lakecheck"); s.add_argument("log"); s.add_argument("rc"); s.add_argument("out"); s.set_defaults(fn=cmd_lakecheck)
    s = sp.add_parser("probegate"); s.add_argument("env"); s.add_argument("max"); s.set_defaults(fn=cmd_probegate)
    s = sp.add_parser("buildstats"); s.add_argument("log"); s.add_argument("out"); s.set_defaults(fn=cmd_buildstats)
    s = sp.add_parser("survivors"); s.add_argument("sid"); s.add_argument("paths", nargs="*"); s.set_defaults(fn=cmd_survivors)
    s = sp.add_parser("hashtar"); s.add_argument("out"); s.set_defaults(fn=cmd_hashtar)
    s = sp.add_parser("hashtree"); s.add_argument("root"); s.add_argument("out"); s.add_argument("rels", nargs="+"); s.set_defaults(fn=cmd_hashtree)
    s = sp.add_parser("cmphash"); s.add_argument("archive"); s.add_argument("live"); s.add_argument("report"); s.set_defaults(fn=cmd_cmphash)
    s = sp.add_parser("milestones"); s.add_argument("tsv"); s.add_argument("out"); s.set_defaults(fn=cmd_milestones)
    a = ap.parse_args(); sys.exit(a.fn(a))
