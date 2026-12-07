#!/usr/bin/env python3
"""L9 diagnostic helper. MEASUREMENT ONLY: reads files; writes only the report paths it is given; never deletes or modifies anything else.
  digest    <zip> <artifact-api.json>      exit 0 match | 3 MISMATCH | 4 digest unavailable (integrity UNVERIFIED)
  frame     <first archive part>           zstd frame header: content-checksum flag
  tarmeta   <out.jsonl>                    stdin tar stream -> structured entry list (streaming, no extraction); exit 1 if zero entries / tar error
  verify    <meta.jsonl> <root> <out>      strict comparison of archive entries (type, size, link target, extras) with the extracted tree
  inventory --src RP --build ROOT --out P  import closure, build records, by-extension inventory, per-module footprint (artifact-presence ESTIMATE)
  milestones <tsv> <out>                   per-milestone PASS/FAIL/PARTIAL/NOT REACHED table
"""
import os, re, sys, json, math, stat, hashlib, argparse, collections, tarfile

def cmd_digest(a):
    h = hashlib.sha256()
    with open(a.zip, "rb") as f:
        for b in iter(lambda: f.read(1 << 22), b""): h.update(b)
    got = "sha256:" + h.hexdigest()
    meta = json.load(open(a.api)); rep = meta.get("digest") or ""
    print(f"zip bytes {os.path.getsize(a.zip)}; API size_in_bytes {meta.get('size_in_bytes')}; recomputed {got}; reported {rep or 'NONE'}")
    if not rep.startswith("sha256:"): print("DIGEST UNAVAILABLE: integrity UNVERIFIED by digest"); return 4
    if rep != got: print("DIGEST MISMATCH: stop. (Either transfer corruption or the /zip endpoint does not serve the digested bytes; not distinguishable here.)"); return 3
    print("DIGEST MATCH (detects transfer corruption only; both values originate at GitHub)"); return 0

def cmd_frame(a):
    h = open(a.part, "rb").read(32); magic = h[:4] == bytes([0x28, 0xB5, 0x2F, 0xFD]); fhd = h[4] if len(h) > 4 else 0
    print(f"zstd magic: {magic}; frame header descriptor 0x{fhd:02x}; content checksum flag: {bool(fhd & 0x04)}")
    return 0 if magic else 1

def cmd_tarmeta(a):
    n = 0
    try:
        with open(a.out, "w") as o, tarfile.open(fileobj=sys.stdin.buffer, mode="r|") as t:
            for m in t:
                o.write(json.dumps({"n": m.name, "t": m.type.decode() if isinstance(m.type, bytes) else str(m.type), "s": m.size, "l": m.linkname}) + "\n"); n += 1
    except Exception as e:
        print("TAR METADATA ERROR:", repr(e)); return 2
    print("tar entries", n)
    return 0 if n > 0 else 1

def norm(p): return p[2:] if p.startswith("./") else p.rstrip("/")
def cmd_verify(a):
    fails = []; ent = []
    for line in open(a.meta):
        line = line.strip()
        if not line: continue
        try: ent.append(json.loads(line))
        except Exception as e: fails.append(("unparseable metadata line", line[:80]))
    cnt = collections.Counter(); names = {}
    for e in ent: names[norm(e["n"])] = e
    dup = len(ent) - len(names)
    reg = [e for e in names.values() if e["t"] in ("0", "\x00")]; dirs = [e for e in names.values() if e["t"] == "5"]
    if not ent: fails.append(("no archive entries parsed", ""))
    if ent and not reg: fails.append(("archive lists no regular files", ""))
    for n, e in names.items():
        fp = os.path.join(a.root, n); t = e["t"]; cnt[t] += 1
        try: st = os.lstat(fp)
        except OSError: fails.append(("missing", n)); continue
        if t in ("0", "\x00"):
            if not stat.S_ISREG(st.st_mode): fails.append(("wrong type (expected regular file)", n))
            elif st.st_size != e["s"]: fails.append(("size", f"{n} listed {e['s']} found {st.st_size}"))
        elif t == "5":
            if not stat.S_ISDIR(st.st_mode): fails.append(("wrong type (expected directory)", n))
        elif t == "2":
            if not stat.S_ISLNK(st.st_mode) or os.readlink(fp) != e["l"]: fails.append(("symlink mismatch", n))
        elif t == "1":
            tgt = os.path.join(a.root, norm(e["l"]))
            if norm(e["l"]) not in names or not os.path.exists(tgt) or not os.path.samefile(fp, tgt): fails.append(("hardlink target mismatch", n))
        else: fails.append(("unexpected entry type " + repr(t), n))
    extra = []
    for d in dirs:
        base = os.path.join(a.root, norm(d["n"]))
        try:
            for ch in os.scandir(base):
                rel = os.path.relpath(ch.path, a.root)
                if rel not in names: extra.append(rel)
        except OSError: pass
    for x in extra[:50]: fails.append(("unexpected extra entry", x))
    bad = tot = 0
    for e in reg:
        if e["n"].endswith(".olean"):
            tot += 1
            try:
                with open(os.path.join(a.root, norm(e["n"])), "rb") as fh:
                    if fh.read(5) != b"olean": bad += 1; fails.append(("olean bad magic", e["n"]))
            except OSError: pass
    if tot == 0: fails.append((".olean files in archive: 0 (expected > 0)", ""))
    o = open(a.out, "w")
    print(f"entries {len(ent)} (unique {len(names)}, duplicate names {dup}); types {dict(cnt)}; regular {len(reg)}; listed regular bytes {sum(e['s'] for e in reg)}; extras {len(extra)}; .olean {tot} bad {bad}", file=o)
    for f in fails[:60]: print("  FAIL", f, file=o)
    ok = not fails
    print("STRUCTURAL CHECK:", "PASS" if ok else f"FAIL ({len(fails)} problems)", file=o); o.close(); print(open(a.out).read())
    return 0 if ok else 1

def cmd_inventory(a):
    rp = os.path.abspath(a.src); B = os.path.abspath(a.build); P = rp + "/.lake/packages"
    SRC = {"RPCert": rp, "Mathlib": P+"/mathlib", "Batteries": P+"/batteries", "Aesop": P+"/aesop", "Qq": P+"/Qq", "Plausible": P+"/plausible",
           "ProofWidgets": P+"/proofwidgets", "ImportGraph": P+"/importGraph", "LeanSearchClient": P+"/LeanSearchClient", "Stacks": P+"/Stacks",
           "StacksCore": P+"/Stacks", "StacksFrontier": P+"/Stacks", "RamanujanPetersson": P+"/RamanujanPetersson", "TauCeti": P+"/RamanujanPetersson",
           "Solution": P+"/RamanujanPetersson", "Challenge": P+"/RamanujanPetersson"}
    BUILD = {"RPCert": B+"/.lake/build"}
    for t, d in (("Stacks","Stacks"),("StacksCore","Stacks"),("StacksFrontier","Stacks"),("RamanujanPetersson","RamanujanPetersson"),
                 ("TauCeti","RamanujanPetersson"),("Solution","RamanujanPetersson"),("Challenge","RamanujanPetersson")):
        BUILD[t] = f"{B}/.lake/packages/{d}/.lake/build"
    TOOL = {"Init", "Std", "Lean", "Lake"}
    txt = open(a.out + ".txt", "w")
    def w(*x): print(*x, file=txt)
    def spath(m):
        t = m.split(".")[0]
        if t not in SRC: return None
        p = os.path.join(SRC[t], *m.split(".")) + ".lean"
        return p if os.path.exists(p) else None
    def imports(p):
        s = re.sub(r"/-.*?-/", "", open(p, errors="ignore").read(), flags=re.S); o = []
        for line in s.splitlines():
            l = line.split("--")[0].strip()
            if not l: continue
            m = re.match(r"(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", l)
            if m: o.append(m.group(1))
            elif l.startswith(("module", "prelude", "public section")): continue
            else: break
        return o
    def imports2(p):  # independent cross-check: any import line anywhere in the file
        s = re.sub(r"/-.*?-/", "", open(p, errors="ignore").read(), flags=re.S)
        return re.findall(r"^\s*(?:public\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)", s, flags=re.M)
    seen = {}; unresolved = collections.Counter(); disagree = []; q = collections.deque(["RPCert.SinglePrime", "RPCert.Axioms"])
    while q:
        m = q.popleft()
        if m in seen: continue
        p = spath(m)
        if not p: unresolved[m] += 1; continue
        seen[m] = p; i1 = imports(p); i2 = imports2(p)
        if set(i1) != set(i2): disagree.append((m, sorted(set(i2) ^ set(i1))[:5]))
        q.extend(i1)
    unres = {m: c for m, c in unresolved.items() if m.split(".")[0] not in TOOL}
    w("== LABEL: artifact-presence-based ESTIMATE (handwritten import parser; no Lake build-record semantics evaluated; freshness vs sources NOT determined)")
    w("== import closure:", len(seen), "modules", dict(collections.Counter(m.split(".")[0] for m in seen)))
    w(f"== UNRESOLVED non-toolchain imports: {len(unres)}", sorted(unres)[:30])
    w(f"== parser cross-check disagreements (header parser vs whole-file scan): {len(disagree)}", disagree[:10])
    def modkey(rel):
        r = rel.split(os.sep)
        if r[0] == "lib": r = r[2:] if len(r) > 2 and r[1] == "lean" else r[1:]
        elif r[0] == "ir": r = r[1:]
        base = r[-1]; stem = base.split(".")[0]
        return ".".join(r[:-1] + [stem]), (base[len(stem)+1:] or "(none)")
    per = collections.defaultdict(lambda: collections.defaultdict(lambda: [0, 0, 0])); trace = {}; ext_tot = {}
    for root in sorted(set(BUILD.values())):
        if not os.path.isdir(root): w("== (absent build dir)", root); continue
        et = collections.defaultdict(lambda: [0, 0, 0, 0]); dirs = collections.Counter(); big = []
        for dp, dn, fn in os.walk(root):
            for f in fn:
                fp = os.path.join(dp, f)
                try: st = os.lstat(fp)
                except OSError: continue
                mk, ext = modkey(os.path.relpath(fp, root)); plain = math.ceil(st.st_size / 4096) * 4096
                e = et[ext]; e[0] += 1; e[1] += st.st_size; e[2] += st.st_blocks * 512; e[3] += plain
                pm = per[(root, mk)][ext]; pm[0] += st.st_size; pm[1] += st.st_blocks * 512; pm[2] += plain
                dirs[os.sep.join(os.path.relpath(dp, root).split(os.sep)[:2])] += st.st_size; big.append((st.st_size, os.path.relpath(fp, root)))
                if ext == "trace":
                    if st.st_size == 0: trace[(root, mk)] = "empty"
                    else:
                        try:
                            c = open(fp, "rb").read(1 << 20)
                            if c.lstrip()[:1] in (b"{", b"["): json.loads(c); trace[(root, mk)] = "ok"
                            else: trace[(root, mk)] = "ok-nonjson"
                        except Exception: trace[(root, mk)] = "unparseable"
        ext_tot[root] = et
        tf, tb, ta, tp = (sum(v[i] for v in et.values()) for i in range(4))
        w(f"== {os.path.relpath(root, B)}: files {tf}; logical {tb} B ({tb/2**30:.2f} GiB); allocated on this fs {ta} B ({ta/2**30:.2f} GiB); plain-4K estimate {tp} B ({tp/2**30:.2f} GiB)")
        w(f"   {'ext':<22}{'files':>9}{'logical':>16}{'allocated(this fs)':>20}{'plain-4K est':>16}")
        for e, v in sorted(et.items(), key=lambda x: -x[1][1])[:25]: w(f"   .{e:<21}{v[0]:>9}{v[1]:>16}{v[2]:>20}{v[3]:>16}")
        w("   largest directories (depth 2, logical):"); [w(f"     {s:>14}  {k}") for k, s in dirs.most_common(8)]
        big.sort(reverse=True); w("   largest files (logical):"); [w(f"     {s:>14}  {r}") for s, r in big[:8]]
    # required-artifact set: baseline + every extension present on >=95% of olean-bearing closure modules in the SAME restored state (data-driven; covers .ir etc. if the toolchain emits them)
    olean_mods = [(BUILD[m.split('.')[0]], m) for m in seen if m.split(".")[0] in BUILD and "olean" in per.get((BUILD[m.split('.')[0]], m), {})]
    frac = collections.Counter()
    for k in olean_mods:
        for e in per[k]: frac[e] += 1
    expected = {"olean", "ilean", "c"} | {e for e, c in frac.items() if olean_mods and c / len(olean_mods) >= 0.95}
    w("== extension coverage among olean-bearing closure modules (n=%d):" % len(olean_mods), {e: round(c / len(olean_mods), 3) for e, c in sorted(frac.items(), key=lambda x: -x[1])[:14]} if olean_mods else "n/a")
    w("== required set used (baseline olean/ilean/c + >=95%-coverage extensions):", sorted(expected))
    status = {}; byp = collections.defaultdict(lambda: collections.Counter())
    for m in seen:
        t = m.split(".")[0]
        if t not in BUILD: byp[t]["cache_package"] += 1; continue
        k = (BUILD[t], m); rec = per.get(k, {})
        if not rec: st = "ABSENT"
        else:
            miss = sorted(e for e in expected if e not in rec)
            if miss: st = "MISSING_OUTPUT"
            elif k not in trace: st = "RECORD_MISSING"
            elif trace[k] in ("empty", "unparseable"): st = "RECORD_INVALID"
            else: st = "COMPLETE_PRESENT"
        status[m] = st; byp[t][st] += 1
    for t, c in sorted(byp.items()): w("  ", t, dict(c))
    rem = {t: sum(v for s, v in c.items() if s not in ("COMPLETE_PRESENT", "cache_package")) for t, c in byp.items() if "cache_package" not in c}
    w(f"== REMAINING (estimate) = modules in checkpointed packages not COMPLETE_PRESENT: {sum(rem.values())} {rem}")
    w("   COMPLETE_PRESENT = every required artifact present + a non-empty parseable .trace. It does NOT prove the record is current for these sources (Lake freshness not evaluated).")
    extra = sorted(k for (root, k) in per if k not in seen and not k.startswith("_"))
    w(f"== modules built but not in the parsed closure: {len(extra)} (a nonzero count suggests the parser missed imports)", extra[:15])
    stats = {}
    for t in BUILD:
        L = []; A = []
        for m, s in status.items():
            if m.split(".")[0] == t and s == "COMPLETE_PRESENT":
                r = per[(BUILD[t], m)]; L.append(sum(v[0] for v in r.values())); A.append(sum(v[1] for v in r.values()))
        if L:
            L.sort(); qf = lambda xs, p: xs[min(len(xs)-1, int(p*len(xs)))]
            stats[t] = {"n": len(L), "mean": sum(L)/len(L), "p50": qf(L, .5), "p90": qf(L, .9), "max": L[-1], "alloc_mean": sum(A)/len(A)}
    w("== per-module logical footprint of COMPLETE_PRESENT modules (bytes)"); [w("  ", t, {k: round(v) for k, v in s.items()}) for t, s in stats.items()]
    logical = sum(sum(v[1] for v in et.values()) for et in ext_tot.values()); alloc = sum(sum(v[2] for v in et.values()) for et in ext_tot.values())
    json.dump({"label": "artifact-presence estimate", "closure": len(seen), "unresolved": len(unres), "parser_disagreements": len(disagree), "built_not_in_closure": len(extra),
               "remaining": rem, "stats": stats, "logical_bytes": logical, "allocated_bytes": alloc, "status_counts": {t: dict(c) for t, c in byp.items()}},
              open(a.out + ".json", "w"), indent=1)
    w("== end (measurement only)"); txt.close(); print(open(a.out + ".txt").read())
    return 0

def cmd_milestones(a):
    ids = ["M01 runner storage before", "M02 existing cleanup", "M03 btrfs available", "M04 base remeasure (elan, lake update, cache get)", "M05 artifact download + digest",
           "M06 zip CRC test", "M07 compatibility (key, pins, manifest, revisions)", "M08 sparse loop volume", "M09 compression active before extraction", "M10 extraction",
           "M11 zstd stream test", "M12 structural verification", "M13 sha256 manifest", "M14 inventory + remaining-module estimate", "M15 checkpoint-save simulation", "M16 projection"]
    last = {}
    if os.path.exists(a.tsv):
        for line in open(a.tsv):
            p = line.rstrip("\n").split("\t")
            if len(p) >= 2: last[p[0]] = (p[1], p[2] if len(p) > 2 else "")
    o = open(a.out, "w")
    for i in ids:
        s, d = last.get(i.split()[0], ("NOT REACHED", "")); print(f"{i:<62} {s:<12} {d}", file=o)
    o.close(); print(open(a.out).read()); return 0

if __name__ == "__main__":
    ap = argparse.ArgumentParser(); sp = ap.add_subparsers(dest="c", required=True)
    s = sp.add_parser("digest"); s.add_argument("zip"); s.add_argument("api"); s.set_defaults(fn=cmd_digest)
    s = sp.add_parser("frame"); s.add_argument("part"); s.set_defaults(fn=cmd_frame)
    s = sp.add_parser("tarmeta"); s.add_argument("out"); s.set_defaults(fn=cmd_tarmeta)
    s = sp.add_parser("verify"); s.add_argument("meta"); s.add_argument("root"); s.add_argument("out"); s.set_defaults(fn=cmd_verify)
    s = sp.add_parser("inventory"); s.add_argument("--src", required=True); s.add_argument("--build", required=True); s.add_argument("--out", required=True); s.set_defaults(fn=cmd_inventory)
    s = sp.add_parser("milestones"); s.add_argument("tsv"); s.add_argument("out"); s.set_defaults(fn=cmd_milestones)
    a = ap.parse_args(); sys.exit(a.fn(a))
