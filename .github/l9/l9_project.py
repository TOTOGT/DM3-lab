#!/usr/bin/env python3
"""L9 projection (arithmetic on measurements). usage: l9_project.py inventory.json measured.env phases.tsv monitor.tsv out.txt
Never substitutes zero for missing data: any missing essential input prints UNKNOWN. An invalid compatibility check prints INVALID and no numbers.
Diagnostic peak storage (what THIS run needed, parts retained) is reported separately from the projected CERTIFICATION peak (parts deleted as read)."""
import json, sys, os
G = 2**30; HEADROOM = 10 * G; SWAP = 4 * G; HIST_BASE = 41.1; HIST_DISK = 145.0

def load_env(p):
    d = {}
    if os.path.exists(p):
        for l in open(p):
            if "=" in l:
                k, v = l.strip().split("=", 1); d[k] = v
    return d

def peaks(phases, monitor):
    P = [l.rstrip("\n").split("\t") for l in open(phases)] if os.path.exists(phases) else []
    M = []
    if os.path.exists(monitor):
        for l in open(monitor):
            p = l.rstrip("\n").split("\t")
            if len(p) >= 7:
                try: M.append([int(x) for x in p[:7]])
                except ValueError: pass
    out = {}
    for i, (t0, name) in enumerate((int(x[0]), x[1]) for x in P if len(x) >= 2 and x[0].isdigit()):
        t1 = int(P[i + 1][0]) if i + 1 < len(P) and P[i + 1][0].isdigit() else (M[-1][0] if M else t0)
        rows = [m for m in M if t0 <= m[0] <= t1]
        if rows: out[name] = {"max_root_used": max(r[1] for r in rows), "min_root_avail": min(r[2] for r in rows), "max_image_alloc": max(r[3] for r in rows), "max_mem_used_MB": max(r[4] for r in rows)}
    return out

def main(inv_p, env_p, ph_p, mon_p, out_p):
    o = open(out_p, "w"); P = lambda *a: print(*a, file=o)
    e = load_env(env_p); inv = json.load(open(inv_p)) if os.path.exists(inv_p) else None
    def num(k):
        try: return float(e[k])
        except (KeyError, ValueError): return None
    P("DIAGNOSTIC PEAKS OBSERVED IN THIS RUN (retained archive parts, diagnostic extras included; root disk bytes):")
    for n, v in peaks(ph_p, mon_p).items(): P(f"  phase {n:<10} max root used {v['max_root_used']/G:7.1f} GiB  min avail {v['min_root_avail']/G:7.1f} GiB  max image allocation {v['max_image_alloc']/G:7.1f} GiB  max mem used {v['max_mem_used_MB']} MB")
    cap = num("usable_bytes"); base = num("base_used_bytes")
    P(f"\nMEASURED THIS RUN: usable root capacity {cap/G:.1f} GiB" if cap else "\nMEASURED THIS RUN: usable root capacity UNKNOWN", f"| base consumption {base/G:.1f} GiB" if base else "| base consumption UNKNOWN",
      f"(historical figures for comparison only: base {HIST_BASE} GiB, disk {HIST_DISK} GiB)")
    if e.get("compat_ok") != "1" or e.get("sources_ok") != "1":
        P("\nPROJECTION INVALID: compatibility / source-fetch check failed or did not run (compat_ok=%s, sources_ok=%s). The remaining-module count and forecast are not valid." % (e.get("compat_ok"), e.get("sources_ok")))
        o.close(); print(open(out_p).read()); return 0
    need = {"usable_bytes": cap, "base_used_bytes": base, "logical": inv and inv.get("logical_bytes"), "vol_physical": num("vol_physical_bytes"), "vol_logical": num("vol_logical_bytes"),
            "archive_bytes": num("archive_bytes")}
    miss = [k for k, v in need.items() if not v]
    if miss or inv is None:
        P("\nPROJECTION UNKNOWN: missing measurements:", miss or "inventory"); o.close(); print(open(out_p).read()); return 0
    state_now = inv["logical_bytes"]; vr = need["vol_physical"] / need["vol_logical"]
    ar0 = need["archive_bytes"] / state_now                                   # complete downloaded artifact / restored logical state
    sim_ok = e.get("sim_ok") == "1" and bool(num("sim_archive_bytes")) and bool(num("sim_logical_bytes"))
    ar = num("sim_archive_bytes") / num("sim_logical_bytes") if sim_ok else None   # a partial archive from a failed save simulation is NEVER used
    qual = []
    if e.get("integrity_ok") != "1": qual.append("restored state NOT verified (M10/M11/M12 did not all pass): footprint and ratios come from an unverified or incomplete state")
    if (inv.get("unresolved") or 0) > 0 or (inv.get("parser_disagreements") or 0) > 0 or (inv.get("built_not_in_closure") or 0) > 0:
        qual.append(f"dependency closure incomplete or inconsistent (unresolved {inv.get('unresolved')}, parser disagreements {inv.get('parser_disagreements')}, built-not-in-closure {inv.get('built_not_in_closure')}): remaining-module count may be too low")
    if e.get("digest_verified") != "1": qual.append("artifact digest unavailable or not verified")
    P(f"\nstate restored {state_now/G:.1f} GiB logical; compressed-volume physical/logical {vr:.4f} (1/{1/vr:.2f}); original artifact archive/logical {ar0:.4f} (1/{1/ar0:.2f})")
    P("checkpoint-save simulation archive/logical: " + (f"{ar:.4f} (1/{1/ar:.2f}), simulation COMPLETED" if sim_ok else "UNKNOWN (the save simulation did not complete, M15 not PASS; any partial archive size is discarded)"))
    P(f"estimate label: {inv.get('label')}; remaining modules (estimate) by package: {inv['remaining']}")
    P("QUALIFICATIONS: " + ("; ".join(qual) if qual else "none") + "\n")
    P("Scenarios are EXTRAPOLATIONS from completed-module sizes (median / mean / 90th percentile); none is an upper bound.")
    P("Restore peak = base + max(zip + parts before extraction = 2 x archive, restored state + one 1.5 GiB part still unread); the state grows while parts are deleted as read (linear, so the maximum is at an endpoint). Evaluated at the END-state checkpoint (largest restore).")
    P(f"{'scenario':<14}{'end GiB':>9}{'restore plain':>15}{'restore compr':>15}{'PLAIN build':>13}{'PLAIN save':>12}{'COMPR build':>13}{'COMPR save':>12}  headroom {HEADROOM/G:.0f} GiB; peak+headroom must be STRICTLY below {cap/G:.1f} GiB")
    PART = 1.5 * G
    for name, key in (("median-size", "p50"), ("mean-size", "mean"), ("P90-size", "p90")):
        add = 0; unknown = []
        for pk, n in inv["remaining"].items():
            if n and pk not in inv["stats"]: unknown.append(pk)
            elif n: add += n * inv["stats"][pk][key]
        if unknown: P(f"{name:<14}UNKNOWN: no completed-module statistics for package(s) with remaining modules: {unknown}"); continue
        mx = max([s["max"] for s in inv["stats"].values()] or [0]); trans = 2 * mx
        end = state_now + add; vol = end * vr; A = end * ar0
        rp = base + max(2 * A, end + PART); rc = base + max(2 * A, vol + PART)
        pb = base + end + SWAP + trans; cb = base + vol + SWAP + trans
        if ar is None:
            P(f"{name:<14}{end/G:>9.1f}{rp/G:>15.1f}{rc/G:>15.1f}{pb/G:>13.1f}{'UNKNOWN':>12}{cb/G:>13.1f}{'UNKNOWN':>12}  verdict UNKNOWN (save peak needs a completed save simulation)"); continue
        ps = pb + end * ar; cs = cb + end * ar
        def fit(x): return x + HEADROOM < cap
        def verdict(peaks):
            ok = all(fit(x) for x in peaks)
            return ("CONDITIONAL " if qual else "") + ("fits" if ok else "NO")
        P(f"{name:<14}{end/G:>9.1f}{rp/G:>15.1f}{rc/G:>15.1f}{pb/G:>13.1f}{ps/G:>12.1f}{cb/G:>13.1f}{cs/G:>12.1f}  plain {verdict([rp, pb, ps])}; compressed {verdict([rc, cb, cs])}")
    P("\nNOT modelled: upload-artifact staging, Lake transient files beyond the max-module allowance, page-cache effects on loop I/O, placing Lake build directories on the volume (untested), Lake freshness (artifact-presence estimate only).")
    o.close(); print(open(out_p).read()); return 0

if __name__ == "__main__": sys.exit(main(*sys.argv[1:6]))
