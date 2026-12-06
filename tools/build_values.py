#!/usr/bin/env python3
"""build_values.py: regenerate data/values.csv from the source table and the production run logs.

Inputs
  --sources FILE   the working table with columns n,m,F,method,verified_by (verified_by: '+'-joined check tags;
                   UNVERIFIED or SAME-PROGRAM mark values with a single independent source)
  --logs DIR       per-m run-log summaries (default: data/logs). Recognised result lines:
                     m=M F=... [nodes=... t=...s]          (sgg, rfg, zsg in the release format)
                     m=M F=... src=MD5 bin=MD5             (production footer: source and binary md5)
                     START ... m=M ... md5=MD5 ...         (rfg production header: binary md5)
                     P<TAB>P-1<TAB>F<TAB>canon<TAB>nodes<TAB>s<TAB>ratio ...   (rfg production result, tab format)
  --gpu-tsv FILE   zsg production table (m n F canon nodes s rule src12 bin12); adds rows for m that only it has
                   and writes data/logs/<m>.txt summaries for them
  --out FILE       default data/values.csv
Output columns: n, m, a (= A002956(m) = F + 1), F, method, binary_md5, status (verified | single-source), notes.
A value that two inputs give differently is an error (exit 1); nothing is written then.
"""
import argparse, csv, glob, os, re, sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")

def read_logs(d):
    out = {}   # m -> dict(F, method, bin, src, file)
    for path in sorted(glob.glob(os.path.join(d, "*.txt"))):
        name = os.path.basename(path)
        if not re.match(r"^\d+\.txt$|^rfg_\d+\.txt$", name): continue
        info = {"file": os.path.relpath(path, ROOT)}
        kind = "rfg" if name.startswith("rfg_") else None
        for line in open(path):
            mt = re.match(r"^m=(\d+) F=(\d+)\b(.*)", line)
            if mt:
                m, F, rest = int(mt.group(1)), int(mt.group(2)), mt.group(3)
                info.setdefault("m", m); info.setdefault("F", F)
                if info["m"] != m or info["F"] != F: sys.exit(f"{path}: two different results")
                for k in ("src", "bin"):
                    km = re.search(rf"\b{k}=([0-9a-f]+)", rest)
                    if km: info[k] = km.group(1)
                if "rule=peak-ratio" in rest: kind = "rfg"
                continue
            mt = re.match(r"^START .*\bm=(\d+)\b.*\bmd5=([0-9a-f]+)", line)
            if mt: info["bin"] = mt.group(2); kind = "rfg"; continue
            mt = re.match(r"^(\d+)\t(\d+)\t(\d+)\t(\d+)\t(\d+)\t[\d.]+\tratio", line)
            if mt and int(mt.group(2)) == int(mt.group(1)) - 1:
                m, F = int(mt.group(1)), int(mt.group(3))
                info.setdefault("m", m); info.setdefault("F", F)
                if info["m"] != m or info["F"] != F: sys.exit(f"{path}: two different results")
        if "m" not in info: continue
        if kind == "rfg": info["method"] = "peak-ratio(rfg GPU)"
        elif "src" in info: info["method"] = "subgroup-memo(sgg GPU)"
        else: info["method"] = "unknown"
        if info["m"] in out and out[info["m"]]["F"] != info["F"]: sys.exit(f"m={info['m']}: logs disagree")
        out[info["m"]] = info
    return out

def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--sources", required=True)
    ap.add_argument("--logs", default=os.path.join(ROOT, "data", "logs"))
    ap.add_argument("--gpu-tsv")
    ap.add_argument("--out", default=os.path.join(ROOT, "data", "values.csv"))
    a = ap.parse_args()
    rows = {}
    for r in csv.DictReader(open(a.sources)):
        m, F = int(r["m"]), int(r["F"])
        assert int(r["n"]) == m - 1 and F > 0, r
        vb = r.get("verified_by", "")
        single = "UNVERIFIED" in vb or "SAME-PROGRAM" in vb
        rows[m] = dict(F=F, method=r["method"], bin="", status="single-source" if single else "verified",
                       notes=f"checks: {vb}")
    tsv = {}
    if a.gpu_tsv:
        for line in open(a.gpu_tsv):
            f = line.rstrip("\n").split("\t")
            if len(f) < 9 or not f[0].isdigit(): continue
            tsv[int(f[0])] = dict(F=int(f[2]), nodes=f[4], secs=f[5], rule=f[6], src=f[7], bin=f[8])
    for m, t in tsv.items():
        if m in rows:
            if rows[m]["F"] != t["F"] and t["rule"] == "ratio": sys.exit(f"m={m}: gpu tsv F={t['F']} != sources F={rows[m]['F']}")
            if "zsg" in rows[m]["method"] and not rows[m]["bin"]: rows[m]["bin"] = t["bin"]
        elif t["rule"] == "ratio":
            ver = {"8ca4999ed0c2": "zsg_v4", "2e5ba83cd762": "zsg_v3", "660aa30e7b09": "zsg_v2"}.get(t["src"], "zsg")
            rows[m] = dict(F=t["F"], method=f"C2-ratio({ver} GPU)", bin=t["bin"], status="single-source",
                           notes=f"src={t['src']}; log data/logs/{m}.txt")
            os.makedirs(os.path.join(ROOT, "data", "logs"), exist_ok=True)
            with open(os.path.join(ROOT, "data", "logs", f"{m}.txt"), "w") as fh:
                fh.write(f"# zsg ratio rule, production table row (src md5 prefix {t['src']}, bin md5 prefix {t['bin']})\n")
                fh.write(f"m={m} F={t['F']} nodes={t['nodes']} t={t['secs']}s rule=ratio src={t['src']} bin={t['bin']}\n")
    for m, info in read_logs(a.logs).items():
        if m in rows:
            if rows[m]["F"] != info["F"]: sys.exit(f"m={m}: log {info['file']} F={info['F']} != {rows[m]['F']}")
            if not rows[m]["bin"] and info.get("bin"): rows[m]["bin"] = info["bin"]
            if info["file"] not in rows[m]["notes"]: rows[m]["notes"] += f"; log {info['file']}"
        else:
            notes = (f"src={info['src']}; " if "src" in info else "") + f"log {info['file']}"
            rows[m] = dict(F=info["F"], method=info["method"], bin=info.get("bin", ""), status="single-source", notes=notes)
    tmp = a.out + ".tmp"
    with open(tmp, "w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(["n", "m", "a", "F", "method", "binary_md5", "status", "notes"])
        for m in sorted(rows):
            r = rows[m]
            w.writerow([m - 1, m, r["F"] + 1, r["F"], r["method"], r["bin"], r["status"], r["notes"]])
    os.replace(tmp, a.out)
    missing = [m for m in range(2, 202) if m not in rows]
    print(f"wrote {os.path.relpath(a.out)}: {len(rows)} rows; missing m: {missing if missing else 'none'}")

if __name__ == "__main__":
    main()
