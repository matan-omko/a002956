#!/usr/bin/env python3
"""Fill the exact-value macros and table of the article and supplement from values.csv.

values.csv (repository: data/values.csv) has the columns n,m,a,F,method,binary_md5,status,notes (or, for the
older working table, n,m,F,method,verified_by), where
m is the group order and F = a(m) - 1 (the singleton zero is excluded). The papers write n
for the group order, so the table below prints m as n and a = F + 1.

Writes values-table.tex into each output directory (default: paper/ and supplement/ next to
this script). Both documents \\input it. Rows that are absent from values.csv are printed as
"pending", and \\ExactStatus says how far the table is complete, so the PDFs are correct
before and after the final values arrive.

Usage:
  python3 fill_values.py [--csv data/values.csv] [--out DIR ...] [--readme README.md] [--check]
  Also rewrites the marked coverage block of README.md; docs/build.py imports summary() for the site.
  --check  exit 1 unless every order 2..TARGET is present (use before publishing).
"""
import argparse
import csv
import sys
from pathlib import Path

TARGET = 201  # largest group order covered by the computation
# Selected group orders for the printed table. OEIS lists a(n) for n <= 39;
# n = 64 and 125..128 were known from an external implementation.
SELECTED = [40, 50, 60, 72, 80, 100, 113, 120, 137, 150, 168, 180, 181,
            182, 191, 193, 195, 196, 197, 199, 200, 201]


def group(x: int) -> str:
    s = str(x)
    parts = []
    while s:
        parts.append(s[-3:])
        s = s[:-3]
    return r"\,".join(reversed(parts))


def program(method: str) -> str:
    # "C2-ratio(zsg_v3 GPU)" -> "zsg_v3 GPU"; "subgroup-memo(sgmemo)" -> "sgmemo"
    if "(" in method and method.endswith(")"):
        method = method[method.index("(") + 1:-1]
    return r"\texttt{" + method.replace("_", r"\_") + "}"


def single_source(verified_by: str) -> bool:
    return "UNVERIFIED" in verified_by or "SAME-PROGRAM" in verified_by


def load(path: Path) -> dict:
    rows = {}
    with path.open(newline="") as fh:
        for r in csv.DictReader(fh):
            m = int(r["m"])
            F = int(r["F"])
            if int(r["n"]) != m - 1 or F < 0:
                sys.exit(f"bad row in {path}: {r}")
            if m in rows:
                sys.exit(f"duplicate m={m} in {path}")
            # data/values.csv: status = verified | single-source; the older working table: verified_by tags
            vb = r.get("verified_by") or ("UNVERIFIED" if r.get("status") == "single-source" else "")
            rows[m] = {"a": F + 1, "method": r["method"], "vb": vb}
    return rows


def ranges(ms: list, dash: str = "--") -> str:
    """[3, 5, 6, 7] -> '3, 5--7'."""
    out, ms, i = [], sorted(ms), 0
    while i < len(ms):
        j = i
        while j + 1 < len(ms) and ms[j + 1] == ms[j] + 1:
            j += 1
        out.append(str(ms[i]) if i == j else f"{ms[i]}{dash}{ms[j]}")
        i = j + 1
    return ", ".join(out)


def summary(rows: dict, target: int = TARGET) -> dict:
    """Coverage and verification facts derived from values.csv, shared by the papers, README.md and docs/build.py.

    Orders are group orders (the papers' n, the csv column m). a(1) = 1 is not a row of the csv.
    status 'verified' = the production value agrees with at least one independent source;
    'single-source' = one production program only.
    """
    present = sorted(m for m in rows if 2 <= m <= target)
    missing = [m for m in range(2, target + 1) if m not in rows]
    contig = 1
    while contig + 1 in rows:
        contig += 1
    single = [m for m in present if single_source(rows[m]["vb"])]
    verified = [m for m in present if m not in single]
    vcontig = 1                                    # every order <= vcontig is present and verified
    while vcontig + 1 in rows and vcontig + 1 not in single:
        vcontig += 1
    stail = target + 1                             # every present order >= stail is single-source
    while stail - 1 >= 2 and (stail - 1 not in rows or stail - 1 in single):
        stail -= 1
    s = "" if len(missing) == 1 else "s"
    return {
        "target": target, "present": present, "missing": missing, "contig": contig,
        "verified": verified, "single": single, "vcontig": vcontig, "stail": stail,
        # plain-text sentences (README, site); the LaTeX versions are built from the same fields
        "coverage": (f"every n ≤ {target}" if not missing else
                     f"every n ≤ {target} except n = {ranges(missing, '–')}"),
        "pending": ("" if not missing else
                    f"The value{s} for n = {ranges(missing, '–')} {'is' if s == '' else 'are'} still being computed."),
        "verification": (f"{len(verified)} of the {len(present)} values for 2 ≤ n ≤ {target} are verified "
                         f"(the production value agrees with at least one independent source; every n ≤ {vcontig} "
                         f"is verified) and {len(single)} are single-source (one production program only"
                         + (f", including every n ≥ {stail} present" if stail <= target else "") + ")."),
    }


def partitions(N: int) -> list:
    p = [1] + [0] * N
    for k in range(1, N + 1):
        for i in range(k, N + 1):
            p[i] += p[i - k]
    return p


def pommerening_q1(rows: dict) -> dict:
    """Orders m > 30 in the table with ell(m) = a(m) - 1 < m p(m) (counterexamples to his Question 1)."""
    p = partitions(max(rows) + 1)
    bad = [m for m in sorted(rows) if m > 30 and rows[m]["a"] - 1 < m * p[m]]
    ratio = max(sorted(rows), key=lambda m: (rows[m]["a"] - 1) / (m * p[m]))
    return {"bad": bad, "single": [m for m in bad if single_source(rows[m]["vb"])],
            "maxm": ratio, "maxr": (rows[ratio]["a"] - 1) / (ratio * p[ratio])}


def render(rows: dict, csv_name: str) -> str:
    S = summary(rows)
    present, missing, contig = S["present"], S["missing"], S["contig"]
    single = len(S["single"])
    miss_tex = ranges(missing)
    s = "" if len(missing) == 1 else "s"
    if missing:
        coverage = f"every $n\\le{TARGET}$ except $n={miss_tex}$"
        status = (f"the table contains {coverage}; the value{s} for $n={miss_tex}$ "
                  f"{'is' if not s else 'are'} still being computed")
    else:
        coverage = f"every $n\\le{TARGET}$"
        status = f"the table contains {coverage}"
    tail = (f", including every value with $n\\ge{S['stail']}$" if S["stail"] <= TARGET else "")
    verification = (f"{len(S['verified'])} of the {len(present)} tabulated values with $2\\le n\\le{TARGET}$ "
                    f"agree with at least one independent source, and "
                    f"{single} rest on a single production program{tail}; every value with $n\\le{S['vcontig']}$ is verified")

    out = []
    out.append("% Generated by fill_values.py from " + csv_name + ". Do not edit by hand.")
    out.append(f"\\newcommand{{\\ExactTarget}}{{{TARGET}}}")
    out.append(f"\\newcommand{{\\ExactContig}}{{{contig}}}")
    out.append(f"\\newcommand{{\\ExactPresent}}{{{len(present) + 1}}}")  # + a(1) = 1
    out.append(f"\\newcommand{{\\ExactMissing}}{{{len(missing)}}}")
    out.append(f"\\newcommand{{\\ExactSingle}}{{{single}}}")
    out.append(f"\\newcommand{{\\ExactStatus}}{{{status}}}")
    out.append(f"\\newcommand{{\\ExactCoverage}}{{{coverage}}}")
    out.append(f"\\newcommand{{\\ExactVerified}}{{{len(S['verified'])}}}")
    out.append(f"\\newcommand{{\\ExactVerifiedUpTo}}{{{S['vcontig']}}}")
    out.append(f"\\newcommand{{\\ExactVerificationStatement}}{{{verification}}}")
    largest = max(present, key=lambda m: rows[m]["a"])
    out.append(f"\\newcommand{{\\ExactLargestN}}{{{largest}}}")
    q1 = pommerening_q1(rows)
    nb, ns = len(q1["bad"]), len(q1["single"])
    q1status = ("all of them single-source" if nb and ns == nb else
                "none of them single-source" if ns == 0 else f"{ns} of them single-source")
    out.append(f"\\newcommand{{\\QOneList}}{{{', '.join(map(str, q1['bad'])) or 'none'}}}")
    out.append(f"\\newcommand{{\\QOneCount}}{{{nb}}}")
    out.append(f"\\newcommand{{\\QOneStatus}}{{{q1status}}}")
    out.append(f"\\newcommand{{\\QThreeMaxN}}{{{q1['maxm']}}}")
    out.append(f"\\newcommand{{\\QThreeMaxRatio}}{{{q1['maxr']:.3f}}}")
    out.append(f"\\newcommand{{\\ExactLargestA}}{{{group(rows[largest]['a'])}}}")
    if any(m not in rows for m in SELECTED):
        out.append(r"\newcommand{\ExactDraftNote}{\textbf{Draft:} rows marked"
                   r" \emph{pending} are filled by \texttt{fill\_values.py}"
                   r" once \texttt{data/values.csv} is complete.}")
    else:
        out.append(r"\newcommand{\ExactDraftNote}{}")
    body = []
    for m in SELECTED:
        if m in rows:
            r = rows[m]
            mark = "$^*$" if single_source(r["vb"]) else ""
            body.append(f"{m}&{group(r['a'])}{mark}&{program(r['method'])}\\\\")
        else:
            body.append(f"{m}&\\emph{{pending}}&\\\\")
    half = (len(body) + 1) // 2
    out.append(r"\newcommand{\ExactValuesTable}{%")
    for k, part in enumerate((body[:half], body[half:])):
        if k:
            out.append(r"\qquad")
        out.append(r"\begin{tabular}[t]{@{}rrl@{}}")
        out.append(r"\toprule")
        out.append(r"$n$&$a(n)$&program\\")
        out.append(r"\midrule")
        out.extend(part)
        out.append(r"\bottomrule")
        out.append(r"\end{tabular}")
    out.append("}")
    return "\n".join(out) + "\n"


README_BEGIN = "<!-- coverage: generated by tools/fill_values.py from data/values.csv -->"
README_END = "<!-- /coverage -->"


def readme_block(S: dict) -> str:
    return (f"{README_BEGIN}\nThe exact enumeration (independent of the asymptotic results) gives a(n) for "
            f"{S['coverage']}. {S['pending']} {S['verification']}\n{README_END}").replace("  ", " ")


def update_readme(path: Path, S: dict) -> bool:
    text = path.read_text()
    if README_BEGIN not in text or README_END not in text:
        return False
    i, j = text.index(README_BEGIN), text.index(README_END) + len(README_END)
    path.write_text(text[:i] + readme_block(S) + text[j:])
    return True


def main() -> None:
    here = Path(__file__).resolve().parent
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    default_csv = next((p for p in (here / "data" / "values.csv",
                                    here.parent / "data" / "values.csv",
                                    here / "values.csv") if p.exists()), None)
    ap.add_argument("--csv", type=Path, default=default_csv)
    ap.add_argument("--out", type=Path, nargs="*")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--readme", type=Path, default=here.parent / "README.md",
                    help="rewrite the generated coverage block of this file (if it has the markers)")
    args = ap.parse_args()
    if args.csv is None or not args.csv.exists():
        sys.exit("values.csv not found; pass --csv")
    outs = args.out or [d for d in (here / "paper", here / "supplement", here.parent / "paper") if d.is_dir()] or [here]
    rows = load(args.csv)
    tex = render(rows, "data/values.csv")
    for d in outs:
        (d / "values-table.tex").write_text(tex)
        print(f"wrote {d / 'values-table.tex'}")
    S = summary(rows)
    if args.readme and args.readme.exists() and update_readme(args.readme, S):
        print(f"updated the coverage block of {args.readme}")
    missing = S["missing"]
    print(f"{TARGET - 1 - len(missing)} of {TARGET - 1} orders 2..{TARGET} present"
          + (f"; missing {ranges(missing)} ({len(missing)})" if missing else ""))
    if args.check and missing:
        sys.exit(1)


if __name__ == "__main__":
    main()
