#!/usr/bin/env python3
"""Build the static project site from data/values.csv and paper/A002956-preprint.tex.

Usage:  python3 docs/build.py [--values PATH] [--out DIR] [--audit]

Python 3.8+ standard library only. Writes docs/_site/ by default:
index.html, details.html, table.html, plot.html, reproduce.html, style.css, site.js,
ratio.svg, ratio-narrow.svg and the vendored KaTeX in katex/.

Every displayed formula that states a result is cut from the preprint source at build
time (see tex() below), so the site shows the article's own TeX; --audit prints the
source line of each. The approximations E(n) and F(n) are the paper's K = 8 divisor
expansion (Theorem 1.2 and Table 1). Before writing any page the script checks Table 1
against the preprint and its own E and F against asymptotics/practical/checks.txt, and
stops if they disagree (see docs/README.md).
"""
import argparse
import csv
import html
import math
import re
import shutil
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as Q
from pathlib import Path

# Repository URL; every link to a file in the repository (paper, supplement, Lean, code, data) is built from it.
REPO_URL = "https://github.com/matan-omko/a002956/blob/main"
REPO_ROOT_URL = REPO_URL.split("/blob/")[0]

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PREPRINT = ROOT / "paper" / "A002956-preprint.tex"
sys.dont_write_bytecode = True  # do not touch tools/__pycache__
sys.path.insert(0, str(ROOT / "tools"))
from fill_values import (TARGET as NMAX, load as fv_load, summary as fv_summary,  # noqa: E402
                         pommerening_q1)  # one source of truth for coverage and the Question 1 list

getcontext().prec = 60

# --------------------------------------------------------------------------
# The paper's formulas
# --------------------------------------------------------------------------

# Table 1 of the paper (K = 8): coefficients c[g][j], j = 0..d_g, with
# d_g = floor((9 - g)/2). Identical to `python3 lean/verify_rows.py --order 8`.
C = {
    1: [Q(1), Q(1), Q(9), Q(68), Q(500)],
    2: [Q(1), Q(1), Q(3), Q(15)],
    3: [Q(5, 3), Q(1), Q(2), Q(12)],
    4: [Q(5, 2), Q(1), Q(3)],
    5: [Q(5), Q(1), Q(4)],
    6: [Q(19, 3), Q(1)],
    7: [Q(97, 7), Q(1)],
    8: [Q(73, 4)],
    9: [Q(95, 3)],
}
K = 8
for _g, _row in C.items():
    assert len(_row) - 1 == (K + 1 - _g) // 2


def pi_decimal():
    """pi to the current Decimal precision (Machin's formula)."""
    getcontext().prec += 10

    def arctan_inv(x):
        x = Decimal(x)
        term = 1 / x
        total, k, x2 = term, 1, x * x
        while True:
            term = -term / x2
            nxt = term / (2 * k + 1)
            if abs(nxt) < Decimal(10) ** (-getcontext().prec):
                break
            total += nxt
            k += 1
        return total

    val = 16 * arctan_inv(5) - 4 * arctan_inv(239)
    getcontext().prec -= 10
    return +val


PI = pi_decimal()


def phi(n):
    result, m, p = n, n, 2
    while p * p <= m:
        if m % p == 0:
            while m % p == 0:
                m //= p
            result -= result // p
        p += 1
    if m > 1:
        result -= result // m
    return result


def colored_partitions(g, N):
    """P_g(0..N): coefficients of prod_j (1 - z^j)^(-g)."""
    P = [1] + [0] * N
    for _ in range(g):
        for j in range(1, N + 1):
            for k in range(j, N + 1):
                P[k] += P[k - j]
    return P


def beta(g, h):
    num = 1
    for i in range(1, h + 1):
        num *= (g + 2) ** 2 - (2 * i - 1) ** 2
    return Q((-1) ** h * num, 8 ** h * math.factorial(h))


def dec(q):
    return Decimal(q.numerator) / Decimal(q.denominator)


def bessel_B(g, m, d):
    """B_{g,d}(m) = S_g(m) * sum_{h<=d} beta_{g,h} X^-h, and 0 when 24m <= g."""
    T = 24 * m - g
    if T <= 0:
        return Decimal(0)
    X = PI * Decimal(g * T).sqrt() / 6
    S = 2 * PI * (Decimal(g) / T).sqrt().sqrt() ** (g + 2) * X.exp() / (2 * PI * X).sqrt()
    return S * sum(dec(beta(g, h)) / X ** h for h in range(d + 1))


class Approx:
    def __init__(self, nmax):
        self.P = {g: colored_partitions(g, nmax // g + len(C[g]) + 1) for g in C}
        self.Bcache = {}

    def B(self, g, m):
        key = (g, m)
        if key not in self.Bcache:
            self.Bcache[key] = bessel_B(g, m, len(C[g]) - 1)
        return self.Bcache[key]

    def EF(self, n):
        """Return (E(n) as an exact Fraction, F(n) as a Decimal)."""
        E, F = Q(0), Decimal(0)
        for g, row in C.items():
            if n % g:
                continue
            q = n // g
            w = phi(q)
            for j, cj in enumerate(row):
                for k in range(j + 1):
                    coef = w * cj * (-1) ** (j - k) * math.comb(j, k)
                    E += coef * self.P[g][q + k]
                    F += dec(coef) * self.B(g, q + k)
        return E, F

    def phip(self, n):
        return phi(n) * self.P[1][n]


# Samples from asymptotics/practical/checks.txt (output of scale_check.py):
# n: (a(n), E(n), F(n) to 10 decimals, n^2|a-E|/a, n^2|a-F|/a to 9 decimals)
SAMPLES = {
    11: (348, -44200, "4073.4141387135", "15489.390804598", "1295.330778116"),
    83: (4337310912, 2938843100, "3031450210.9875979363", "2221.202250042", "2074.113327773"),
    100: (31647300107, 18135430120, "18019272110.0536446215", "4269.517444242", "4306.221368290"),
    125: (707022579779, 465156597420, "466243882766.4306555058", "5345.170129560", "5321.141429454"),
}
# Same file: over n = 1..125 the smallest n^2-scaled relative errors are
# 52.54936351 (E, at n = 54) and 20.53045262 (F, at n = 50).
MIN_SCALED = (("E", 54, "52.54936351"), ("F", 50, "20.53045262"))


def self_check(ap, values):
    lines = []
    for n, (a, e_ref, f_ref, se_ref, sf_ref) in SAMPLES.items():
        E, F = ap.EF(n)
        assert E.denominator == 1 and int(E) == e_ref, (n, E, e_ref)
        assert f"{F:.10f}" == f_ref, (n, F, f_ref)
        se = abs(E - a) * n * n / a
        sf = abs(F - a) * n * n / a
        assert f"{dec(se):.9f}" == se_ref and f"{sf:.9f}" == sf_ref, (n, se, sf)
        if n in values:
            assert values[n]["a"] == a, ("values.csv disagrees with checks.txt", n)
        lines.append(f"n={n}: E={int(E)} F={F:.10f} ok")
    have = all(m in values for m in range(2, 126))
    if have:
        for name, n_ref, v_ref in MIN_SCALED:
            best = None
            for m in range(2, 126):
                a = values[m]["a"]
                E, F = ap.EF(m)
                s = dec(abs(E - a) * m * m / a) if name == "E" else abs(F - a) * m * m / a
                if best is None or s < best[0]:
                    best = (s, m)
            assert best[1] == n_ref and f"{best[0]:.8f}" == v_ref, (name, best)
            lines.append(f"min n^2 rel. error of {name} over n<=125: {best[0]:.8f} at n={best[1]} ok")
    else:
        lines.append("min-error check skipped (values.csv lacks some m <= 125)")
    return lines



# --------------------------------------------------------------------------
# The preprint as the source of every displayed result
# --------------------------------------------------------------------------

PRE = PREPRINT.read_text(encoding="utf-8")
AUDIT = []  # (key, line in the preprint, first characters)


def _norm(s):
    return re.sub(r"\s+", " ", s).strip()


def _katex(s):
    """Preprint TeX -> KaTeX input: drop labels, replace the one unsupported text macro."""
    s = re.sub(r"\\label\{[^}]*\}", "", s)
    s = s.replace("\\mbox{\\normalfont ", "\\text{")
    return s.strip()


def tex(key, start, end="\n\\]", include_end=False):
    """The preprint's TeX from `start` up to `end`, as KaTeX display input. Stops the build if absent."""
    i = PRE.find(start)
    if i < 0:
        sys.exit(f"build.py: formula '{key}' not found in {PREPRINT.name} (start: {start!r})")
    j = PRE.find(end, i + len(start))
    if j < 0:
        sys.exit(f"build.py: end of formula '{key}' not found")
    s = PRE[i:j + (len(end) if include_end else 0)]
    AUDIT.append((key, PRE.count("\n", 0, i) + 1, _norm(s)[:70]))
    return _katex(s)


def check(key, snippet):
    """Assert that the preprint contains `snippet` (an inline statement the site restates); return it."""
    m = re.search(r"\s+".join(re.escape(w) for w in snippet.split()), PRE)  # line breaks in the source
    if not m:
        sys.exit(f"build.py: statement '{key}' not found in {PREPRINT.name}: {snippet!r}")
    i = m.start()
    AUDIT.append((key, PRE.count("\n", 0, i) + 1, _norm(snippet)[:70]))
    return snippet


def disp(s):
    return '<div class="eq">\\[' + html.escape(s, quote=False) + "\\]</div>"


def macro(name):
    m = re.search(r"\\newcommand\{\\" + name + r"\}\{([^}]*)\}", PRE)
    if not m:
        sys.exit(f"build.py: macro {name} not found in the preprint")
    return m.group(1).replace("\\,", ",")


PAPER_DATE = re.search(r"\\date\{([^\\}]*)", PRE).group(1).strip()
PAPER_TITLE = "Counting minimal zero-sum multisets in cyclic groups"
check("paper title", "\\title{\\vspace{-1.1em}Counting minimal zero-sum multisets\\\\in cyclic groups}")
for _lab in ("thm:first", "thm:main", "thm:effective", "cor:pommerening", "thm:period", "lem:loc",
             "prop:adaptive", "prop:rounding", "tab:nine", "app:effective", "app:analytic", "sec:loc"):
    if "\\label{" + _lab + "}" not in PRE:
        sys.exit(f"build.py: label {_lab} missing from the preprint")


def check_table1():
    """Table 1 of the preprint must equal the array C used for E and F."""
    block = PRE[PRE.index("\\label{tab:nine}"):]
    block = block[:block.index("\\end{tabular}")]
    rows = {}
    for line in block.splitlines():
        m = re.match(r"^(\d)&(\d)&(.*)\\\\$", line.strip())
        if m:
            cells = [c.strip().strip("$") for c in m.group(3).split("&")]
            rows[int(m.group(1))] = [Q(c) for c in cells if c]
    if rows != C:
        sys.exit(f"build.py: Table 1 in the preprint differs from C: {rows}")
    return "Table 1 of the preprint equals the coefficient array used here: ok"


# --------------------------------------------------------------------------
# Data
# --------------------------------------------------------------------------

def read_values(path):
    """values.csv: column m is the group order n; column n is the implementation index m - 1;
    column F is ell(n) = a(n) - 1 (unrelated to the approximation F(n))."""
    values = {}
    with open(path, newline="") as f:
        for row in csv.DictReader(f):
            order = int(row["m"])
            a = int(row["a"])
            ell = int(row["F"])
            if a != ell + 1 or int(row["n"]) != order - 1:
                sys.exit(f"values.csv: inconsistent row for group order {order}")
            values[order] = {"idx": int(row["n"]), "a": a, "ell": ell,
                             "method": row.get("method", ""), "status": row.get("status", ""),
                             "notes": row.get("notes", "")}
    return values


# --------------------------------------------------------------------------
# HTML helpers
# --------------------------------------------------------------------------

E_ = html.escape
PAGES = [("index.html", "Overview"), ("details.html", "Mathematical details"),
         ("table.html", "Exact values"), ("plot.html", "Numerical comparison"),
         ("reproduce.html", "Verification and reproduction")]
KATEX_VERSION = "0.19.1"


def repo(path):
    return f"{REPO_URL}/{path}"


def link(path, text):
    return f'<a href="{E_(repo(path))}">{text}</a>'


def fill(tpl, **kw):
    for k, v in kw.items():
        tpl = tpl.replace("@@" + k + "@@", str(v))
    left = re.findall(r"@@\w+@@", tpl)
    if left:
        sys.exit(f"build.py: unfilled placeholders {left}")
    return tpl


def page(fname, title, body, h1=True):
    cur = ' aria-current="page"'
    nav = "\n".join(f'<a href="{f}"{cur if f == fname else ""}>{t}</a>' for f, t in PAGES)
    head1 = f"<h1>{E_(title)}</h1>\n" if h1 else ""
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{E_(title)} | A002956</title>
<link rel="stylesheet" href="katex/katex.min.css">
<link rel="stylesheet" href="style.css">
<script defer src="katex/katex.min.js"></script>
<script defer src="katex/contrib/auto-render.min.js"></script>
<script defer src="site.js"></script>
</head>
<body>
<header>
<p class="site"><a href="index.html">A002956</a> &middot; minimal zero-sum multisets in cyclic groups</p>
<nav>
{nav}
</nav>
</header>
<main>
{head1}{body}
</main>
<footer>
<p>Matan Sokolovsky. The preprint
{link("paper/A002956-preprint.pdf", "<em>" + PAPER_TITLE + "</em>")} ({E_(PAPER_DATE)}) is the reference for
all proofs. The script <code>docs/build.py</code> generates these pages from <code>data/values.csv</code> and
the preprint source. Mathematics typeset with KaTeX {KATEX_VERSION} (MIT licence), served from this site.
Source: <a href="{E_(REPO_ROOT_URL)}">GitHub repository</a>.</p>
</footer>
</body>
</html>
"""


def ranges(ns):
    """[3, 5, 6, 7] -> '3, 5&ndash;7'."""
    out, ns = [], sorted(ns)
    i = 0
    while i < len(ns):
        j = i
        while j + 1 < len(ns) and ns[j + 1] == ns[j] + 1:
            j += 1
        out.append(str(ns[i]) if i == j else f"{ns[i]}&ndash;{ns[j]}")
        i = j + 1
    return ", ".join(out)


def fmt_int(x):
    return f"{x:,}".replace(",", "&#8201;")


def status_cell(v):
    st = v["status"]
    label = E_(st)
    return f'<td class="st st-{E_(st)}">{label}</td>'



def coverage_html(S):
    """Coverage and verification sentences with KaTeX, from the fields of fill_values.summary()."""
    t = S["target"]
    cov = (f"every \\(n\\le{t}\\)" if not S["missing"] else
           f"every \\(n\\le{t}\\) except \\(n={ranges(S['missing'])}\\)")
    pend = ""
    if S["missing"]:
        pend = (f"The value{'s' if len(S['missing']) > 1 else ''} for \\(n={ranges(S['missing'])}\\) "
                f"{'are' if len(S['missing']) > 1 else 'is'} still being computed. ")
    tail = (f", among them every \\(n\\ge{S['stail']}\\) in the table" if S["stail"] <= t else "")
    ver = (f"Of the {len(S['present'])} values with \\(2\\le n\\le{t}\\), {len(S['verified'])} are verified, "
           f"among them every \\(n\\le{S['vcontig']}\\), and {len(S['single'])} are single-source{tail}.")
    return cov, pend, ver

def coef_table():
    head = "<tr><th>\\(g\\)</th><th>\\(d_g\\)</th>" + "".join(
        f"<th>\\(c_{{g,{j}}}\\)</th>" for j in range(5)) + "</tr>"
    rows = []
    for g, row in C.items():
        cells = "".join(f'<td class="num">{q}</td>' for q in row)
        cells += "<td></td>" * (5 - len(row))
        rows.append(f"<tr><td>{g}</td><td>{len(row) - 1}</td>{cells}</tr>")
    return ('<div class="scroll"><table class="coef"><thead>' + head + "</thead><tbody>\n"
            + "\n".join(rows) + "\n</tbody></table></div>")


def diag_b():
    """b_{g,0} = c_{g,0} g^{(g+2)/2} 24^{-(g-1)/4} (preprint, Section 4.1) for g = 1..9."""
    return {g: float(C[g][0]) * g ** ((g + 2) / 2) * 24 ** (-(g - 1) / 4) for g in C}


# --------------------------------------------------------------------------
# Plot
# --------------------------------------------------------------------------

COL = {"a": "#1f5fa8", "E": "#c4561d", "F": "#1d7f5f"}


def svg_plot(series, ylo, yhi, W=960, H=520, fs=13, xstep=20, narrow=False):
    L, R, T, B = (48 if narrow else 64), 14, 16, 48
    xlo, xhi = 0, NMAX + 4

    def X(n):
        return L + (n - xlo) / (xhi - xlo) * (W - L - R)

    def Y(y):
        return T + (yhi - y) / (yhi - ylo) * (H - T - B)

    out = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" '
           f'role="img" aria-labelledby="t d" font-family="system-ui, sans-serif" font-size="{fs}">',
           f'<title id="t">a(n), E(n) and F(n) divided by phi(n)p(n), n up to {NMAX}</title>',
           '<desc id="d">Exact ratio a(n)/(phi(n)p(n)) as dots, E(n)/(phi(n)p(n)) as open squares '
           'and F(n)/(phi(n)p(n)) as crosses. Values outside the plotted range are omitted.</desc>',
           f'<rect width="{W}" height="{H}" fill="#ffffff"/>']
    step = 1
    y = math.ceil(ylo / step) * step
    while y <= yhi + 1e-9:
        out.append(f'<line x1="{L}" x2="{W - R}" y1="{Y(y):.1f}" y2="{Y(y):.1f}" stroke="#e8e8e8"/>')
        out.append(f'<text x="{L - 7}" y="{Y(y) + fs / 3:.1f}" text-anchor="end" fill="#555">{y:g}</text>')
        y += step
    for n in range(0, NMAX + 1, xstep):
        out.append(f'<line x1="{X(n):.1f}" x2="{X(n):.1f}" y1="{H - B}" y2="{H - B + 5}" stroke="#555"/>')
        out.append(f'<text x="{X(n):.1f}" y="{H - B + fs + 6}" text-anchor="middle" fill="#555">{n}</text>')
    out.append(f'<line x1="{L}" x2="{W - R}" y1="{H - B}" y2="{H - B}" stroke="#555"/>')
    if ylo < 1 < yhi:
        out.append(f'<line x1="{L}" x2="{W - R}" y1="{Y(1):.1f}" y2="{Y(1):.1f}" stroke="#191919" '
                   'stroke-dasharray="4 4"/>')
    out.append(f'<text x="{(L + W - R) / 2}" y="{H - 8}" text-anchor="middle" fill="#191919">'
               'group order n</text>')
    out.append(f'<text transform="translate({fs} {(T + H - B) / 2}) rotate(-90)" text-anchor="middle" '
               'fill="#191919">value / (&#966;(n) p(n))</text>')
    r = 2.6 if narrow else 3.2
    for key, pts in series.items():
        c = COL[key]
        for n, v in pts:
            if not (ylo <= v <= yhi):
                continue
            x, yy = X(n), Y(v)
            tip = f"<title>n={n}: {key}/(phi p) = {v:.4f}</title>"
            if key == "a":
                out.append(f'<circle cx="{x:.1f}" cy="{yy:.1f}" r="{r}" fill="{c}">{tip}</circle>')
            elif key == "E":
                out.append(f'<rect x="{x - r:.1f}" y="{yy - r:.1f}" width="{2 * r}" height="{2 * r}" '
                           f'fill="none" stroke="{c}" stroke-width="1.3">{tip}</rect>')
            else:
                out.append(f'<path d="M{x - r:.1f} {yy - r:.1f}l{2 * r} {2 * r}m0 -{2 * r}l-{2 * r} {2 * r}" '
                           f'stroke="{c}" stroke-width="1.5">{tip}</path>')
    # legend in the upper left, above the small-n region where most marks are off the plotted range
    items = [("a", "a(n)"), ("E", "E(n)"), ("F", "F(n)")] if narrow else \
        [("a", "exact a(n)"), ("E", "E(n) = E\u2088(n), colored partitions"), ("F", "F(n) = F\u2088(n), elementary")]
    lw = 92 if narrow else 270
    lx, ly = L + 12, T + 14
    out.append(f'<rect x="{lx - 8}" y="{ly - fs}" width="{lw}" height="{len(items) * (fs + 8) + 6}" '
               'fill="#ffffff" stroke="#e0e0e0"/>')
    for i, (key, label) in enumerate(items):
        yy = ly + i * (fs + 8)
        x = lx + 4
        c = COL[key]
        if key == "a":
            out.append(f'<circle cx="{x}" cy="{yy - fs / 3:.1f}" r="{r}" fill="{c}"/>')
        elif key == "E":
            out.append(f'<rect x="{x - r}" y="{yy - fs / 3 - r:.1f}" width="{2 * r}" height="{2 * r}" fill="none" '
                       f'stroke="{c}" stroke-width="1.3"/>')
        else:
            out.append(f'<path d="M{x - r} {yy - fs / 3 - r:.1f}l{2 * r} {2 * r}m0 -{2 * r}l-{2 * r} {2 * r}" '
                       f'stroke="{c}" stroke-width="1.5"/>')
        out.append(f'<text x="{x + 12}" y="{yy}" fill="#191919">{label}</text>')
    out.append("</svg>")
    return "\n".join(out) + "\n"


def plot_data(ap, values):
    rows = []
    for n in range(2, NMAX + 1):
        hp = ap.phip(n)
        E, F = ap.EF(n)
        a = values[n]["a"] if n in values else None
        rows.append({
            "n": n,
            "ra": float(Q(a, hp)) if a else None,
            "rE": float(E / hp),
            "rF": float(F / Decimal(hp)),
            "eE": float((a - E) / a) if a else None,
            "eF": float((a - F) / a) if a else None,
        })
    return rows


def error_facts(rows, n_from=100):
    """Facts about the observed errors, from the computed rows (no hard-coded numbers)."""
    have = [r for r in rows if r["ra"] is not None]
    late = [r for r in have if r["n"] >= n_from]

    def ext(rs, key, fn):
        r = fn(rs, key=lambda r: abs(r[key]))
        return abs(r[key]), r["n"]
    return {
        "n_from": n_from,
        "lateE": (ext(late, "eE", min), ext(late, "eE", max)),
        "lateF": (ext(late, "eF", min), ext(late, "eF", max)),
        "maxE": ext(have, "eE", max), "maxF": ext(have, "eF", max),
        "minE": ext(have, "eE", min), "minF": ext(have, "eF", min),
        "negE": [r["n"] for r in rows if r["rE"] < 0],
        "negF": [r["n"] for r in rows if r["rF"] < 0],
        "big": [r["n"] for r in have if max(abs(r["eE"]), abs(r["eF"])) > 1],
        "ra_min": min(((r["ra"], r["n"]) for r in have)),
        "ra_max": max(((r["ra"], r["n"]) for r in have)),
        "last": have[-1] if have else None,
    }


def pct(x):
    return f"{100 * x:.1f}%" if x < 0.1 else f"{100 * x:.0f}%"


def odd_list(ns):
    """'at every odd n from 3 to 31' when ns is exactly that progression, else 'at n = ...'."""
    if len(ns) > 2 and all(k % 2 for k in ns) and ns == list(range(ns[0], ns[-1] + 1, 2)):
        return f"at every odd \\(n\\) from {ns[0]} to {ns[-1]}"
    return f"at \\(n={ranges(ns)}\\)"


def error_text(ef):
    (e0, ne0), (e1, ne1) = ef["lateE"]
    (f0, nf0), (f1, nf1) = ef["lateF"]
    (mE, nmE), (mF, nmF) = ef["maxE"], ef["maxF"]
    (sE, nsE), (sF, nsF) = ef["minE"], ef["minF"]
    neg = ef["negE"]
    s = (f"<p>For every \\(n\\) from {ef['n_from']} to {NMAX}, the relative error \\(|a-E|/a\\) lies between "
         f"{pct(e0)} (\\(n={ne0}\\)) and {pct(e1)} (\\(n={ne1}\\)), and \\(|a-F|/a\\) between {pct(f0)} "
         f"(\\(n={nf0}\\)) and {pct(f1)} (\\(n={nf1}\\)). At small \\(n\\) the errors are far larger. "
         f"An error above 100% occurs at {len(ef['big'])} orders, all with \\(n\\le{max(ef['big'])}\\); "
         f"the worst cases are \\(|a-E|/a\\approx{mE:,.0f}\\) and \\(|a-F|/a\\approx{mF:.1f}\\), both at \\(n={nmE}\\)"
         + (f", and \\(E(n)\\) is negative {odd_list(neg)}" if neg else "") + ". "
         f"Isolated small errors occur, such as {pct(sF)} for \\(F\\) at \\(n={nsF}\\) and {pct(sE)} for \\(E\\) "
         f"at \\(n={nsE}\\), but they do not persist.</p>")
    if nmE != nmF:
        s = s.replace(f", both at \\(n={nmE}\\)", f", at \\(n={nmE}\\) and \\(n={nmF}\\)")
    return s


# --------------------------------------------------------------------------
# Pages
# --------------------------------------------------------------------------

def rep_table(values, ap, ns):
    rows = []
    for n in ns:
        if n not in values:
            continue
        v = values[n]
        ratio = v["a"] / (ap.phip(n))
        rows.append(f'<tr><td>{n}</td><td class="num">{fmt_int(v["a"])}</td>'
                    f'<td class="num">{ratio:.3f}</td>{status_cell(v)}</tr>')
    return ('<div class="scroll"><table class="values compact"><thead><tr><th>\\(n\\)</th><th>\\(a(n)\\)</th>'
            '<th>\\(a(n)/\\varphi(n)p(n)\\)</th><th>status</th></tr></thead><tbody>\n'
            + "\n".join(rows) + "\n</tbody></table></div>")


def plot_figure(caption):
    return f"""<figure class="plot">
<picture>
<source media="(max-width: 640px)" srcset="ratio-narrow.svg">
<img src="ratio.svg" width="960" height="520" alt="Exact a(n), E(n) and F(n) divided by phi(n)p(n) for n from 2 to {NMAX}. The numerical comparison page lists every value.">
</picture>
<figcaption>{caption}</figcaption>
</figure>"""


def index_html(values, S, ap, ef, q1):
    first_terms = ", ".join(["1"] + [str(values[n]["a"]) for n in range(2, 12) if n in values])
    lean_link = link("lean/VERIFY.md", "Lean formalization")
    T = r"""
<p class="author">Matan Sokolovsky</p>
<p class="links">@@L_PRE@@ &middot; @@L_LEAN@@ &middot; <a href="table.html">Exact enumeration</a>
&middot; <a href="@@REPO@@">GitHub repository</a></p>

<p class="lede">Let \(a(n)\) be the number of minimal zero-sum multisets in the cyclic group of order \(n\)
(OEIS A002956). We prove that \(a(n)\sim\varphi(n)p(n)\), that the first correction depends on \(n\) modulo 4,
and that \(a(n)\) has an expansion to every fixed order in \(n^{-1/4}\) whose coefficients are periodic in \(n\).
Lean&nbsp;4 checks the proofs of these theorems. The preprint @@L_PRE_TITLE@@ (@@DATE@@) gives the full
arguments.</p>

<nav class="toc" aria-label="Sections">
<ol>
<li><a href="#problem">The problem</a></li>
<li><a href="#main">The main result</a></li>
<li><a href="#first">The first arithmetic correction</a></li>
<li><a href="#proof">Why the proof works</a></li>
<li><a href="#exact">Exact values and numerical comparison</a></li>
<li><a href="#expansion">The general expansion</a></li>
<li><a href="#effective">Effective bounds and limitations</a></li>
<li><a href="#lean">Formal verification and reproducibility</a></li>
<li><a href="#related">Related work and further reading</a></li>
</ol>
</nav>

<section id="problem">
<h2>1. The problem</h2>
<p>Write \(C_n=\mathbb Z/n\mathbb Z\). A nonempty multiset of elements of \(C_n\) is a <em>minimal zero-sum
multiset</em>, or <em>atom</em>, if its elements sum to \(0\) and no proper nonempty submultiset sums to \(0\).
Let \(a(n)\) be the number of atoms in \(C_n\). The count includes the singleton \(\{0\}\), and two atoms that
differ by multiplication by a unit count separately. With these conventions \(a(n)\) is
<a href="https://oeis.org/A002956">OEIS A002956</a>, starting @@FIRST@@, &hellip; for \(n=1,2,\dots\)
The count without \(\{0\}\), \(\ell(n)=a(n)-1\), is <a href="https://oeis.org/A096337">OEIS A096337</a>.</p>

<p>Partitions give atoms. Read a partition of \(n\) as a multiset of residues modulo \(n\). Its parts sum to
\(n\equiv0\), and every proper nonempty selection of parts has a sum strictly between \(0\) and \(n\), so no
such selection sums to zero in \(C_n\). Multiplying every part by a unit of \(C_n\) preserves both properties.
With \(\varphi\) Euler's totient and \(p\) the partition function, this gives \(\varphi(n)p(n)\) pairs of a unit
and a partition, each of which yields an atom.</p>

<p>This construction misses atoms. In \(C_6\) take \(\{1,3,4,4\}\). Its sum is \(12\equiv0\), and no proper
nonempty submultiset sums to \(0\) in \(C_6\). Its representatives in \(\{1,\dots,5\}\) add up to \(12\), so it
is not a partition of \(6\). The units modulo \(6\) are \(1\) and \(5\); multiplication by \(5\) gives
\(\{2,2,3,5\}\), whose representatives again add up to \(12\). Neither unit turns the atom into representatives
summing to \(6\), so ordinary partitions and their unit multiples do not capture every atom.</p>

<p>Reduction modulo \(3\) shows where this atom comes from. Its image is \(\{1,0,1,1\}\). The \(0\) is the
image of \(3\), which lies in the kernel \(\{0,3\}\). The three \(1\)s form the partition \(3=1+1+1\) of the
quotient order, and each part has two lifts to \(C_6\): \(1\) and \(4\). Partitions of \(n/g\) with a
choice of lift for each part and a small multiset in the kernel give the corrections to the leading term
(<a href="#first">Section&nbsp;3</a>).</p>
</section>

<section id="main">
<h2>2. The main result</h2>
<p>The leading term is the partition count:</p>
@@D_LEAD@@
<p>By the Hardy&ndash;Ramanujan formula for \(p(n)\), equivalently \(a(n)\sim M(n)\) with the
notation</p>
@@D_M@@
<p>The constant \(\kappa\) appears in the first correction (Section&nbsp;3).</p>
<p>The heuristic count \(\varphi(n)p(n)\) has two defects. Different pairs of a unit and a partition can give
the same atom, and atoms such as \(\{1,3,4,4\}\) come from no pair. Both effects are of lower order.
Repetitions are negligible to every fixed order: if \(I(n)\) counts the distinct atoms that the construction
produces, then for every integer \(d\ge0\), with \(B=128(d+3)\),</p>
@@D_DUP@@
<p>The missed atoms produce the lower-order terms, and the preprint determines these terms to every fixed
order:</p>
<ul class="results">
<li><strong>An expansion to every fixed order.</strong> For each \(K\ge0\) it gives two explicit approximations,
one in colored partition numbers and one in elementary functions, each with relative error
\(O_K(n^{-(K+1)/4})\) (Theorem&nbsp;1.2, <a href="#expansion">Section&nbsp;6</a>).</li>
<li><strong>Explicit arithmetic coefficients.</strong> One array of rational numbers \(c_{g,j}\), independent of
\(K\), serves at every order. In powers of \(n^{-1/4}\), the coefficients of \(a(n)/M(n)\) are periodic in
\(n\) and depend on \(n\) only through \(\gcd(n,Q)\) for an explicit \(Q\) (Theorem&nbsp;4.1).</li>
<li><strong>Sharp remainders.</strong> For each \(K\) and each of the two approximations, the relative error is
not \(o(n^{-(K+1)/4})\) as \(n\) runs through all positive integers.</li>
<li><strong>Machine-checked proofs.</strong> Lean&nbsp;4 proofs cover Theorems&nbsp;1.1&ndash;1.3 and&nbsp;4.1,
Corollary&nbsp;1.4, Lemma&nbsp;2.1, Propositions&nbsp;5.1&ndash;5.2 and the reductions used by the enumeration
programs. The computed values of \(a(n)\) and the numerical interval computations lie outside the formal
proof. <a href="#lean">Section&nbsp;8</a> gives the Lean name of each statement.</li>
</ul>
</section>

<section id="first">
<h2>3. The first arithmetic correction</h2>
<div class="thm"><p><strong>Theorem 1.1</strong> (first correction). For either \(H(n)=\varphi(n)p(n)\) or
\(H(n)=M(n)\) we have</p>
@@D_FIRST@@
<p>No constant multiple of \(n^{-1/2}\) can replace the remainder with an error \(o(n^{-1/2})\).</p></div>
<p>Here \(\kappa=(32/3)^{1/4}\approx@@KAPPA@@\). The formula has three notable features.</p>
<ul>
<li>The correction vanishes for odd \(n\). On odd \(n\) the leading term is accurate to \(O(n^{-1/2})\).</li>
<li>Its coefficient is \(\kappa\) for \(n\equiv2\pmod4\) and \(\kappa/2\) for \(4\mid n\): twice as large when
\(n/2\) is odd as when \(n/2\) is even.</li>
<li>Arithmetic structure appears at the first correction: the second term depends on the residue of \(n\)
modulo 4, beyond its size. Over
\(n\le N\) as \(N\to\infty\), the three values \(0,\kappa/2,\kappa\) occur with frequencies \(1/2,1/4,1/4\).</li>
</ul>
<h3>Where the correction comes from</h3>
<p>For even \(n\), project \(C_n\) onto \(C_{n/2}\), with kernel \(\{0,n/2\}\). Start from a partition of
\(n/2\), read it in \(C_{n/2}\), choose one of the two lifts of each part to \(C_n\), and add the kernel
element \(n/2\) or not. The atom \(\{1,3,4,4\}\) in \(C_6\) arises this way, with the kernel element added.
Three counts fix the size of this family.</p>
<ul>
<li><em>Lifts.</em> Choosing lifts turns partitions of \(n/2\) into 2-colored partitions, counted by
\(P_2(n/2)\), the coefficient of \(z^{n/2}\) in \(\prod_{j\ge1}(1-z^j)^{-2}\). This count has the same
exponential growth \(e^{\pi\sqrt{2n/3}}\) as \(p(n)\) but is smaller by a factor of order \(n^{-1/4}\).</li>
<li><em>Kernel.</em> The zero-sum-free multisets in \(C_2\) are \(\varnothing\) and \(\{1\}\), so
\(N_2=2\). Up to a negligible error, half of the lifted multisets have sum zero in \(C_n\), and the kernel
contributes the factor \(c_{2,0}=N_2/2=1\).</li>
<li><em>Orientations.</em> The units of the quotient give \(\varphi(n/2)\) orientations, against
\(\varphi(n)\) for the main term. The ratio \(\varphi(n/2)/\varphi(n)\) equals \(1\) when \(n/2\) is odd and
\(1/2\) when \(n/2\) is even.</li>
</ul>
<p>The last ratio is the factor of two between the cases \(n\equiv2\pmod4\) and \(4\mid n\). Odd \(n\) have no
subgroup of order \(2\), so the family is empty. The constant is \(\kappa=c_{2,0}\,2^{2}\,24^{-1/4}\), the
case \(g=2\) of the diagonal coefficient \(b_{g,0}\) in Section&nbsp;4.1 of the preprint.</p>
<p>The same mechanism applies to every divisor \(g\) of \(n\). The subgroup of order \(g\) enters at relative
order \(n^{-(g-1)/4}\) with weight \(\varphi(n/g)/\varphi(n)\), and this weight depends only on which divisors
of \(g\operatorname{rad}(g)\) divide \(n\). That dependence makes every coefficient of the expansion periodic in
\(n\) (<a href="details.html#periodic">details</a>).</p>
</section>

<section id="proof">
<h2>4. Why the proof works</h2>
<p>The proof turns the construction of Section&nbsp;3 into an exact count, in four steps. The preprint
(Sections&nbsp;2&ndash;4 and Appendix&nbsp;A) gives the estimates and complete arguments; the
@@L_OUTLINE@@ summarizes them.</p>
<h3>Records in a quotient</h3>
<p>Fix a divisor \(g\) of \(n\), put \(q=n/g\), and represent each residue modulo \(q\) by its
<em>weight</em> in \((-q/2,q/2]\). A <em>record</em> describes an atom by an orientation (a unit modulo \(q\)), a
zero-sum-free multiset in the kernel of \(C_n\to C_q\), a colored partition of the negative weights, whose total
\(b\) is the <em>defect</em>, and a \(g\)-colored partition of the positive weights. The localization lemma
(Lemma&nbsp;2.1) states that, to any fixed order, \(a(n)\) equals a count of records with \(g\le K+1\) and
bounded defect. Each unit of defect forbids parts of the positive partition, and each such exclusion costs a
factor of order \(\sqrt q\); at a given order only finitely many defects matter.</p>
<h3>Records are colored partitions</h3>
<p>Once the kernel and the negative parts are fixed, finitely many choices remain for them, and the positive
parts form a \(g\)-colored partition that avoids finitely many forbidden subsums. The count is then a finite
combination of shifted values \(P_g(q+s)\) of the \(g\)-colored partition function. Expanding the shift around
\(1\) rewrites it in forward differences \(\Delta^jP_g(q)\). Two scalings fix the order of each term: \(P_g(n/g)\)
has the exponential growth of \(p(n)\) but is smaller by \(n^{-(g-1)/4}\), and each difference costs another
\(n^{-1/2}\). A term with \(g\) colors and \(j\) differences enters at relative order \(n^{-(g-1+2j)/4}\), and
the order-\(K\) formula keeps the terms with \(g-1+2j\le K\).</p>
<h3>The exceptional atoms</h3>
<p>Most of the proof bounds the remaining atoms. Section&nbsp;3 of the preprint treats four
kinds:</p>
<ul>
<li><em>Atoms without a good quotient.</em> A Fourier argument finds a quotient in which all but a few
occurrences lie near zero (Lemma&nbsp;3.1). A typical colored partition has so many subset sums that minimality
then forces the rest of the atom into the shape of a record.</li>
<li><em>Atypical partitions.</em> Explicit partition estimates show that partitions without this property are
rare.</li>
<li><em>Repeated records.</em> Atoms with more than one record are negligible to every fixed order.</li>
<li><em>Atoms concentrated in a proper subgroup.</em> Induction on \(n\) bounds them by
\(n^{-A}e^{\pi\sqrt{2n/3}}\) for every fixed \(A\).</li>
</ul>
<h3>Arithmetic and sharpness</h3>
<p>After division by \(M(n)\), the row of a divisor \(g\) carries the weight \(\varphi(n/g)/\varphi(n)\), and
an expansion in \(x=n^{-1/4}\) produces periodic coefficients. The passage from the array \(c_{g,j}\) to these
coefficients is triangular with a positive diagonal. The first divisor that an order-\(K\) formula omits,
\(g=K+2\), therefore leaves a nonconstant periodic term in the error that no other term cancels, and every
remainder exponent is sharp.</p>
<p>The analytic input is classical: Hardy&ndash;Ramanujan, Rademacher, Meinardus, and the large-argument
expansion of Bessel functions. The preprint rederives it along a single arc to obtain explicit constants and
uniformity in the number of colors (Appendix&nbsp;A).</p>
</section>

<section id="exact">
<h2>5. Exact values and numerical comparison</h2>
<p>An exact enumeration, independent of the asymptotic analysis, gives \(a(n)\) for @@COVERAGE@@.
@@PENDING@@A value is <em>verified</em> when the production value agrees with at least one independent source,
and <em>single-source</em> when one production program produced it and no independent check has reproduced it.
@@VERIFICATION@@ The independent sources are brute force (\(n\le57\)), a residue dynamic
program that shares no code with the search (\(n\le60\)), the OEIS (\(n\le39\)), a second canonical rule, CPU
against GPU programs (\(n\le113\)), and the subgroup chain against the orbit search on composite \(n\) from
\(114\) to \(140\) and at \(142, 146, 158, 166, 178\). Lean proves the reductions that the programs use; the
values are program outputs and lie outside the formal proof.</p>
@@REP@@
<p class="more"><a href="table.html">All values with their sources</a> &middot;
@@L_CSV@@ &middot; <a href="plot.html">numerical comparison</a> &middot; @@L_METHOD@@</p>

@@FIG@@

<h3>Why the approximations are inaccurate at these \(n\)</h3>
@@ERRTEXT@@
<p>The exact ratio \(a(n)/\varphi(n)p(n)\) itself ranges from @@RAMIN@@ (\(n=@@RAMINN@@\)) to @@RAMAX@@
(\(n=@@RAMAXN@@\)), so at these \(n\) the lower-order terms are as large as the leading term. Theorem&nbsp;1.2
fixes \(K\) and lets \(n\to\infty\); it gives no bound at a particular \(n\). Two facts make the omitted
terms large in this range. The expansion variable \(n^{-1/4}\) is still about @@XSMALL@@ at \(n=@@NMAX@@\). And the
coefficients grow fast with the divisor: the row of \(g\) enters \(a(n)/M(n)\) with diagonal coefficient
\(b_{g,0}=c_{g,0}\,g^{(g+2)/2}24^{-(g-1)/4}\), which rises from \(1\) at \(g=1\) to about @@B9@@ at \(g=9\).
A numerical estimate in @@L_NOTES@@ puts the scaled coefficient of the first omitted term near
\(1.6\times10^4\). The truncated expansion becomes accurate once \(n^{1/4}\) is large compared with such numbers.</p>
</section>

<section id="expansion">
<h2>6. The general expansion</h2>
<p>Section&nbsp;3 showed how the subgroup of order \(g\) contributes through \(g\)-colored partitions of
\(n/g\). The general expansion sums these contributions over the divisors \(g\le K+1\) of \(n\) and refines
each by forward differences. For \(g\ge1\) let \(P_g\) count \(g\)-colored partitions,</p>
@@D_PG@@
<p>and write \(\Delta f(m)=f(m+1)-f(m)\). For an integer \(K\ge0\) put \(\ell=K+1\) and
\(d_g=\lfloor(\ell-g)/2\rfloor\) for \(1\le g\le\ell\). Given an array \(c_{g,j}\) and a family of functions
\(U_g\), set</p>
@@D_TK@@
<p>The first approximation is \(E_K(n)=\mathcal T_K(P;n)\). The second, \(F_K(n)=\mathcal T_K(B;n)\), replaces
each \(P_g\) by an elementary function \(B_g\) (defined below) and uses only totients, exponentials and square
roots.</p>
<div class="thm"><p><strong>Theorem 1.2</strong> (divisor expansion). There is one array of rational numbers
\(c_{g,j}\), independent of \(K\), such that for every fixed integer \(K\ge0\) and either \(U=E_K\) or
\(U=F_K\),</p>
@@D_EXP@@
<p>For each choice the relative error is \(O_K(n^{-(K+1)/4})\) and is not \(o(n^{-(K+1)/4})\) as \(n\) tends to
infinity through all integers. If \(N_g\) counts multisets in \(C_g\) having no nonempty zero-sum submultiset,
including the empty multiset, then</p>
@@D_CG@@</div>
<p>The divisor \(g\) contributes only when \(g\mid n\), first at relative order \(n^{-(g-1)/4}\). At \(K=0\)
the sum is \(\varphi(n)p(n)\). At \(K=1\) it acquires the term \(\varphi(n/2)P_2(n/2)\) on even \(n\), the
family of Section&nbsp;3.</p>
<details>
<summary>The elementary functions \(B_g\)</summary>
<p>Put \(T=24m-g\) and \(X=\pi\sqrt{gT}/6\) for \(T>0\), and define</p>
@@D_BESSEL@@
<p>Set \(B_{g,d}(m)=0\) for \(24m\le g\), and use \(B_g=B_{g,d_g}\). The polynomial factor is the classical
large-argument expansion of the Bessel function \(I_{(g+2)/2}\).</p>
</details>
<details>
<summary>The coefficients for \(K=8\) (Table&nbsp;1)</summary>
<p>Use row \(g\) only when \(g\mid n\); a blank lies beyond the cutoff \(d_g\). The script
@@L_ROWS@@ <code>--order 8</code> reproduces the table, and Lean proves it.</p>
@@COEF@@
<p>For a prime \(p_0>9\) only the first row occurs:</p>
@@D_EP0@@
</details>
<details>
<summary>Periodic coefficients (Theorem&nbsp;4.1)</summary>
<p>Write \(x=n^{-1/4}\). There is a unique sequence of periodic real functions \(C_k\) on the positive
integers such that, for every fixed \(K\ge0\),</p>
@@D_PERIOD@@
<p>Here \(C_0=1\) and every \(C_k\) with \(k\ge1\) is nonconstant. Put \(L_*=\operatorname{lcm}(1,\ldots,K+1)\)
and \(Q=L_*\operatorname{rad}(L_*)\). The least common period through degree \(K\) is \(Q\), and</p>
@@D_GCD@@
</details>
<p class="more">The <a href="details.html">mathematical details</a> page collects the localization lemma, the
weights and arithmetic profiles, remainders on progressions, the effective estimate and the adaptive choice of
order.</p>
</section>

<section id="effective">
<h2>7. Effective bounds and limitations</h2>
<p>Take \(K=8\) and abbreviate \(E=E_8\), \(F=F_8\). Both relative errors are \(O(n^{-9/4})\), and neither is
\(o(n^{-9/4})\). The preprint also proves an explicit version.</p>
<div class="thm"><p><strong>Theorem 1.3</strong> (effective bound). If \(@@THRESH@@\), then \(a(n)>0\) and</p>
@@D_EFF@@</div>
<p>Theorem&nbsp;1.3 is the strongest explicit result. Five kinds of statement about it need to be kept
apart.</p>
<dl class="scope">
<dt>Asymptotic validity</dt>
<dd>Theorem&nbsp;1.2 holds for every fixed \(K\), with implied constants that depend on \(K\) and are not
computed.</dd>
<dt>Proven sufficient threshold</dt>
<dd>The proof guarantees the bound of Theorem&nbsp;1.3 for every \(n\ge\lceil\exp(4\,900\,200)\rceil\), a number
with @@DIGITS@@ decimal digits. The size comes from one geometric step, the construction of an interval of
subset sums; that step alone forces \(\log n>4\,891\,820\) (Appendix&nbsp;B of the preprint).</dd>
<dt>Observed numerical behavior</dt>
<dd>At the computed orders the errors are far above \(1/(4n^2)\): for \(@@NFROM@@\le n\le@@NMAX@@\) both lie
between @@OBSLO@@ and @@OBSHI@@ (<a href="#exact">Section&nbsp;5</a>).</dd>
<dt>Unknown optimal threshold</dt>
<dd>The least \(n_0\) from which the bound holds for all \(n\ge n_0\) is unknown. For the weaker target
\(1/n^2\), an interval computation outside Lean shows that \(E\) and \(F\) cannot both reach it at
\(n=3\,682\,113\,048\,184\); a threshold for that target, and so for Theorem&nbsp;1.3, must exceed this \(n\).
Lean proves the general test (<code>Low.obstruction</code>). A leading-term extrapolation suggests a scale near
\(7.86\times10^{16}\), which is neither a sufficient nor a necessary threshold (@@L_NOTES@@).</dd>
<dt>Relative approximation and exact values</dt>
<dd>A relative error \(\varepsilon\) recovers \(a(n)\) by rounding only when \(@@ROUND@@\). Since \(a(n)\) grows
like \(e^{\pi\sqrt{2n/3}}\), this needs relative precision \(e^{-\pi\sqrt{2n/3}}\) up to a power of \(n\), which
no fixed \(K\) provides. A natural adaptive choice of order fails to round correctly at infinitely many primes
(Proposition&nbsp;5.2).</dd>
<dt>What the bound gives</dt>
<dd>In its range the bound determines leading digits and the number of digits. For
\(n=11^{4\,000\,000}\), an interval computation based on \(F\) gives the first 25 digits of \(a(n)\),
\(3024881436079007295439796\), and its exact number of digits, itself a number with \(2\,082\,786\) digits. Lean
proves the scaled formula and that this \(n\) lies in the range; the interval computation is outside Lean
(@@L_DEMO@@).</dd>
</dl>
</section>

<section id="lean">
<h2>8. Formal verification and reproducibility</h2>
<p>The Lean project (Lean 4.19.0, Mathlib v4.19.0) proves the principal theorems, including the explicit
threshold, and Corollary&nbsp;1.4. The axiom audit of the @@DECLS@@ theorem declarations in @@MODS@@ project
modules finds only <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>. The
fixed-order statements use Mathlib's <code>=O[atTop]</code> and <code>=o[atTop]</code>, so their constants
exist but are not explicit; Theorem&nbsp;1.3 is explicit. All names below are in the namespace
<code>A002956</code>.</p>
@@LEANTABLE@@
<p>To check the proofs, install elan and run in <code>lean/</code>:</p>
<pre><code>lake exe cache get
LEAN_NUM_THREADS=1 lake build A002956
lake env lean -j1 -DElab.async=false Audit.lean</code></pre>
<p>To recompute the exact values, run <code>make cpu</code> and <code>./reproduce.sh small</code> in
<code>enumeration/</code> (about 15&ndash;25 minutes on four CPU threads); <code>./reproduce.sh full</code>
recomputes every \(n\le@@NMAX@@\) and needs GPU-days.</p>
<p>Outside the formal proof: the values in @@L_CSV@@ and the enumeration programs, the interval computation at
\(n=11^{4\,000\,000}\), the threshold diagnostics in <code>asymptotics/practical/</code>, and the numerical
comparison on this site. The <a href="reproduce.html">verification and reproduction</a> page has the full
statement map and instructions; the repository's @@L_FORMAL@@ lists every proved statement.</p>
</section>

<section id="related">
<h2>9. Related work and further reading</h2>
<p><em>Indecomposable solutions.</em> Reading \(x_i\) as the multiplicity of the residue \(i\) identifies the
indecomposable solutions of \(x_1+2x_2+\cdots+(n-1)x_{n-1}\equiv0\pmod n\) with the atoms of \(C_n\) other
than \(\{0\}\); their number is \(\ell(n)=a(n)-1\). Dixmier, Erd&#337;s and Nicolas [DEN] studied it in
connection with invariants of binary forms and proved</p>
@@D_DEN@@
<p>Theorem&nbsp;1.1 replaces this lower bound by an equivalent, \(\ell(n)\sim\varphi(n)p(n)\).</p>
<p><em>Pommerening's questions.</em> Pommerening [Pom] proved upper bounds for \(\ell(n)\) and asked four
questions about its size (&sect;7). Corollary&nbsp;1.4 of the preprint derives from Theorem&nbsp;1.1 that</p>
@@D_COR@@
<p>Hence Questions 2, 3 and 4 have affirmative answers, and Question&nbsp;1 (is \(\ell(n)\ge n\,p(n)\) for
\(n&gt;30\)?) has a negative answer: \(\ell(n)&lt;n\,p(n)\) for all sufficiently large even \(n\). In the exact
table, the orders \(30&lt;n\le@@NMAX@@\) with \(\ell(n)&lt;n\,p(n)\) are \(n=@@Q1@@\) (@@Q1S@@); these are
numerical observations, not part of the proof.</p>
<p><em>Long atoms and prime moduli.</em> Ponomarenko [Pon] proved that exactly \(\varphi(n)p_k(n)\) atoms
have length \(k\) when \(n\ge10\) and \(k&gt;2n/3\), where \(p_k(n)\) counts partitions of \(n\) into \(k\)
parts; Cziszter, Domokos and Geroldinger [CDG] extended this to \(n\ge3\) and
\(\lfloor n/2\rfloor+2\le k\le n\). These lengths contribute a negligible fraction of \(a(n)\). For prime moduli and bounded multiplicities, Nguyen and Vu [NV] estimated the number of
zero-sum-free sequences on the exponential scale.</p>
<p><em>Analytic input.</em> The partition asymptotics are due to Hardy and Ramanujan [HR], Rademacher [Rad] and
Meinardus [Mei]; Iskander, Jain and Talvola [IJT] give an exact formula for colored partitions.</p>
<p><em>What is new.</em> The preprint states: &ldquo;To our knowledge, Theorem&nbsp;1.1 is the first
asymptotic equivalent for \(a(n)\) or \(\ell(n)\), and the expansion and its periodic coefficients are new; the
search described above supports, but cannot prove, this statement.&rdquo; The search covered works citing
[DEN] and [Pom] and the OEIS entries in December 2026. The new work is in the counting: a localization valid for
atoms of every length and modulus, control of omitted and repeated records, and the arithmetic of the divisor
expansion.</p>
@@REFS@@
<p class="more">Further reading: @@L_PRE@@ &middot; @@L_SUPP@@ &middot; @@L_OUTLINE@@ &middot;
@@L_FORMAL@@ &middot; <a href="details.html">mathematical details</a>.</p>
</section>
"""
    e_lo = min(ef["lateE"][0][0], ef["lateF"][0][0])
    e_hi = max(ef["lateE"][1][0], ef["lateF"][1][0])
    caption = (f"Exact \\(a(n)\\) (dots) and the order-8 approximations \\(E(n)\\) (squares) and \\(F(n)\\) "
               f"(crosses), divided by \\(\\varphi(n)p(n)\\), for \\(2\\le n\\le{NMAX}\\). The dashed line is "
               f"the leading term. Values outside the range 0 to 6 are omitted; "
               f"<a href=\"plot.html\">the comparison page</a> lists them.")
    body = fill(
        T,
        L_PRE=link("paper/A002956-preprint.pdf", "Preprint (PDF)"),
        L_PRE_TITLE=link("paper/A002956-preprint.pdf", "<em>" + PAPER_TITLE + "</em>"),
        L_LEAN=lean_link, REPO=E_(REPO_ROOT_URL), DATE=E_(PAPER_DATE), FIRST=first_terms,
        D_LEAD=disp(check("leading", "a(n)\\sim\\ph(n)p(n)") + "\\qquad (n\\to\\infty)."),
        D_M=disp(tex("M(n), kappa", "c=\\pi\\sqrt{2/3},\\qquad Z(n)")),
        D_DUP=disp(tex("repetitions I(n)", "0\\le \\ph(n)p(n)-I(n)")),
        D_FIRST=disp(tex("Theorem 1.1", "\\frac{a(n)}{H(n)}")),
        KAPPA=f"{(32 / 3) ** 0.25:.3f}",
        L_OUTLINE=link("PROOF-OUTLINE.md", "proof outline"),
        COVERAGE=coverage_html(S)[0], PENDING=coverage_html(S)[1], VERIFICATION=coverage_html(S)[2],
        REP=rep_table(values, ap, [6, 10, 20, 39, 50, 64, 90, 100, 128, 150, 179, 199, 200, 201]),
        L_CSV=link("data/values.csv", "values.csv"), L_METHOD=link("enumeration/METHOD.md", "method"),
        FIG=plot_figure(caption), ERRTEXT=error_text(ef),
        RAMIN=f"{ef['ra_min'][0]:.2f}", RAMINN=ef["ra_min"][1],
        RAMAX=f"{ef['ra_max'][0]:.2f}", RAMAXN=ef["ra_max"][1],
        XSMALL=f"{NMAX ** -0.25:.2f}", NMAX=NMAX, B9=f"{diag_b()[9]:,.0f}",
        L_NOTES=link("asymptotics/practical/NOTES.md", "the threshold diagnostics"),
        D_PG=disp(tex("P_g", "P_g(m)=[z^m]\\prod")),
        D_TK=disp(tex("T_K (1.1)", "\\mathcal T_K(U;n)=", "\\end{equation}")),
        D_EXP=disp(tex("Theorem 1.2 (1.3)", "a(n)-U(n)=O_K\\bigl(", "\\end{equation}")),
        D_CG=disp(tex("c_{g,0}, c_{g,1}", "c_{g,0}=N_g/g,\\qquad c_{g,1}=1")),
        D_BESSEL=disp(tex("S_g, beta, B (1.2)", "\\begin{aligned}\n S_g(m)", "\\end{aligned}", True)),
        L_ROWS=link("lean/verify_rows.py", "<code>lean/verify_rows.py</code>"),
        COEF=coef_table(),
        D_EP0=disp(tex("E(p_0)", "E(p_0)=(p_0-1)")),
        D_PERIOD=disp(tex("Theorem 4.1 (4.2)", "\\frac{a(n)}{M(n)}=\\sum_{k=0}^K", "\\end{equation}")),
        D_GCD=disp(tex("Theorem 4.1 gcd", "(C_0(n),\\ldots,C_K(n))=(C_0(m)")),
        THRESH=check("Theorem 1.3 threshold", "n\\ge\\ceil{\\exp(4\\,900\\,200)}").replace(
            "\\ceil{\\exp(4\\,900\\,200)}", "\\lceil\\exp(4\\,900\\,200)\\rceil"),
        D_EFF=disp(tex("Theorem 1.3", "\\frac{\\max\\{|a(n)-E(n)|")),
        DIGITS=f"{math.floor(4900200 / math.log(10)) + 1:,}",
        NFROM=ef["n_from"], OBSLO=pct(e_lo), OBSHI=pct(e_hi),
        ROUND=check("rounding", "\\e a(n)<1/2").replace("\\e", "\\varepsilon"),
        L_DEMO=link("asymptotics/demo/README.md", "leading digits and digit count"),
        DECLS=macro("AuditDecls"), MODS=macro("AuditModules"),
        LEANTABLE=lean_table(HEADLINE),
        L_FORMAL=link("FORMALIZATION.md", "formalization map"),
        D_DEN=disp(tex("DEN lower bound", "\\liminf_{n\\to\\infty}\\ \\ell(n)").rstrip(",") + "."),
        D_COR=disp(tex("Corollary 1.4", "\\ell(n)=O\\bigl(n\\,p(n)\\bigr)")),
        Q1=", ".join(map(str, q1["bad"])) or "\\text{none}",
        Q1S=("all of them single-source" if q1["bad"] and len(q1["single"]) == len(q1["bad"]) else
             f"{len(q1['single'])} of them single-source"),
        REFS=references(),
        L_SUPP=link("paper/A002956-reference.pdf", "supplement (PDF)"),
    )
    title = "Minimal Zero-Sum Multisets in Cyclic Groups"
    return page("index.html", title, f"<h1>{title}</h1>\n" + body, h1=False)


# (claim, preprint reference, Lean names, file)
HEADLINE = [
    (r"\(a(n)\sim\varphi(n)p(n)\sim M(n)\)", "Thm 1.1", ["leading_equivalents"], "Unconditional.lean"),
    ("First correction by \\(n\\bmod 4\\), and its sharpness", "Thm 1.1",
     ["SecondOrder.first_estimate", "SecondOrder.first_sharp"], "SecondOrder.lean"),
    ("Expansion to every fixed order, both formulas", "Thm 1.2", ["Deep.expansion", "Deep.all_orders"],
     "DeepExpansion.lean, DeepTheorem.lean"),
    ("Sharpness at every order, both formulas", "Thm 1.2", ["Power.optimal"], "PowerOptimal.lean"),
    ("One coefficient array; \\(c_{g,1}=1\\); \\(g\\,c_{g,j}\\in\\mathbb Z\\)", "Thm 1.2",
     ["Deep.stable", "Deep.linear_coeff", "Deep.den_dvd"], "DeepCoefficients.lean, DeepFirst.lean"),
    ("Table 1 and the functions \\(E\\), \\(F\\)", "&sect;1.2",
     ["Deep.coeff_nine", "Deep.recover_E", "Deep.recover_F"], "DeepRecovery.lean"),
    ("Periodic coefficients, least period \\(Q\\), gcd classes", "Thm 4.1",
     ["Power.canonical", "Power.Local.common_period_iff", "Power.Local.prefix_gcd_iff"],
     "PowerMain.lean, PowerCoefficients.lean, ProgressionGcd.lean"),
    ("Effective bound: \\(a(n)>0\\) and error \\(&lt;1/(4n^2)\\) for \\(n\\ge\\lceil\\exp(4\\,900\\,200)\\rceil\\)",
     "Thm 1.3", ["strict_bounds_reduced"], "TrimTheorem.lean"),
    ("Intermediate bound \\(\\le2e^{110400}n^{-9/4}\\) for \\(\\log n\\ge4\\,900\\,200\\), and the step to "
     "\\(1/(4n^2)\\)", "Thm 1.3", ["Trim.relative", "Trim.slack"], "TrimLocal.lean"),
    ("Pommerening's questions", "Cor 1.4",
     ["Pommerening.ell_isBigO", "Pommerening.ell_isBigO_exp", "Pommerening.ell_two_pow_ratio"],
     "Pommerening.lean"),
]
COMPONENTS = [
    ("Localization", "Lemma 2.1", ["Deep.localization", "Deep.global_bound"], "DeepLocalization.lean"),
    ("Duplicate unit images of partitions", "&sect;1, supp. &sect;1.1",
     ["Effective.indexOne_bounds", "Effective.lower_power"], "Effective.lean, EffectivePower.lean"),
    ("\\(E\\), \\(F\\) have relative error \\(O(n^{-9/4})\\)", "&sect;1.2", ["relative_errors"],
     "Unconditional.lean"),
    ("... and neither is \\(o(n^{-9/4})\\)", "&sect;1.2", ["Deep.individual_sharpness", "Deep.progression_jump"],
     "DeepSharp.lean"),
    ("Least period of a weight sum", "Lemma 4.2", ["Power.periodic_sum_iff"], "PowerArithmetic.lean"),
    ("Eight rows meet \\(1/n^2\\) exactly when \\(9\\nmid n\\)", "&sect;4.2", ["SecondOrder.eight_target_iff"],
     "SecondOrderNine.lean"),
    ("Adaptive order", "Prop 5.1", ["Adaptive.sound", "Adaptive.rational", "Adaptive.joint"], "Adaptive.lean"),
    ("Rounding obstruction", "Prop 5.2", ["Rounding.odd", "Rounding.accepted", "Rounding.infinitely_often"],
     "Parity.lean, Rounding.lean"),
    ("Scaled formula at \\(11^k\\); the demo input lies in the range", "&sect;5.1",
     ["Low.stable_eleven", "Trim.scaled", "Trim.demo_range"], "LowStable.lean, TrimTheorem.lean"),
    ("Test that rules out a common \\(1/n^2\\) threshold at a given \\(n\\)", "diagnostics", ["Low.obstruction"],
     "LowObstruction.lean"),
    ("Reductions used by the enumeration", "&sect;6", ["DeepExact.correct", "FastExact.correct",
     "Memo.split_map", "Prefix.unique_split", "Prefix.merge", "Ratio.prime_weighted"], "several"),
]


def lean_table(rows):
    trs = "\n".join(
        f"<tr><td>{c}</td><td>{ref}</td><td>{'<br>'.join('<code>' + n + '</code>' for n in names)}</td>"
        f"<td class=\"file\">{E_(f)}</td></tr>" for c, ref, names, f in rows)
    return ('<div class="scroll"><table class="lean"><thead><tr><th>statement</th><th>preprint</th>'
            '<th>Lean declaration</th><th>file</th></tr></thead><tbody>\n' + trs + "\n</tbody></table></div>")


REFS = [
    ("CDG", "K. Cziszter, M. Domokos and A. Geroldinger, The interplay of invariant theory with multiplicative "
     "ideal theory and with arithmetic combinatorics, in <em>Multiplicative Ideal Theory and Factorization "
     "Theory</em>, Springer, 2016, 43&ndash;95.", "https://doi.org/10.1007/978-3-319-38855-7_3"),
    ("DEN", "J. Dixmier, P. Erd&#337;s and J.-L. Nicolas, Sur le nombre d&rsquo;invariants fondamentaux des "
     "formes binaires, <em>C. R. Acad. Sci. Paris S&eacute;r. I Math.</em> 305 (1987), 319&ndash;322.",
     "https://users.renyi.hu/~p_erdos/1987-30.pdf"),
    ("HR", "G. H. Hardy and S. Ramanujan, Asymptotic formulae in combinatory analysis, <em>Proc. London Math. "
     "Soc. (2)</em> 17 (1918), 75&ndash;115.", "https://doi.org/10.1112/plms/s2-17.1.75"),
    ("IJT", "J. Iskander, V. Jain and V. Talvola, Exact formulae for the fractional partition functions, "
     "<em>Res. Number Theory</em> 6 (2020), Paper No. 20.", "https://doi.org/10.1007/s40993-020-00195-0"),
    ("Mei", "G. Meinardus, Asymptotische Aussagen &uuml;ber Partitionen, <em>Math. Z.</em> 59 (1954), "
     "388&ndash;398.", "https://doi.org/10.1007/BF01180268"),
    ("NV", "H. H. Nguyen and V. H. Vu, Classification theorems for sumsets modulo a prime, <em>J. Combin. "
     "Theory Ser. A</em> 116 (2009), 936&ndash;959.", "https://doi.org/10.1016/j.jcta.2008.12.002"),
    ("OEIS", "OEIS Foundation Inc., The On-Line Encyclopedia of Integer Sequences, A002956 and A096337.",
     "https://oeis.org/A002956"),
    ("Pom", "K. Pommerening, The indecomposable solutions of linear congruences, arXiv:1703.03708v3 (2018).",
     "https://arxiv.org/abs/1703.03708"),
    ("Pon", "V. Ponomarenko, Minimal zero sequences of finite cyclic groups, <em>Integers</em> 4 (2004), A24.",
     "https://math.colgate.edu/~integers/e24/e24.pdf"),
    ("Rad", "H. Rademacher, On the partition function \\(p(n)\\), <em>Proc. London Math. Soc. (2)</em> 43 (1937), "
     "241&ndash;254.", "https://doi.org/10.1112/plms/s2-43.4.241"),
]


def references():
    for _key, _text, url in REFS:  # every reference must be in the preprint's bibliography
        if url not in PRE:
            sys.exit(f"build.py: reference {url} is not in the preprint")
    return ('<ol class="refs">\n' + "\n".join(
        f'<li id="ref-{k}"><span class="key">[{k}]</span> <a href="{u}">{t}</a></li>' for k, t, u in REFS)
        + "\n</ol>")


def details_html():
    T = r"""
<p>The definitions and secondary statements behind the <a href="index.html">overview</a> follow the preprint
@@L_PRE@@, which contains every proof; numbers refer to the preprint. Throughout,
\(n\) is the order of the cyclic group, \(\varphi\) is Euler's totient and \(p\) the partition function.</p>
<nav class="toc" aria-label="Contents"><ol>
<li><a href="#approx">The two approximations</a></li>
<li><a href="#theorem">The divisor expansion and its coefficients</a></li>
<li><a href="#local">The localization lemma</a></li>
<li><a href="#periodic">Weights and periodic coefficients</a></li>
<li><a href="#progressions">Remainders on progressions</a></li>
<li><a href="#effective">The effective estimate</a></li>
<li><a href="#adaptive">Growing order and exact recovery</a></li>
<li><a href="#digits">Leading digits at \(n=11^{4\,000\,000}\)</a></li>
</ol></nav>

<section id="approx">
<h2>1. The two approximations</h2>
<p>For \(g\mid n\) write \(q=n/g\). A part of a partition of \(q\) lifts to \(C_n\) in \(g\) ways, which leads
to the \(g\)-colored partition function</p>
@@D_PG@@
<p>Write \(\Delta f(m)=f(m+1)-f(m)\) and \(\Delta^0f=f\). For an integer \(K\ge0\) put \(\ell=K+1\) and
\(d_g=\lfloor(\ell-g)/2\rfloor\) for \(1\le g\le\ell\). Given an array \(c_{g,j}\) and a family of functions
\(U_g\), set</p>
@@D_TK@@
<p>The first approximation is \(E_K(n)=\mathcal T_K(P;n)\). For the second, put \(T=24m-g\) and
\(X=\pi\sqrt{gT}/6\) for \(T>0\), and define</p>
@@D_BESSEL@@
<p>Set \(B_{g,d}(m)=0\) for \(24m\le g\) and use \(B_g=B_{g,d_g}\) to obtain \(F_K(n)=\mathcal T_K(B;n)\). For
fixed \(K\) this formula uses a bounded number of totients and elementary functions. The cutoff \(d_g\) keeps
exactly the differences with \(g-1+2j\le K\).</p>
</section>

<section id="theorem">
<h2>2. The divisor expansion and its coefficients</h2>
<div class="thm"><p><strong>Theorem 1.2</strong> (divisor expansion). There is one array of rational numbers
\(c_{g,j}\), independent of \(K\), such that for every fixed integer \(K\ge0\) and either \(U=E_K\) or
\(U=F_K\),</p>
@@D_EXP@@
<p>For each choice the relative error is \(O_K(n^{-(K+1)/4})\) and is not \(o(n^{-(K+1)/4})\) as \(n\) tends to
infinity through all integers. If \(N_g\) counts multisets in \(C_g\) having no nonempty zero-sum submultiset,
including the empty multiset, then</p>
@@D_CG@@</div>
<p>Section&nbsp;2 of the preprint computes every entry by a finite construction, and
@@L_ROWS@@ carries it out. For \(K=8\), abbreviated \(E=E_8\) and \(F=F_8\), the array is Table&nbsp;1. Use a row
only when \(g\mid n\); a blank lies beyond the cutoff \(d_g\).</p>
@@COEF@@
<p>For a prime \(p_0>9\) only the first row occurs, so five ordinary partition values suffice:</p>
@@D_EP0@@
<p>Both relative errors of \(E\) and \(F\) are \(O(n^{-9/4})\) and neither is \(o(n^{-9/4})\).</p>
</section>

<section id="local">
<h2>3. The localization lemma</h2>
<p>For \(n=gq\), the <em>weight</em> of a residue in \(C_n\) is its representative modulo \(q\) in
\((-q/2,q/2]\); its <em>color</em> distinguishes the \(g\) lifts of that representative. The <em>defect</em> of a
multiset is the total magnitude of its negative weights. Let \(L_{g,b}(q)\) count the atoms of total weight
\(q\) and defect \(b\), put \(R(n)=\varphi(n)p(n)n^{-\ell/4}\) with \(\ell=K+1\), and set</p>
@@D_RB@@
<div class="thm"><p><strong>Lemma 2.1</strong> (localization). For fixed \(K\ge0\) we have
\(a(n)=L(n)+O_K(R(n))\), where</p>
@@D_LOC@@</div>
<p>Each atom counted by \(L_{g,b}(q)\), with a unit modulo \(q\) lifted to \(C_n\), is a <em>record</em>.
Section&nbsp;3 of the preprint proves the lemma by bounding the atoms that the records omit and the atoms that
they represent more than once.</p>
</section>

<section id="periodic">
<h2>4. Weights and periodic coefficients</h2>
<p>Write \(x=n^{-1/4}\) and</p>
@@D_W@@
<p>where \(\operatorname{rad}(g)\) is the product of the distinct primes dividing \(g\). By the totient formula
\(D_g\) is a period of \(w_g\).</p>
<div class="thm"><p><strong>Theorem 4.1</strong> (periodic coefficients). There is a unique sequence of periodic
real functions \(C_k\) on the positive integers such that, for every fixed \(K\ge0\),</p>
@@D_PERIOD@@
<p>Here \(C_0=1\) and every \(C_k\) with \(k\ge1\) is nonconstant. Put \(L_*=\operatorname{lcm}(1,\ldots,K+1)\)
and \(Q=L_*\operatorname{rad}(L_*)\). The least common period through degree \(K\) is \(Q\), and</p>
@@D_GCD@@</div>
<p>The coefficient \(C_k\) is a combination of the weights \(w_g\) with \(g-1+2j=k\). Its diagonal entries are
\(b_{g,0}=c_{g,0}\,g^{(g+2)/2}24^{-(g-1)/4}>0\); for \(K=8\):</p>
@@BDIAG@@
<p>The first two give \(C_0=1\) and \(C_1=\kappa w_2\), which is Theorem&nbsp;1.1. Over \(n\le N\), as
\(N\to\infty\), the values \(0,\kappa/2,\kappa\) of \(C_1\) occur with frequencies \(1/2,1/4,1/4\). At \(K=8\)
and \(K=9\) the period is \(529\,200=2^43^35^27^2\), but there are only \(180\) coefficient vectors, one for each
divisor.</p>
</section>

<section id="progressions">
<h2>5. Remainders on progressions</h2>
<p>The sharpness statements are global: the remainder is not \(o(n^{-(K+1)/4})\) as \(n\) runs through all
positive integers. On particular progressions the error can be smaller; on odd \(n\), for example, the case
\(K=0\) has relative error \(O(n^{-1/2})\). Deleting only the ninth row of \(F\) gives a function
\(F_{&lt;9}\) with</p>
@@D_F9@@
<p>For all sufficiently large \(n\), the eight-row truncation therefore has relative error below \(1/n^2\) exactly
when \(9\nmid n\) (Lean: <code>SecondOrder.eight_target_iff</code>). Section&nbsp;11.4 of the
@@L_SUPP@@ gives the least period on any arithmetic progression.</p>
</section>

<section id="effective">
<h2>6. The effective estimate</h2>
<div class="thm"><p><strong>Theorem 1.3</strong> (effective bound). If \(n\ge\lceil\exp(4\,900\,200)\rceil\), then
\(a(n)>0\) and</p>
@@D_EFF@@</div>
<p>Appendix&nbsp;B of the preprint proves it. The large sufficient threshold arises in constructing an interval
of subset sums: the readiness conditions of that step alone force \(\log n>4\,891\,820\). The least threshold
is unknown. In Lean, <code>strict_bounds_reduced</code> states the conclusion \(a(n)>0\) and the strict bound
\(&lt;1/(4n^2)\) for \(n\ge\lceil\exp(4\,900\,200)\rceil\); <code>Trim.relative</code> states the intermediate
bound \(2e^{110400}n^{-9/4}\) for \(\log n\ge4\,900\,200\) (the hypothesis <code>Trim.Huge</code>, implied by
the ceiling bound through <code>Trim.of_ceiling</code>), and <code>Trim.slack</code> derives the strict bound
from it.</p>
</section>

<section id="adaptive">
<h2>7. Growing order and exact recovery</h2>
<p>The constants in Theorem&nbsp;1.2 depend on \(K\), so one cannot substitute a growing function of \(n\) for
\(K\). The preprint compares each new estimate with earlier ones instead.</p>
<div class="thm"><p><strong>Proposition 5.1.</strong> Let \(B(n)\) be any nonnegative integer cap tending to
infinity. Test \(j=0,1,\ldots,B(n)\) in order, accepting \(j\) if</p>
@@D_TEST@@
<p>Stop at the first failure and write \(J(n)\) for the last accepted order. Then \(J(n)\to\infty\) and for every
fixed real \(\alpha\),</p>
@@D_ADAPT@@</div>
<p>Small relative error does not settle rounding.</p>
<div class="thm"><p><strong>Proposition 5.2.</strong> If \(p\ge256\) is prime and \(p\equiv1\pmod4\), then every
accepted order \(j\) at input \(p\) satisfies \(@@ROUNDP@@\).</p></div>
<p>The proof shows that \(a(p)\) is odd while the accepted \(E_j(p)\) lie close to an even integer. Such primes
are unbounded, so nearest-integer recovery fails for every choice of cap.</p>
</section>

<section id="digits">
<h2>8. Leading digits at \(n=11^{4\,000\,000}\)</h2>
<p>For \(n=11^k\) only the first row occurs in \(F\). Rewriting \(F(n)/Z(n)\) removes the large common
exponential, and in the range of Theorem&nbsp;1.3 an approximation of \(F(n)/Z(n)\) to relative error
\(1/(4n^2)\) gives \(a(n)\) to relative error below \(1/n^2\). At \(n=11^{4\,000\,000}\), a directed interval
computation gives the first 25 digits of \(a(n)\) as \(3024881436079007295439796\), and the number of digits
of \(a(n)\), which itself has \(2\,082\,786\) digits. Lean proves the rewritten formula, the rescaling step and
that this \(n\) lies in the range (<code>Low.stable_eleven</code>, <code>Trim.scaled</code>,
<code>Trim.demo_range</code>). The programs and their outputs are outside the formal proof: see
@@L_DEMO@@.</p>
</section>
"""
    b = diag_b()
    bdiag = ('<div class="scroll"><table class="coef"><thead><tr><th>\\(g\\)</th>'
             + "".join(f"<th>{g}</th>" for g in b) + "</tr></thead><tbody><tr><td>\\(b_{g,0}\\)</td>"
             + "".join(f'<td class="num">{v:,.3f}</td>' if v < 10 else f'<td class="num">{v:,.1f}</td>'
                       for v in b.values()) + "</tr></tbody></table></div>")
    check("b_{g,0}", "=c_{g,0}\\,g^{(g+2)/2}24^{-(g-1)/4}>0")
    check("frequencies", "$0,\\kappa/2,\\kappa$ occur with respective frequencies $1/2,1/4,1/4$")
    check("period 529200", "$529\\,200=2^4 3^3 5^2 7^2$, but there are just $180$ coefficient vectors")
    check("eight_target_iff", "the strict relative bound $1/n^2$ exactly when $9\\nmid n$")
    check("25 digits", "$3024881436079007295439796$")
    check("digit count", "$2\\,082\\,786$ digits")
    body = fill(
        T,
        L_PRE=link("paper/A002956-preprint.pdf", "<em>" + PAPER_TITLE + "</em>"),
        D_PG=disp(tex("P_g", "P_g(m)=[z^m]\\prod")),
        D_TK=disp(tex("T_K (1.1)", "\\mathcal T_K(U;n)=", "\\end{equation}")),
        D_BESSEL=disp(tex("S_g, beta, B (1.2)", "\\begin{aligned}\n S_g(m)", "\\end{aligned}", True)),
        D_EXP=disp(tex("Theorem 1.2 (1.3)", "a(n)-U(n)=O_K\\bigl(", "\\end{equation}")),
        D_CG=disp(tex("c_{g,0}, c_{g,1}", "c_{g,0}=N_g/g,\\qquad c_{g,1}=1")),
        L_ROWS=link("lean/verify_rows.py", "<code>lean/verify_rows.py</code>"),
        COEF=coef_table(),
        D_EP0=disp(tex("E(p_0)", "E(p_0)=(p_0-1)")),
        D_RB=disp(tex("r_b", "r_0=0,\\qquad r_b=")),
        D_LOC=disp(tex("Lemma 2.1 L(n)", "L(n)=\\sum_{\\substack{g\\mid n\\\\g\\le\\ell}}\\ph(q)", "\\end{equation}")),
        D_W=disp(tex("w_g, D_g", "w_g(n)=\n")),
        D_PERIOD=disp(tex("Theorem 4.1 (4.2)", "\\frac{a(n)}{M(n)}=\\sum_{k=0}^K", "\\end{equation}")),
        D_GCD=disp(tex("Theorem 4.1 gcd", "(C_0(n),\\ldots,C_K(n))=(C_0(m)")),
        BDIAG=bdiag,
        D_F9=disp(tex("F_{<9}", "n^2\\frac{a(n)-F_{<9}(n)}{a(n)}")),
        L_SUPP=link("paper/A002956-reference.pdf", "supplement"),
        D_EFF=disp(tex("Theorem 1.3", "\\frac{\\max\\{|a(n)-E(n)|")),
        D_TEST=disp(tex("Prop 5.1 test", "n^r |E_j(n)-E_{4r}(n)|\\le E_0(n)", "\\end{equation}")),
        D_ADAPT=disp(tex("Prop 5.1 conclusion", "\\frac{|a(n)-E_{J(n)}(n)|}{a(n)}=o(n^{-\\alpha})")),
        ROUNDP=check("Prop 5.2", "|a(p)-E_j(p)|>1-1/p"),
        L_DEMO=link("asymptotics/demo/README.md", "asymptotics/demo"),
    )
    return page("details.html", "Mathematical details", body)


def table_html(values, S):
    rows = []
    prev = 1
    for n in sorted(values):
        if n > prev + 1:
            gap = f"n = {prev + 1}" if n == prev + 2 else f"n = {prev + 1}&ndash;{n - 1}"
            rows.append(f'<tr class="gap"><td colspan="6">{gap}: not in this release</td></tr>')
        v = values[n]
        rows.append(
            f"<tr><td>{n}</td><td class=\"num\">{v['a']}</td><td class=\"num\">{v['ell']}</td>"
            f"{status_cell(v)}<td>{E_(v['method'])}</td><td class=\"notes\">{E_(v['notes'])}</td></tr>")
        prev = n
    if prev < NMAX:
        gap = f"n = {prev + 1}" if prev + 1 == NMAX else f"n = {prev + 1}&ndash;{NMAX}"
        rows.append(f'<tr class="gap"><td colspan="6">{gap}: not in this release</td></tr>')
    body = f"""
<p>Here \\(n\\) is the order of the cyclic group, \\(a(n)\\) is A002956 and \\(\\ell(n)=a(n)-1\\) is
<a href="https://oeis.org/A096337">A096337</a>, the count without the singleton \\(\\{{0\\}}\\). The table gives
\\(a(n)\\) for {coverage_html(S)[0]}. {coverage_html(S)[1]}{coverage_html(S)[2]}</p>
<p><em>Verified</em> means that the production value agrees with at least one independent source; the tags in
the notes column name them (brute force, a residue dynamic program, a second canonical rule, a second program,
the OEIS or an external implementation; see {link("enumeration/METHOD.md", "METHOD.md")}, section&nbsp;7).
<em>Single-source</em> means that one production program produced the value and no independent check has
reproduced it. These values are program outputs and lie outside the formal proof.</p>
<p class="note">Column names in {link("data/values.csv", "values.csv")}: <code>m</code> is the group order
\\(n\\); <code>n</code> is the enumeration's implementation index \\(m-1\\), not the group order;
<code>F</code> is \\(\\ell(n)=a(n)-1\\), unrelated to the approximation \\(F(n)\\) on the other pages.</p>
<div class="scroll">
<table class="values full">
<thead><tr><th>\\(n\\)</th><th>\\(a(n)\\)</th><th>\\(\\ell(n)=a(n)-1\\)</th><th>status</th><th>method</th><th>notes</th></tr></thead>
<tbody>
{chr(10).join(rows)}
</tbody>
</table>
</div>
"""
    return page("table.html", "Exact values of A002956", body)


def plot_html(rows, ylo, yhi, check_lines, ef):
    hidden = {k: [r["n"] for r in rows if r[k] is not None and not (ylo <= r[k] <= yhi)]
              for k in ("ra", "rE", "rF")}
    hid_txt = "; ".join(
        f"{len(v)} of {name}, all at \\(n\\le{max(v)}\\)" for name, v in
        (("the exact ratios", hidden["ra"]), ("\\(E\\)", hidden["rE"]), ("\\(F\\)", hidden["rF"])) if v) or "none"
    missing = [r["n"] for r in rows if r["ra"] is None]

    def f(x, d=4):
        return "&ndash;" if x is None else f"{x:.{d}f}"

    trs = "\n".join(
        f"<tr><td>{r['n']}</td><td class=\"num\">{f(r['ra'])}</td><td class=\"num\">{f(r['rE'])}</td>"
        f"<td class=\"num\">{f(r['rF'])}</td><td class=\"num\">{f(r['eE'], 3)}</td>"
        f"<td class=\"num\">{f(r['eF'], 3)}</td></tr>" for r in rows)
    last = ef["last"]
    lastline = ""
    if last:
        lastline = (f"<p>At \\(n={last['n']}\\), the largest computed order, the relative errors are "
                    f"\\((a-E)/a={last['eE']:.3f}\\) and \\((a-F)/a={last['eF']:.3f}\\).</p>")
    caption = (f"Group order \\(n\\) from 2 to {NMAX}. Plotted range {ylo:g} to {yhi:g}; values outside it are "
               f"omitted ({hid_txt}). Exact values missing from this release: {ranges(missing) or 'none'}.")
    body = f"""
<p>The plot divides each of \\(a(n)\\), \\(E(n)=E_8(n)\\) and \\(F(n)=F_8(n)\\) by the leading term
\\(\\varphi(n)p(n)\\). The functions \\(E\\) and \\(F\\) are the order-8 approximations of Theorem&nbsp;1.2 with the
coefficients of Table&nbsp;1 (<a href="details.html#approx">definitions</a>). The script
<code>docs/build.py</code> computes \\(E\\) with exact rationals and \\(F\\) with 60-digit decimals. The dashed
line marks the leading term; hover over a mark for its value, or open the data table below.</p>
{plot_figure(caption)}
<p>The expansion is asymptotic. Its relative error is \\(O(n^{{-9/4}})\\) as \\(n\\) grows, and the proof
guarantees the bound \\(1/(4n^2)\\) for \\(n\\ge\\lceil\\exp(4\\,900\\,200)\\rceil\\). At the orders computed
here the omitted terms still dominate.</p>
{error_text(ef)}
{lastline}
<p>The scatter in each series follows the divisors of \\(n\\): every divisor \\(g\\le9\\) of \\(n\\) adds a row
to \\(E\\) and \\(F\\). The <a href="index.html#exact">overview</a> explains why the approximations are poor in
this range.</p>
<h2>Check of the implementation</h2>
<p>Before writing these pages the build compares Table&nbsp;1 with the preprint source and recomputes \\(E(n)\\)
and \\(F(n)\\) at the sample points recorded in
{link("asymptotics/practical/checks.txt", "asymptotics/practical/checks.txt")} (output of the preprint's
{link("asymptotics/practical/scale_check.py", "scale_check.py")}). It stops on any difference:</p>
<ul class="checks">
{"".join(f"<li><code>{E_(s)}</code></li>" for s in check_lines)}
</ul>
<details>
<summary>Data table: ratios to \\(\\varphi(n)p(n)\\) and relative errors</summary>
<div class="scroll">
<table class="values">
<thead><tr><th>\\(n\\)</th><th>\\(a/\\varphi p\\)</th><th>\\(E/\\varphi p\\)</th><th>\\(F/\\varphi p\\)</th><th>\\((a-E)/a\\)</th><th>\\((a-F)/a\\)</th></tr></thead>
<tbody>
{trs}
</tbody>
</table>
</div>
</details>
"""
    return page("plot.html", "Exact values against the asymptotic formulas", body)


def reproduce_html():
    body = f"""
<p>The tables below pair each statement of the preprint with its Lean declaration, and the later sections give
the commands that reproduce the proofs and computations. Paths are relative to the repository root. The repository's
{link("FORMALIZATION.md", "FORMALIZATION.md")} is the complete map; {link("lean/VERIFY.md", "lean/VERIFY.md")}
describes the build and the audit.</p>

<h2>What Lean verifies</h2>
<p>The project uses Lean 4.19.0 with Mathlib v4.19.0, pinned in <code>lean-toolchain</code> and
<code>lake-manifest.json</code>. All names are in the namespace <code>A002956</code>; the corollary on
Pommerening's questions is in <code>A002956.Pommerening</code>. The axiom audit of the {macro("AuditDecls")}
theorem declarations in {macro("AuditModules")} project modules finds only <code>propext</code>,
<code>Classical.choice</code> and <code>Quot.sound</code>. The objects are defined in <code>Basic.lean</code>:
<code>IsAtom</code> and <code>a</code> count multisets of residues as on the overview, with the singleton zero
counted once and unit multiples counted separately. The fixed-order statements use Mathlib's
<code>=O[atTop]</code> and <code>=o[atTop]</code>; their constants exist but are not explicit.</p>
<h3>Principal statements</h3>
{lean_table(HEADLINE)}
<h3>Components and further statements</h3>
{lean_table(COMPONENTS)}

<h2>Outside the formal proof</h2>
<ul>
<li>The enumeration programs and the values in {link("data/values.csv", "data/values.csv")}. Lean proves the
reductions the programs rely on, not their outputs.</li>
<li>The interval computation of the leading digits and digit count at \\(n=11^{{4\\,000\\,000}}\\)
({link("asymptotics/demo/README.md", "asymptotics/demo")}): its Taylor tail bound, C++/GMP/MPFR code and
outputs.</li>
<li>The threshold diagnostics in {link("asymptotics/practical/NOTES.md", "asymptotics/practical")}: the
obstruction at \\(n=3\\,682\\,113\\,048\\,184\\) and the scale estimate near \\(7.86\\times10^{{16}}\\). Neither is a
certified threshold.</li>
<li>The numerical comparison and the plots on this site.</li>
</ul>

<h2>Reproduce the formal proofs (lean/)</h2>
<p>Install elan, then in <code>lean/</code>:</p>
<pre><code>lake exe cache get
LEAN_NUM_THREADS=1 lake build A002956
lake env lean -j1 -DElab.async=false Audit.lean
python3 verify_rows.py             # independent check of the nine Laurent numerators
python3 verify_rows.py --order 8   # prints Table 1</code></pre>
<p>{link("lean/VERIFY.md", "lean/VERIFY.md")} describes a sequential rebuild
(<code>lake env python3 verify_serial.py</code>), the statements to inspect and the map from the supplement to
the Lean files.</p>

<h2>Reproduce the exact values (enumeration/)</h2>
<p>Requirements: Rust (stable) and cargo, a C++17 compiler, and, for the GPU programs, the CUDA toolkit 12.x or
13.x. The CPU programs need an x86-64 CPU with BMI2 (about 2013 or later); the GPU programs need compute
capability 7.5 or higher. The programs take the group order as their argument and print
<code>m=</code><em>order</em> <code>F=</code>\\(\\ell(n)\\), where \\(\\ell(n)=a(n)-1\\).</p>
<pre><code>cd enumeration
make cpu                 # CPU programs and the checker, no CUDA needed
make gpu ARCHS=120       # optional: GPU programs for one architecture
./reproduce.sh small     # build, then check every program against values.csv on small orders
./reproduce.sh full      # recompute every order 2..{NMAX} and compare (long)
FROM=150 TO=160 ./reproduce.sh full   # a sub-range
./a002956 100            # one value: m=100 F=a(100)-1
./a002956 --backend cpu --threads 8 60 70</code></pre>
<p><code>reproduce.sh small</code> takes about 15&ndash;25 minutes on four CPU threads, plus about 4 minutes for
the GPU tier. The full run takes GPU-days for the primes near 200; the timing table is in
{link("enumeration/README.md", "enumeration/README.md")}.</p>
<h3>The driver and backends</h3>
<p><code>enumeration/a002956</code> picks a backend per machine:</p>
<div class="scroll"><table>
<thead><tr><th>backend</th><th>when</th><th>programs</th></tr></thead>
<tbody>
<tr><td>GPU, 128-bit CAS</td><td>compute capability &ge; 9.0</td><td><code>zsg</code> (order &lt; 5), <code>rfg</code> (prime order), <code>sgg</code> (composite order)</td></tr>
<tr><td>GPU, 64-bit lock-then-publish claim</td><td>compute capability 7.5&ndash;8.9</td><td>the same binaries</td></tr>
<tr><td>CPU</td><td>no GPU or no CUDA toolkit</td><td><code>zsc</code> (prime order), <code>sgmemo</code> (composite order)</td></tr>
</tbody>
</table></div>
<p><code>tests/run_tests.sh</code> runs the independent checkers: brute force, a residue dynamic program, a
block dynamic program for primes, two canonical rules, and CPU against GPU. {link("enumeration/METHOD.md",
"METHOD.md")} describes the method and {link("enumeration/PROOFS.md", "PROOFS.md")} proves the lemmas it relies
on. Production logs are in {link("data/logs", "data/logs/")}.</p>

<h2>Leading digits and digit count at \\(n=11^{{4\\,000\\,000}}\\) (asymptotics/demo)</h2>
<p>{link("asymptotics/demo/README.md", "asymptotics/demo")} recovers the first 25 digits and the number of
digits of \\(a(11^{{4\\,000\\,000}})\\) from \\(F(n)\\). It needs 64-bit Linux, a C++17 compiler, GMP, MPFR and
Python&nbsp;3:</p>
<pre><code>cd asymptotics/demo
sh reproduce.sh</code></pre>
<p>{link("asymptotics/practical/NOTES.md", "asymptotics/practical")} has two standard-library checks of how small
a common threshold for \\(E\\) and \\(F\\) could be:</p>
<pre><code>cd asymptotics/practical
python3 -B interval_witness.py
python3 -B scale_check.py</code></pre>

<h2>This site</h2>
<pre><code>python3 docs/build.py      # writes docs/_site/
python3 docs/build.py --audit   # also lists the preprint line of every displayed formula</code></pre>
<p>The build uses the Python standard library only. It cuts every displayed result from
<code>paper/A002956-preprint.tex</code> and stops if a formula, a label or Table&nbsp;1 is missing or changed.
The GitHub Pages workflow runs the same command on every push to <code>main</code>. KaTeX {KATEX_VERSION} is
vendored in <code>docs/katex/</code>.</p>
<p class="note">AI agents (OpenAI Codex, Anthropic Claude) assisted with the research, formalization,
computations and writing.</p>
"""
    return page("reproduce.html", "Verification and reproduction", body)


CSS = """:root { --text: #1b1b1b; --muted: #5f5f5f; --line: #e2e2e2; --accent: #1f4f8a; --bg: #ffffff;
  --soft: #f6f6f3; }
* { box-sizing: border-box; }
html { -webkit-text-size-adjust: 100%; }
body { margin: 0; color: var(--text); background: var(--bg);
  font: 18px/1.62 "Iowan Old Style", "Palatino Linotype", Palatino, Georgia, "Times New Roman", serif; }
header, main, footer { max-width: 46rem; margin: 0 auto; padding: 0 1.25rem; }
header { padding-top: 1rem; padding-bottom: .7rem; border-bottom: 1px solid var(--line);
  font: 15px/1.5 system-ui, -apple-system, "Segoe UI", sans-serif; }
header .site { margin: 0 0 .35rem; color: var(--muted); }
header .site a { color: var(--text); text-decoration: none; font-weight: 600; }
nav a { margin-right: 1.1rem; white-space: nowrap; display: inline-block; }
nav a[aria-current] { color: var(--text); text-decoration: none; font-weight: 600; }
a { color: var(--accent); text-underline-offset: .15em; }
h1 { font-size: 2rem; line-height: 1.2; margin: 2.2rem 0 .4rem; font-weight: 600; letter-spacing: -.005em; }
h2 { font-size: 1.4rem; line-height: 1.3; margin: 3rem 0 .8rem; font-weight: 600; }
h3 { font-size: 1.1rem; margin: 1.8rem 0 .5rem; font-weight: 600; }
p, ul, ol, dl { margin: 0 0 1rem; }
li { margin: .25rem 0; }
.author { font-size: 1.15rem; margin: 0 0 .6rem; }
.links { font: 16px/1.6 system-ui, -apple-system, "Segoe UI", sans-serif; margin: 0 0 1.6rem; }
.lede { font-size: 1.08rem; }
nav.toc { font: 15px/1.5 system-ui, -apple-system, "Segoe UI", sans-serif; border-top: 1px solid var(--line);
  border-bottom: 1px solid var(--line); padding: .6rem 0; margin: 1.6rem 0 0; }
nav.toc ol { margin: 0; padding-left: 1.4rem; columns: 2; column-gap: 2rem; }
nav.toc li { margin: 0 0 .15rem; break-inside: avoid; }
nav.toc a { margin: 0; white-space: normal; display: inline; }
.thm { margin: 1.2rem 0; padding: .1rem 0 .1rem 1rem; border-left: 3px solid var(--line); }
.thm p:last-child { margin-bottom: .4rem; }
.eq { margin: .6rem 0 1rem; }
.katex-display { margin: 0; overflow-x: auto; overflow-y: hidden; padding: .3rem 0; }
.katex { font-size: 1.06em; }
ul.results li { margin: .45rem 0; }
dl.scope dt { font-weight: 600; margin-top: .8rem; }
dl.scope dd { margin: .15rem 0 0 0; }
.note, figcaption, footer, .more { color: var(--muted); font-size: .92rem; }
footer { border-top: 1px solid var(--line); margin-top: 3.5rem; padding-top: .6rem; padding-bottom: 2.5rem; }
code, pre { font-family: ui-monospace, "SFMono-Regular", "DejaVu Sans Mono", monospace; font-size: .82em; }
pre { background: var(--soft); padding: .8rem 1rem; overflow-x: auto; border-radius: 3px; line-height: 1.45; }
table { border-collapse: collapse; margin: .4rem 0 1rem; font: 14.5px/1.45 system-ui, -apple-system, "Segoe UI", sans-serif; }
th, td { padding: .3rem .7rem; border-bottom: 1px solid var(--line); text-align: left; vertical-align: top; }
th { border-bottom: 1.5px solid var(--text); font-weight: 600; }
td.num, .coef td { text-align: right; font-variant-numeric: tabular-nums; white-space: nowrap; }
td.st { white-space: nowrap; }
td.st-single-source { color: #8a4b00; }
td.notes { color: var(--muted); font-size: .85em; white-space: nowrap; }
td.file { color: var(--muted); font-size: .9em; }
table.lean td code { font-size: .85em; white-space: nowrap; }
tr.gap td { color: var(--muted); font-style: italic; background: var(--soft); }
.scroll { overflow-x: auto; -webkit-overflow-scrolling: touch; margin: 0 0 1rem; }
.scroll table { margin: .4rem 0; }
figure { margin: 1.4rem 0; }
figure img { width: 100%; height: auto; border: 1px solid var(--line); display: block; }
figcaption { margin-top: .4rem; }
details { margin: .8rem 0; border-top: 1px solid var(--line); padding: .5rem 0 0; }
details:last-of-type { border-bottom: 1px solid var(--line); padding-bottom: .5rem; }
summary { cursor: pointer; font-weight: 600; }
details[open] summary { margin-bottom: .6rem; }
ol.refs { padding-left: 0; list-style: none; font-size: .95rem; }
ol.refs li { margin: .4rem 0; padding-left: 3.6rem; text-indent: -3.6rem; }
ol.refs .key { display: inline-block; width: 3.6rem; text-indent: 0; color: var(--muted); }
ol.refs a { color: var(--text); text-decoration-color: var(--line); }
ul.checks { font-size: .9rem; }
section { scroll-margin-top: 1rem; }
@media (max-width: 640px) {
  body { font-size: 17px; }
  header, main, footer { padding: 0 1rem; }
  h1 { font-size: 1.65rem; margin-top: 1.5rem; }
  h2 { font-size: 1.25rem; margin-top: 2.4rem; }
  nav.toc ol { columns: 1; }
  .thm { padding-left: .7rem; }
  .katex { font-size: 1em; }
  .katex-display > .katex { font-size: .86em; }
  .thm { margin-left: 0; }
  table { font-size: 13.5px; }
  th, td { padding: .28rem .5rem; }
}
"""

JS = r"""document.addEventListener("DOMContentLoaded", function () {
  if (typeof renderMathInElement !== "function") return;
  renderMathInElement(document.body, {
    delimiters: [{left: "\\[", right: "\\]", display: true}, {left: "\\(", right: "\\)", display: false}],
    ignoredTags: ["script", "noscript", "style", "textarea", "pre", "code"],
    macros: {"\\ph": "\\varphi", "\\lf": "\\left\\lfloor#1\\right\\rfloor",
             "\\ceil": "\\left\\lceil#1\\right\\rceil", "\\Z": "\\mathbb{Z}",
             "\\rad": "\\operatorname{rad}", "\\lcm": "\\operatorname{lcm}", "\\e": "\\varepsilon"},
    throwOnError: false
  });
});
"""


def main():
    ap_ = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap_.add_argument("--values", default=str(ROOT / "data" / "values.csv"))
    ap_.add_argument("--out", default=str(HERE / "_site"))
    ap_.add_argument("--audit", action="store_true", help="list the preprint line of every displayed formula")
    args = ap_.parse_args()

    values = read_values(args.values)
    rows_fv = fv_load(Path(args.values))
    S = fv_summary(rows_fv)
    q1 = pommerening_q1(rows_fv)
    approx = Approx(NMAX)
    check_lines = [check_table1()] + self_check(approx, values)
    for s in check_lines:
        print("check:", s)

    rows = plot_data(approx, values)
    ef = error_facts(rows)
    ylo, yhi = 0.0, 6.0
    series = {
        "a": [(r["n"], r["ra"]) for r in rows if r["ra"] is not None],
        "E": [(r["n"], r["rE"]) for r in rows],
        "F": [(r["n"], r["rF"]) for r in rows],
    }

    out = Path(args.out)
    if out.exists():
        shutil.rmtree(out)
    out.mkdir(parents=True)
    files = {
        "index.html": index_html(values, S, approx, ef, q1),
        "details.html": details_html(),
        "table.html": table_html(values, S),
        "plot.html": plot_html(rows, ylo, yhi, check_lines, ef),
        "reproduce.html": reproduce_html(),
        "ratio.svg": svg_plot(series, ylo, yhi),
        "ratio-narrow.svg": svg_plot(series, ylo, yhi, W=420, H=360, fs=14, xstep=50, narrow=True),
        "style.css": CSS,
        "site.js": JS,
        ".nojekyll": "",
    }
    for name, text in files.items():
        (out / name).write_text(text, encoding="utf-8")
    shutil.copytree(HERE / "katex", out / "katex")
    print(f"wrote {len(files)} files and katex/ to {out} ({len(values)} values, max n = {max(values) if values else '-'})")
    if args.audit:
        seen = set()
        for key, line, text in AUDIT:
            if key not in seen:
                seen.add(key)
                print(f"audit: {key:24s} preprint line {line:5d}: {text}")


if __name__ == "__main__":
    main()
