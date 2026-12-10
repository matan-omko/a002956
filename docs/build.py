#!/usr/bin/env python3
"""Build the five static pages, plots and both papers with Python 3.8+.

Use python3 docs/build.py [--values PATH] [--out DIR] [--audit].
The paper supplies the labelled displays and the coefficient table.
The numerical comparison uses independent sample checks before publication.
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

# Repository links, including the Lean theorem map.
REPO_URL = "https://github.com/matan-omko/a002956/blob/main"
REPO_ROOT_URL = REPO_URL.split("/blob/")[0]

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PREPRINT = ROOT / "paper" / "A002956-preprint.tex"
sys.dont_write_bytecode = True  # do not touch tools/__pycache__
sys.path.insert(0, str(ROOT / "tools"))
from fill_values import TARGET as NMAX, load as fv_load, summary as fv_summary  # noqa: E402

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


# Reference values from asymptotics/practical/checks.txt at commit 797de46.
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
# Named statements and displays, independent of section and equation numbers
# --------------------------------------------------------------------------

PRE = PREPRINT.read_text(encoding="utf-8")
AUDIT = {}
PAPER_TITLE = "Counting minimal zero-sum multisets in cyclic groups"
PAPER_PDF = PREPRINT.with_suffix(".pdf")
RECOVERY_PDF = ROOT / "divisor-recovery" / "paper" / "Divisor-recovery.pdf"


def checked(pattern, description):
    match = re.search(pattern, PRE, flags=re.S)
    if not match:
        sys.exit(f"build.py: missing {description} in {PREPRINT}")
    return match


def label(name):
    mark = "\\label{" + name + "}"
    if PRE.count(mark) != 1:
        sys.exit(f"build.py: expected exactly one {mark} in {PREPRINT}")
    start = PRE.index(mark)
    AUDIT[name] = PRE.count("\n", 0, start) + 1
    return start


def display(name):
    """Copy the labelled display, rejecting a label outside its display."""
    pos = label(name)
    for match in re.finditer(
            r"\\begin\{equation\*?\}(.*?)\\end\{equation\*?\}|\\\[(.*?)\\\]", PRE, re.S):
        if match.start() <= pos < match.end():
            formula = match.group(1) or match.group(2)
            formula = re.sub(r"\\label\{[^}]*\}", "", formula).strip()
            formula = formula.replace(r"\mbox{\normalfont ", r"\text{")
            if name in ("type", "cost", "split"):
                formula = re.sub(r"\\la\b", lambda _: r"\lambda_0", formula)
            if name == "mastereq":
                formula = (r"\begin{gathered}" + formula.replace(r"\qquad", r"\\") +
                           r"\end{gathered}")
            if name == "eq:bessel":
                # Stack the three definitions so the display fits a phone.
                formula = re.sub(r",&\s*(?=\\beta_)", lambda _: ",\\\\\n", formula).replace("&&", "")
            if not formula:
                break
            return '<div class="eq">\\[' + html.escape(formula, quote=False) + '\\]</div>'
    sys.exit(f"build.py: expected a labelled equation for {name} in {PREPRINT}")


PAPER_DATE = checked(r"\\date\{([^\\}]*)", "date").group(1).strip()
checked(r"\\title\{[^%]*?Counting\s+minimal\s+zero-sum\s+multisets(?:\s|\\\\)+in\s+cyclic\s+groups",
        "paper title")
checked(r"\\author\{[^}]*Matan\s+Sokolovsky", "author")
for key in ("master", "thm:main", "thm:first", "coro:eight", "main", "eq:strongloc",
            "even", "change", "grow", "transition", "arith", "gap"):
    label(key)


def check_table1():
    """Compare every coefficient and truncation degree with the manuscript."""
    block = PRE[label("tab:nine"):]
    block = block[:block.index(r"\end{tabular}")]
    rows = {}
    for line in block.splitlines():
        cells = re.split(r"\s*&\s*", line.strip().split(r"\\")[0].strip())
        if len(cells) != 7 or not cells[0].isdigit():
            continue
        g, d = map(int, cells[:2])
        if g in rows or g not in C or d != len(C[g]) - 1:
            sys.exit(f"build.py: invalid row or degree in the paper at g={g}")
        entries = [c.strip().strip("$") for c in cells[2:]]
        if any(entries[d+1:]):
            sys.exit(f"build.py: unexpected coefficient past the cutoff at g={g}")
        rows[g] = [Q(c) for c in entries[:d+1]]
    if rows != C:
        sys.exit(f"build.py: the paper's coefficient table differs from the calculation: {rows}")
    return "All nine coefficient rows agree with the manuscript."



# The overview expands M and writes the three cases as a weight w_2.
# Check this restatement against the first corollary, ignoring TeX whitespace.
first = PRE[PRE.index(r"\label{thm:first}"):].split(r"\end{corollary}", 1)[0]
for expression in (r"a(n)\sim\ph(n)p(n)\sim M(n)",
                   r"\frac{a(n)}{H(n)}=1+\kappa x",
                   r"0 & n\text{ odd},\\1 & n\equiv2\pmod4,\\1/2 & 4\mid n",
                   r"+O(x^2)", r"\kappa=(32/3)^{1/4}"):
    if "".join(expression.split()) not in "".join(first.split()):
        sys.exit(f"build.py: check the overview against thm:first, missing {expression}")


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
<p>Matan Sokolovsky &middot; {E_(PAPER_DATE)} &middot; <a href="A002956-preprint.pdf">Paper I</a> &middot; <a href="Divisor-recovery.pdf">Paper II</a>
&middot; <a href="{E_(REPO_ROOT_URL)}">GitHub</a></p>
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
        rows.append(f'<tr data-g="{g}"><td>{g}</td><td>{len(row) - 1}</td>{cells}</tr>')
    return ('<div class="scroll"><table class="coef"><thead>' + head + "</thead><tbody>\n"
            + "\n".join(rows) + "\n</tbody></table></div>")


# Comparison plot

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
        "lateE": (ext(late, "eE", min), ext(late, "eE", max)) if late else None,
        "lateF": (ext(late, "eF", min), ext(late, "eF", max)) if late else None,
        "last": have[-1] if have else None,
    }


def pct(x):
    return f"{100 * x:.1f}%" if x < 0.1 else f"{100 * x:.0f}%"


def error_text(ef):
    if not ef["lateE"]:
        return ""
    (e0, ne0), (e1, ne1) = ef["lateE"]
    (f0, nf0), (f1, nf1) = ef["lateF"]
    return (f"<p>Among the available counts for \\({ef['n_from']}\\le n\\le{NMAX}\\), "
            f"the absolute relative error of \\(E_8\\) ranges from {pct(e0)} at \\(n={ne0}\\) "
            f"to {pct(e1)} at \\(n={ne1}\\). For \\(F_8\\) it ranges from {pct(f0)} "
            f"at \\(n={nf0}\\) to {pct(f1)} at \\(n={nf1}\\).</p>")


def plot_figure(caption):
    return f"""<figure class="plot">
<picture>
<source media="(max-width: 640px)" srcset="ratio-narrow.svg">
<img src="ratio.svg" width="960" height="520" alt="Exact a(n), E(n) and F(n) divided by phi(n)p(n) for n from 2 to {NMAX}. The numerical comparison page lists every value.">
</picture>
<figcaption>{caption}</figcaption>
</figure>"""


def index_html(values):
    first_terms = ["1"]
    for n in range(2, 12):
        if n not in values:
            break
        first_terms.append(str(values[n]["a"]))
    body = fill(r"""
<p class="author">Matan Sokolovsky</p>
<p class="links"><a href="A002956-preprint.pdf">Paper I (PDF)</a> &middot; <a href="Divisor-recovery.pdf">Paper II (PDF)</a> &middot;
<a href="details.html">The derivation</a> &middot; <a href="reproduce.html">Lean proofs</a>
&middot; <a href="@@REPO@@">GitHub</a></p>
<section id="problem">
<p class="lede">How many nonempty multisets of residues modulo \(n\) sum to zero
but contain no proper nonempty submultiset that sums to zero?</p>
<p>Call such a multiset an <em>atom</em>. We count the singleton \(\{0\}\) and
distinguish different multisets even when a unit carries one to another.
The count \(a(n)\) is <a href="https://oeis.org/A002956">A002956</a>.
Beginning at \(n=1\), the first counts are @@TERMS@@, &hellip;</p>
</section>
<section id="leading">
<h2>One expansion for every order</h2>
<p>A partition of \(n\) gives an atom. Multiplying its parts by a unit gives
another description. How accurately do the \(\varphi(n)p(n)\) choices count all atoms?</p>
<div class="eq">\[x=n^{-1/4},\qquad
 M(n)=\frac{\varphi(n)}{4\sqrt3\,n}e^{\pi\sqrt{2n/3}}.\]</div>
<div class="thm"><p><strong>Paper I, Theorem 1.1.</strong>
For every \(m\ge1\) and all sufficiently large \(n\),</p>
@@MASTER@@
<p>The coefficients are periodic. The same correction works at every order,
with fixed \(B,\beta&gt;0\).</p></div>
<p>For fixed \(m\) the correction is smaller than every power of \(x\).
Taking \(m=1\) and using \(C_0=1\) gives the answer.</p>
<div class="eq">\[a(n)\sim M(n)\sim\varphi(n)p(n).\]</div>
<p>Here \(p(n)\) counts partitions and \(\varphi(n)\) counts units.
The last equivalence is the Hardy–Ramanujan formula.</p>
<p>Eight terms give relative error \(O(n^{-2})\).
Nine improve this to \(O(n^{-9/4})\).</p>
<p id="pommerening">This settles <a href="https://arxiv.org/abs/1703.03708">Pommerening’s four growth questions</a>
in §7. Excluding the singleton zero gives \(a(n)-1=O(n p(n))=O(e^{\pi\sqrt{2n/3}})\),
answering Questions 2–4. The proposed lower bound \(n p(n)\) in Question 1 fails for all
sufficiently large even \(n\), since then \(\varphi(n)\le n/2\).</p>
</section>
<section id="first">
<h2>What the partition count misses</h2>
<p>Consider \(\{1,3,4,4\}\) modulo \(6\). Its entries sum to \(12\) and no selection sums
to \(6\). The only other unit sends it to \(\{2,2,3,5\}\), again of sum \(12\).
Neither multiset is a partition of \(6\).</p>
<p>Reduce the original multiset modulo \(3\). The three ones now form a partition of \(3\).
Each one can lift to either \(1\) or \(4\), and the remaining entry \(3\) lies in the kernel.
These two possible lifts explain the first correction.
Take \(m=2\) in the theorem and use \(\varphi(n)p(n)/M(n)=1+O(x^2)\).</p>
<div class="eq">\[
 \frac{a(n)}{\varphi(n)p(n)} =
 1+\left(\frac{32}{3}\right)^{1/4}\!w_2(n)n^{-1/4}
 +O(n^{-1/2}).
\]</div>
<p>The weight \(w_2(n)\) is zero on odd inputs. On even inputs it is
\(\varphi(n/2)/\varphi(n)\), equal to \(1\) when \(n\equiv2\pmod4\) and
\(1/2\) when \(4\mid n\).</p>
</section>
<section id="expansion">
<h2>How the corrections fit together</h2>
<p>For any divisor \(g\) of \(n\), a part in the quotient of order \(n/g\) has
\(g\) possible lifts. This gives a row of colored partition numbers. That row enters
at relative order \(n^{-(g-1)/4}\). Each forward difference in its argument costs
another factor of \(n^{-1/2}\).</p>
<p id="proof">Consequently, to retain powers through \(n^{-K/4}\), use precisely the
pairs \((g,j)\) with \(g\mid n\) and \(g-1+2j\le K\). The proof bounds both the number of missed atoms and the number of repeated descriptions.
One array of rational coefficients works for every fixed \(K\).</p>
<p id="periodic">The partition sum \(E_K\), its elementary version \(F_K\)
and the unique periodic polynomial \(T_K\) all have relative error
\(O_K(n^{-(K+1)/4})\). For \(T_K\) the error gains one further factor
\(n^{-1/4}\) precisely when \(K\) is even and \(n\) is odd.
Use <a href="details.html#even">even spacings</a> in the two sums and
the same sharp law holds for all three at every fixed order.</p>
<p><a href="details.html#local">Follow the derivation</a> &middot;
<a href="details.html#nine">Explore the nine rows at \(K=8\)</a></p>
</section>
<section id="growing">
<h2>How far can the expansion go?</h2>
<p>Take \(m=\lfloor\varepsilon\sqrt n\rfloor\) with a small fixed
\(\varepsilon&gt;0\). Then \(B\sqrt m\,x\le B\sqrt\varepsilon&lt;1\).
The last term in Theorem 1.1 decays exponentially in \(\sqrt n\).
The error of the polynomial is now governed by \(\mathcal S(n)\).
The suitably spaced partition sum includes these secondary terms and
achieves exponential accuracy on every input.
<a href="details.html#growth">See the sharp uniform bound.</a></p>
<p>Which group orders still give the polynomial exponential accuracy?
For a sufficiently small fixed ratio of retained powers to \(\sqrt n\),
the <a href="details.html#arithmetic">factorization criterion</a> picks out
bounded multiples of primes and of products of two comparable primes.
A prime square qualifies. A growing sequence of prime cubes does not.</p>
</section>
<section id="recovery">
<h2>Which arithmetic data suffice?</h2>
<p>Paper I estimates the error left after truncating the expansion.
Paper II asks how much of that error can be removed by reading a few divisor
weights. Group the scaled errors that give the same readings and mark the two
ends of each group&rsquo;s range. Predicting zero gives Paper I&rsquo;s
unadjusted error. Predicting the midpoint of each true range gives the smallest
possible worst-case error for those readings. One finite calculation
approximates both answers, as well as the error of every other prediction.
<a href="A002956-preprint.pdf#page=16">Paper I, Corollary 6.4</a></p>
<p><a href="Divisor-recovery.pdf">Paper II, <em>Optimal recovery from divisor weights</em></a>,
asks how many exact weight readings determine the coefficients.
The six at \(2,3,5,7,8,27\) recover degrees zero through nine.
The next degree gives a sharp relative error constant of \(b_{11,0}/20\)
on the \(n^{-5/2}\) scale. These readings determine coefficients, while
counting the multisets exactly is a separate problem.</p>
<p>For a given budget of divisor readings, one choice of readings is optimal on
every tail. Group the integers that give identical readings. For each group,
form a finite list from two arithmetic endpoints and Paper I&rsquo;s
approximations to the scaled remainder. Half the largest list range estimates
the smallest possible worst-case error.</p>
<p>Predict the next coefficient by taking the midpoint between the smallest and
largest entries in its list. For all sufficiently large budgets, this rule comes
within a factor \(1+\eta_s\) of the optimum on every integer tail \(n\ge N\).
The same lists estimate the worst-case error of every other rule using those
readings, to within \(\eta_s\) times the optimum. Here \(s\) is the highest
order attainable with the budget, and \(\eta_s\) decreases faster than any
geometric sequence in \(s\).
<a href="Divisor-recovery.pdf#page=4">See the formula</a> &middot;
<a href="Divisor-recovery.pdf#page=8">See the proof</a></p>
</section>

<section id="exact">
<h2>Proof and computation</h2>
<p id="lean">The <a href="reproduce.html#map">Lean statement map</a> links the
claims to the formal proofs. The <a href="table.html">exact counts</a> come
from separate programs. The <a href="plot.html">numerical comparison</a> shows
why the first nine rows can still give large errors at small group orders.</p>
</section>
""", REPO=E_(REPO_ROOT_URL), TERMS=", ".join(first_terms), MASTER=display("mastereq"))
    return page("index.html", PAPER_TITLE, body)


def details_html():
    body = fill(r"""
<p>Quotient partitions give an expansion in \(x=n^{-1/4}\).
The size of the error depends on how the rows are evaluated and how
many powers we keep.</p>
<nav class="toc" aria-label="Steps of the proof"><ol>
<li><a href="#local">Locate the quotient</a></li>
<li><a href="#approx">Take differences</a></li>
<li><a href="#elementary">Evaluate each row</a></li>
<li><a href="#periodic">Read off the error</a></li>
<li><a href="#even">Change the spacing</a></li>
<li><a href="#nine">Use the nine rows</a></li>
<li><a href="#growth">Let the order grow</a></li>
<li><a href="#arithmetic">Read the error from the divisors</a></li>
</ol></nav>

<section id="local">
<h2>1. Locate the quotient</h2>
<p>Choose a divisor \(g\mid n\) and put \(q=n/g\). The projection
\(\mathbb Z_n\to \mathbb Z_q\) has kernel of size \(g\). Each positive part in the quotient
therefore has \(g\) possible lifts. Ignoring the final congruence for a moment,
the generating function for these choices gives the colored partition count</p>
<div class="eq">\[P_g(m)=[z^m]\prod_{i\ge1}(1-z^i)^{-g},\qquad P_1=p.\]</div>
<p id="repeated">A description also records a choice of unit in the quotient,
entries in the kernel and small negative parts. If these negative parts have
total absolute weight \(b\), called the defect,
the positive mass is \(q+b\).</p>
<p>To see why an interval of subset sums helps, set aside one label.
If a few other labels supply every lift of every weight in an interval,
any disjoint selection among the remaining labels with opposite weight
would complete a proper zero sum. Once the interval is wide enough,
the remaining steps cannot jump over it. This bounds the positive and
negative masses separately. A second estimate controls how often the
same atom can be described in different ways.</p>
<p>Section 3 of Paper I obtains this interval from sums with many
disjoint pair representations. Retain the descriptions with
\(g(1+b)\le\delta\sqrt n\) for a sufficiently small fixed \(\delta&gt;0\).
The resulting counting error is exponentially small in \(\sqrt n\)
relative to the leading term.</p>
</section>

<section id="approx">
<h2>2. Convert shifts to differences</h2>
<p>For fixed \(g,b\), admissibility restricts only the small positive parts.
The remaining unrestricted parts contribute shifted values of \(P_g\). Write
\(Yf(m)=f(m+1)\) and expand in \(Y-1=\Delta\). For positive parts of size \(i\le b\) and a given color,
the tests only use multiplicities up to the cap \(\lfloor b/i\rfloor\).
At positive defect \(b\),
the forbidden singleton and complementary pairs of lifts force at least
\(1+\lceil g(b-1)/2\rceil\) multiplicities below their caps.
Each such restriction supplies a factor \(1-Y^{-i}\), divisible by \(Y-1\). Thus only finitely many
defects contribute to any given difference order.</p>
<p>The final zero-sum congruence in the kernel supplies a factor \(1/g\)
up to an error smaller than any fixed inverse power of \(q\) relative to \(P_g(q)\).
The resulting rational numbers \(c_{g,j}\) are independent of the cutoff.
For example, \(c_{g,0}=N_g/g\), where \(N_g\) counts multisets in \(\mathbb Z_g\)
with no nonempty zero-sum selection, including the empty multiset.
Also \(c_{g,1}=1\).</p>
<p>Fix an integer \(K\ge0\), set \(\ell=K+1\), and take
\(d_g=\lfloor(\ell-g)/2\rfloor\). For a family of functions \(U_g\) the divisor sum is</p>
@@SUM@@
<p>Using \(U_g=P_g\) gives \(E_K\). The quotient has \(\varphi(q)\)
orientations. Relative to \(p(n)\), the factor \(P_g(q)\) has size
\(n^{-(g-1)/4}\), and each difference contributes order \(n^{-1/2}\).
This explains the cutoff \(g-1+2j\le K\).</p>
</section>

<section id="elementary">
<h2>3. Evaluate each row</h2>
<p>For \(T=24m-g&gt;0\), put \(X=\pi\sqrt{gT}/6\).
The colored partition estimate gives the elementary approximation</p>
@@BESSEL@@
<p>Set \(B_{g,d}(m)=0\) for \(24m\le g\).
Replacing \(P_g\) by \(B_{g,d_g}\) in the divisor sum gives \(F_K\).
For fixed \(K\), evaluation uses only a bounded number of elementary
functions and totients.</p>
</section>

<section id="periodic">
<h2>4. Read off the error</h2>
<p>Divide \(F_K\) by \(M(n)=\varphi(n)e^{\pi\sqrt{2n/3}}/(4\sqrt3\,n)\).
Expand each row through degree \(K\) in \(x=n^{-1/4}\) with the divisor
weights held fixed, then multiply back by \(M(n)\). The result is</p>
<div class="eq">\[T_K(n)=M(n)\sum_{k=0}^K C_k(n)x^k.\]</div>
<p>The coefficient functions are periodic. For fixed \(g\) the weight
\(\varphi(n/g)/\varphi(n)\) on multiples of \(g\), extended by zero
elsewhere, depends only on finitely many divisibility tests. Each
\(C_k\) involves only finitely many such weights.</p>
<div id="theorem" class="thm">
<p><strong>Fixed-order expansion.</strong> Fix \(K\ge0\).
For \(U=E,F,T\) we have</p>
@@EXPANSION@@
<p>For each formula the exponent is best possible uniformly in the group order. For the polynomial we also know the order of the error on each parity class.</p>
@@PARITY@@
</div>
<p>At degree \(k\) only rows with \(g\equiv k+1\pmod2\) can occur.
In the polynomial, the extreme powers of \(\pi\) separate these rows,
so the eligible contributions cannot cancel. At even \(K\) the first omitted
degree needs an even divisor. On odd inputs the next degree brings back
the row \(g=1\).</p>
</section>

<section id="even">
<h2>5. Change the spacing</h2>
<p>Choose a positive even integer \(h\) separately in each row and
use \(\Delta_h f(q)=(f(q+h)-f(q))/h\). The coefficients must change
with the step. If \(f_g(Y)=\sum_i c_{g,i}(Y-1)^i\), the new coefficient is</p>
<div class="eq">\[d^{(h)}_{g,j}=[z^j]f_g((1+hz)^{1/h}).\]</div>
<p>For every \(j\ge1\), \(j!d^{(h)}_{g,j}\) is an odd integer.
This prevents a row from disappearing. With the steps held fixed, the
polynomial’s sharp parity law above now holds for both sums at every
fixed cutoff. All three degree-\((K+1)\) error profiles have the same
level sets. Thus any readings that determine one determine the others,
as used in <a href="Divisor-recovery.pdf#page=3">Paper II, §3</a>.</p>
</section>

<section id="nine">
<h2>6. Use the nine rows at unit spacing</h2>
<p>At \(K=8\), \(E_8\) and \(F_8\) have relative error of order
\(n^{-9/4}\) on even inputs and \(n^{-5/2}\) on odd inputs. In particular,
both errors are \(o(n^{-2})\). Use only rows for which \(g\mid n\).</p>
<div class="selector" hidden>
<label for="order">Group order \(n\)</label>
<input id="order" type="number" min="1" max="999999999" step="1" value="60" inputmode="numeric">
<button type="button" data-order="11">11</button>
<button type="button" data-order="60">60</button>
<button type="button" data-order="2520">2520</button>
<output for="order" id="rows" aria-live="polite"></output>
</div>
@@COEF@@
<p>For \(n=11\), the first row alone supplies \(E_8\).
It uses five ordinary partition numbers, from \(p(n)\) through \(p(n+4)\).
At a multiple of \(2520\), all nine rows occur.</p>
<p>The <a href="plot.html">numerical comparison</a> uses these original
unit steps and coefficients.</p>
</section>

<section id="growth">
<h2>7. Let the order grow</h2>
<p>Write \(m=K+1\) and \(R=\sqrt n\). Round \(m/g\) up to an even integer.</p>
@@MESH@@
<p>At \(m=9\) this gives
\(10,6,4,4,2,2,2,2,2\). The first row now takes five values from
\(p(n)\) to \(p(n+40)\) in steps of ten, with the transformed coefficients.</p>
<p>The partition sum with these steps satisfies</p>
@@EXACTE@@
<p>A small enough fixed ratio \(m/R\) makes this exponentially small.
The estimate alone gives no guarantee of exact rounding.</p>
<p>The periodic polynomial omits secondary terms from the partition
series. Smaller than every fixed inverse power, these terms matter when
the order grows, particularly for divisors of size comparable to
\(n^{1/4}/\sqrt{\log n}\). Define</p>
<div class="eq">\[ H_m=\sup_{n\ge1} x^{-m}
  \frac{|a(n)-T_{m-1}(n)|}{M(n)},\qquad x=n^{-1/4}.\]</div>
<p>The coefficient norms \(\|C_k\|_\infty\) grow like
\(\sqrt{k!}\) up to exponential factors. The sharp uniform remainder
has a different scale. With \(\lambda_0=\pi/\sqrt6\),</p>
@@TYPE@@
<p>The supremum ranges over all positive integer inputs. For the transition
and the inputs approaching this bound, see <a href="A002956-preprint.pdf">Paper I,
§§5–6</a>. The <a href="reproduce.html#extensions">verification guide</a>
identifies which steps have a complete Lean proof.</p>
</section>

<section id="arithmetic">
<h2>8. Read the error from the divisors</h2>
<p>For each divisor \(g\), the formula for colored partitions has a principal term
and, starting at \(g=25\), secondary terms. The principal term gives the powers
of \(x\). The secondary terms contribute a nonnegative correction
\(\mathcal S(n)\). Write \(r_m(n)=(a(n)-T_{m-1}(n))/M(n)\).
For every \(m\ge1\) and large \(n\) the corrected expansion is</p>
@@SPLIT@@
<p>To find the scale of the correction, put \(A^2=24\lambda_0\) and
compare the costs of the divisors up to the square root.</p>
@@COST@@
<p>Now fix a sufficiently small \(\varepsilon&gt;0\) and take
\(m=\lfloor\varepsilon R\rfloor\). When \(D(n)=o(R)\), the
polynomial eventually underestimates the count and
\(\log r_m(n)\sim-D(n)\). This is a statement along sequences of inputs.</p>
<p class="thm"><strong>Exponential accuracy.</strong>
Along a sequence tending to infinity, the error is \(O(e^{-cR})\)
for some \(c&gt;0\) exactly when some fixed integer \(B\ge1\)
excludes every divisor from \((B,R/B)\) for all sufficiently large inputs.</p>
<p>For \(n&gt;B^6\) the condition has an exact prime factorization test.
One must have \(n=bp\) or \(n=bpq\), where \(1\le b\le B\),
\(p\) is prime, and in the second case \(q\) is prime,
\(p\le q\) and \(bq\le B^2p\). Thus the ratio of the two primes
stays bounded. For example, the square of a prime has a divisor at
the upper endpoint when \(B=1\), which is permitted.
For \(n=p^3\) the divisor \(p\) eventually lies strictly inside the
excluded interval for every fixed \(B\).</p>
<p>The same conclusions hold for the elementary sum with any positive
integer steps satisfying \(gh_g\le B_1 m\) in each retained row.
The steps can depend on the input. Choose \(\varepsilon\) sufficiently
small in terms of the fixed bound \(B_1\). Both unit and rounded steps
qualify. The partition sum with <em>rounded</em> steps retains the
correction and gives exponential accuracy on every input sequence. See <a href="A002956-preprint.pdf">Paper I, §6</a>
for the proof and the quantitative logarithmic estimate.</p>
</section>
""", SUM=display("eq:sum"), BESSEL=display("eq:bessel"),
        EXPANSION=display("eq:expansion"), PARITY=display("eq:parity"), COEF=coef_table(),
        MESH=display("mesh"), EXACTE=display("exactE"), TYPE=display("type"),
        SPLIT=display("split"), COST=display("cost"))
    return page("details.html", "From quotient partitions to the error term", body)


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
<p>The singleton \\(\\{{0\\}}\\) gives \\(a(1)=1\\).
The table lists the computed values from order 2 to {S["target"]}.
{coverage_html(S)[1]}{coverage_html(S)[2]}</p>
<p><em>Verified</em> means that an independent calculation or source
agreed with the production count. <em>Single-source</em> means one program
supplied the count without an independent check. These are computational
results. The {link("enumeration/METHOD.md", "method notes")} explain the
programs and the codes in the notes column.</p>
<p class="note">In {link("data/values.csv", "values.csv")}, <code>m</code> is the
group order \\(n\\), and <code>n</code> is the implementation index \\(m-1\\).
The CSV column <code>F</code> gives the count without the singleton,
\\(\\ell(n)=a(n)-1\\) (<a href="https://oeis.org/A096337">A096337</a>).
The elementary approximation on the comparison page is written \\(F_8\\).</p>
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
    hid_txt = ", ".join(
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
                    f"\\((a-E_8)/a={last['eE']:.3f}\\) and \\((a-F_8)/a={last['eF']:.3f}\\).</p>")
    caption = (f"Group orders 2 through {NMAX}. The vertical range is {ylo:g} to {yhi:g}. "
               f"Points outside the range are omitted ({hid_txt}). "
               + (f"Exact counts are missing at {ranges(missing)}." if missing else ""))
    body = f"""
<p>Each point gives a value divided by the leading term \\(\\varphi(n)p(n)\\).
The dashed line marks a ratio of one. The squares and crosses use the
<a href="details.html#nine">nine rows at order eight</a>. The table below
includes the values outside the plotted range.</p>
{plot_figure(caption)}
<h2>Why the ratios are still far from one</h2>
<p>Even at \\(n={NMAX}\\) the expansion variable \\(n^{{-1/4}}\\) is about {NMAX ** -0.25:.2f}.
The divisor rows enter with different coefficients, and their presence changes
with the divisors of \\(n\\). The asymptotic estimate describes the decay of
the relative errors as \\(n\\to\\infty\\). It gives no specific accuracy
guarantee at the orders in this table.</p>
{error_text(ef)}
{lastline}
<details>
<summary>All ratios and signed relative errors</summary>
<div class="scroll">
<table class="values">
<thead><tr><th>\\(n\\)</th><th>\\(a/\\varphi p\\)</th><th>\\(E_8/\\varphi p\\)</th><th>\\(F_8/\\varphi p\\)</th><th>\\((a-E_8)/a\\)</th><th>\\((a-F_8)/a\\)</th></tr></thead>
<tbody>
{trs}
</tbody>
</table>
</div>
</details>
<details>
<summary>Numerical checks</summary>
<p>The generator uses rational arithmetic for \\(E_8\\) and 60-digit decimal arithmetic for \\(F_8\\).
It compares the coefficients with the paper and checks four samples
against the reference values in {link("docs/build.py", "the site generator")}.</p>
<ul class="checks">
{"".join(f"<li><code>{E_(s)}</code></li>" for s in check_lines)}
</ul>
</details>
"""
    return page("plot.html", "Exact values against the asymptotic formulas", body)


def reproduce_html():
    statements = [
        ("Leading term", "Unconditional", "leading_equivalents"),
        ("First correction", "SecondOrder", "SecondOrder.first_estimate"),
        ("Question 1, powers of two", "Pommerening", "Pommerening.ell_two_pow_ratio"),
        ("Question 2", "Pommerening", "Pommerening.ell_isBigO_exp"),
        ("Questions 3 and 4", "Pommerening", "Pommerening.ell_isBigO"),
        ("Quotient descriptions", "DeepLocalization", "Deep.localization"),
        ("Defects and differences", "DeepExpansion", "Deep.profile"),
        ("Fixed orders", "DeepTheorem", "Deep.all_orders"),
        ("Sharpness across all inputs", "PowerOptimal", "Power.optimal"),
        ("Unique periodic expansion", "PowerMain", "Power.canonical"),
        ("Local coefficients", "PowerCoefficients", "Power.exists_local"),
        ("Sharp polynomial error", "CanonicalParity", "Power.Local.canonical_parity"),
        ("Nine coefficient rows", "DeepRecovery", "Deep.coeff_nine"),
        ("Order-eight errors", "ParityEight", "Power.exactParity_eight"),
    ]
    rows = "".join(
        f'<tr><td>{name}</td><td>{link("lean/A002956/" + source + ".lean", "<code>" + decl + "</code>")}</td></tr>'
        for name, source, decl in statements)
    extensions = [
        ("Popular pairs and the strip", "WrappedBand", "PopularPairs.positive_band"),
        ("Quotient geometry", "WrappedGeometry", "PopularPairs.wrapped_geometry"),
        ("Factorial-scaled oddness", "EvenRows", "EvenStep.actual_odd"),
        ("Fixed-order parity and level sets", "EvenAll", "EvenStep.all_three"),
        ("Rounded evaluation nodes", "EvenRounded", "EvenStep.node_mass"),
        ("Linear lower bound in Paper II", "GevreyLower", "GevreyLower.linear_witness"),
        ("Optimal observations on every tail", "Rigidity", "A002956.Joint.budget_minimax"),
        ("The two recurrent endpoints", "Unread", "A002956.Joint.unread_endpoints"),
        ("Finite expression for the optimum", "FiniteOptimum", "A002956.Joint.formula_eq"),
        ("Empty sample range", "FiniteOptimum", "A002956.Joint.formula_empty"),
        ("Every prediction and its interval", "LossIsometry", "Joint.decoderLoss_eq_states"),
        ("Recovering the intervals from losses", "IntervalLaw", "Joint.interval_isometry"),
        ("Midpoint from interval error", "IntervalLaw", "Joint.midpoint_of_intervals"),
        ("Uniform approximation on tails", "PointwiseTail", "A002956.Joint.pointwise_tail"),
        ("Finite maximum for the remainder", "RawList", "A002956.Joint.finite_remainder"),
        ("From the remainder to the recovery scale", "RelativeTransfer", "A002956.Joint.raw_transfer"),
        ("Zero and optimal prediction", "BothPapers", "A002956.Joint.two_errors"),
        ("Finite interval endpoints", "BothPapers", "A002956.Joint.model_endpoints"),
        ("All orders and every tail", "BothPapers", "A002956.Joint.uniform_intervals"),
        ("Sharper midpoint rule", "UnifiedResult", "A002956.Joint.uniform_recovery"),
        ("Ordinary remainder on late tails", "RawFloor", "A002956.Joint.raw_bounds"),
        ("Shape of a worst state", "ConditionalShape", "A002956.Joint.worst_shape"),
        ("Arithmetic endpoints on late tails", "ConditionalShape", "A002956.Joint.conditional_far"),
        ("Sublinear extra coefficient depth", "CompactModel", "A002956.Joint.short_formula"),
        ("Both cutoff scales", "Transition", "A002956.Joint.joint_uniform"),
        ("Limits of scalar reduction", "PaperII", "A002956.Joint.obstruction_for_reference"),
        ("Linear error at every degree", "LinearType", "A002956.Joint.linear_root"),
        ("Coefficient lower limit", "LinearType", "A002956.Joint.coefficient_root_liminf"),
        ("Coefficient growth obstruction", "GevreyLower", "GevreyLower.coefficient_obstruction"),
        ("Exact coefficient order", "Assemble", "Power.Gevrey.exact_order"),
        ("Stability of rounded sums", "AdaptiveNorm", "EvenStep.rounded_savings"),
        ("All positive spacings with bounded row increments", "WideAggregate", "Power.Gevrey.bounded_elementary"),
        ("Elementary sum against the polynomial", "MeshAggregate", "Power.Gevrey.adaptive_elementary"),
        ("Unit-step elementary sum", "Aggregate", "Power.Gevrey.elementary_aggregate"),
        ("Finite expansion over all positive saddles", "PolarExpansion", "Circle.all_polar_arcs"),
        ("Lower bound for the normalized arc", "PolarLower", "CircleArc.normalized_lower"),
        ("Uniform partition integral estimate", "UniformPolar", "Circle.uniform_polar"),
        ("Divisor criterion for the cost", "CostGap", "ArithmeticLaw.gap_cost_iff"),
        ("Exact prime factorization test", "FactorShape", "ArithmeticLaw.gap_iff_factor"),
        ("Full model at proportional depth", "FullExponential", "Correction.full_exponential"),
        ("Principal expansion at proportional depth", "PrincipalExponential", "Correction.principal_exponential"),
        ("Secondary row bounds", "ConcreteRows", "Correction.secondary_estimates"),
        ("Common reference depth", "Unconditional", "ArithmeticLaw.analytic_inputs_uniform"),
        ("One correction for all orders", "ArithmeticResult", "ArithmeticLaw.fixed_correction"),
        ("Signed arithmetic error law", "ArithmeticResult", "ArithmeticLaw.signed_error"),
        ("Exponential accuracy along a sequence", "ArithmeticResult", "ArithmeticLaw.exponential_criterion"),
        ("Elementary sums with bounded spacings", "Unconditional", "ArithmeticLaw.elementary_error_law"),
        ("Sharp uniform limit for the actual count", "Unconditional", "ArithmeticLaw.sharp_uniform_type"),
    ]
    linked = []
    for name, source, decl in extensions:
        path = "extensions/lean/" + source + ".lean"
        text = (ROOT / path).read_text(encoding="utf-8")
        if not re.search(r"^theorem\s+(?:[\w.]+\.)?"
                         + re.escape(decl.split(".")[-1]) + r"\b", text, re.M):
            sys.exit(f"build.py: missing {decl} in {path}")
        linked.append(f'<tr><td>{name}</td><td>{link(path, "<code>" + decl + "</code>")}</td></tr>')
    body = f"""
<p>Start with the <a href="A002956-preprint.pdf">paper</a>, the
{link("README.md", "project overview")} or the
{link("PROOF-OUTLINE.md", "proof outline")}. The
{link("FORMALIZATION.md", "formalization guide")} connects the argument
to the declarations in the Lean project.</p>
<h2 id="map">Core statements</h2>
<p>Prefix each declaration with <code>A002956.</code>
The local coefficients used in the sharp polynomial estimate exist by
<code>Power.exists_local</code>.</p>
<div class="scroll"><table class="lean">
<thead><tr><th>Result</th><th>Lean declaration</th></tr></thead>
<tbody>{rows}</tbody></table></div>
<h2 id="extensions">Even spacings, growing orders and arithmetic accuracy</h2>
<div class="scroll"><table class="lean">
<thead><tr><th>Result</th><th>Lean declaration</th></tr></thead>
<tbody>{"".join(linked)}</tbody></table></div>
<p>Lean proves the parity law and level-set equivalence for each fixed
cutoff, and the matching upper and lower bounds of Gevrey order one half
for the periodic coefficients. The fixed-order constants may depend on
the cutoff. Lean also proves the prime factorization test for a divisor gap.
Lean proves that the correction is positive exactly when a retained
divisor is at least 25, assuming \\(2m_0^2\\le n\\).
Lean proves both exponential comparisons at a common reference depth
and bounds each secondary row. Together these estimates give the
arithmetic error law and sharp uniform limit for the actual count. See the
{link("FORMALIZATION.md", "formalization guide")} for scope and dependencies.</p>
<h2>Check the proofs</h2>
<p>With elan installed, run these commands from the repository root.
The project pins Lean and Mathlib to version 4.19.0.</p>
<pre><code>cd lean
python3 core_sources.py --strict
lake exe cache get
LEAN_NUM_THREADS=1 lake build A002956.Core
lake env lean -j1 -DElab.async=false AuditCore.lean</code></pre>
<p>{link("lean/A002956/Core.lean", "Core.lean")} imports the proof. See the
{link("lean/VERIFY.md", "Lean guide")} for the full statement map.
{link("lean/AuditCore.lean", "AuditCore.lean")} checks theorem dependencies
against the permitted axioms of propositional extensionality, classical choice
and quotient soundness.</p>
<p>Run the extension independently from the repository root with Python
3.10 or later. It has a separate copy of the required Lean sources.</p>
<pre><code>cd extensions/lean
lake exe cache get
lake env python3 verify.py -j 3</code></pre>
<p><a href="Divisor-recovery.pdf">Paper II</a> builds on the results of Paper I.
Its {link("divisor-recovery/paper/Divisor-recovery.tex", "source")} gives the full recovery
argument. Its proofs are in the same extension project, rows marked above.
The {link("divisor-recovery/README.md", "theorem map")} lists every declaration and the
{link("extensions/verification/README.md", "verification record")} gives the combined audit.</p>
<h2>Check the data and figures</h2>
<p>The <a href="table.html">exact counts</a> come from separate
{link("enumeration/README.md", "enumeration programs")}.
The <a href="plot.html">numerical comparison</a> uses these counts and
the order-eight coefficients. The Lean audit concerns the mathematical
statements. The program outputs and decimal plots have separate checks.</p>
<p>Run the site generator from the repository root with Python 3.8 or later.
It locates the labelled formulas in the
{link("paper/A002956-preprint.tex", "paper source")}, checks the nine rows and
recomputes four numerical examples before writing the site.</p>
<pre><code>python3 docs/build.py --audit
python3 -m http.server 8000 --directory docs/_site</code></pre>
<p>Open <code>http://localhost:8000/</code> to inspect the result.
See {link("docs/README.md", "the site build notes")} for the checks and
GitHub Pages configuration.</p>
<p class="note">AI agents assisted with the research, formalization, computations and writing.</p>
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
.note, figcaption, footer { color: var(--muted); font-size: .92rem; }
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
/* Keep the formula and coefficient table usable on narrow screens. */
.selector:not([hidden]) { display: flex; flex-wrap: wrap; align-items: center;
  gap: .5rem; margin: .9rem 0; font: .88rem/1.5 system-ui, sans-serif; }
.selector button, .selector input { font: inherit; color: var(--accent); border: 1px solid #ccd6e1;
  border-radius: 3px; padding: .35rem .55rem; background: white; }
.selector input { width: 8rem; color: var(--text); }
.selector button { cursor: pointer; }
.selector button:hover, .selector button:focus-visible { background: var(--soft); }
.selector output { flex-basis: 100%; color: var(--muted); }
table.coef { width: 100%; }
.coef tbody tr.active { background: #eef4fa; }
.coef tbody tr.active td:first-child { box-shadow: inset 3px 0 var(--accent); font-weight: 600; }
@media (max-width: 640px) {
  .coef th, .coef td { padding: .3rem .4rem; }
  .selector button, .selector input { min-height: 2.5rem; }
  .selector input { font-size: 1rem; }
}
"""

JS = r"""document.addEventListener("DOMContentLoaded", function () {
  const selector = document.querySelector(".selector");
  if (selector) {
    const input = selector.querySelector("input");
    const message = selector.querySelector("output");
    const rows = document.querySelectorAll(".coef tbody tr");
    function update() {
      const n = input.valueAsNumber;
      const valid = Number.isSafeInteger(n) && input.validity.valid && n > 0;
      const active = [];
      rows.forEach(function (row) {
        const g = Number(row.dataset.g);
        const used = valid && n % g === 0;
        row.classList.toggle("active", used);
        if (used) active.push(g);
      });
      message.textContent = valid
        ? "For n = " + n + ", use g = " + active.join(", ") + "."
        : "Enter a group order from 1 to 999,999,999.";
    }
    selector.querySelectorAll("button").forEach(function (button) {
      button.addEventListener("click", function () {
        input.value = button.dataset.order;
        update();
      });
    });
    input.addEventListener("input", update);
    selector.hidden = false;
    update();
  }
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
    ap_.add_argument("--audit", action="store_true", help="list the preprint lines used for the website")
    args = ap_.parse_args()

    values = read_values(args.values)
    rows_fv = fv_load(Path(args.values))
    S = fv_summary(rows_fv)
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
    out.mkdir(parents=True, exist_ok=True)
    files = {
        "index.html": index_html(values),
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
    shutil.copytree(HERE / "katex", out / "katex", dirs_exist_ok=True)
    for pdf in (PAPER_PDF, RECOVERY_PDF):
        shutil.copy2(pdf, out / pdf.name)
    print(f"wrote {len(files)} files, both PDFs and katex/ to {out} ({len(values)} values, max n = {max(values) if values else '-'})")
    if args.audit:
        for key, line in AUDIT.items():
            print(f"audit: {key:24s} preprint line {line:5d}")


if __name__ == "__main__":
    main()
