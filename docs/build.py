#!/usr/bin/env python3
"""Build the static project site from data/values.csv.

Usage:  python3 docs/build.py [--values PATH] [--out DIR]

Python 3.8+ standard library only. Writes docs/_site/ by default:
index.html, table.html, plot.html, reproduce.html, style.css, ratio.svg.

The approximations E(n) and F(n) are the paper's K = 8 divisor expansion
(Theorem 1.2 and Table 1 of paper/A002956-preprint.pdf). Before writing any
page the script checks its own E and F against the sample values recorded in
asymptotics/practical/checks.txt and stops if they disagree (see docs/README.md).
"""
import argparse
import csv
import html
import math
import shutil
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as Q
from pathlib import Path

# Repository URL; every link to a file in the repository (paper, supplement, Lean, code, data) is built from it.
REPO_URL = "https://github.com/matan-omko/a002956/blob/main"

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.dont_write_bytecode = True  # do not touch tools/__pycache__
sys.path.insert(0, str(ROOT / "tools"))
from fill_values import TARGET as NMAX, load as fv_load, summary as fv_summary  # noqa: E402  (one source of truth)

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
# Data
# --------------------------------------------------------------------------

def read_values(path):
    values = {}
    with open(path, newline="") as f:
        for row in csv.DictReader(f):
            m = int(row["m"])
            a = int(row["a"])
            Fv = int(row["F"])
            if a != Fv + 1 or int(row["n"]) != m - 1:
                sys.exit(f"values.csv: inconsistent row for m={m}")
            values[m] = {
                "n": int(row["n"]), "m": m, "a": a, "F": Fv,
                "method": row.get("method", ""), "status": row.get("status", ""),
                "notes": row.get("notes", ""),
            }
    return values


# --------------------------------------------------------------------------
# HTML
# --------------------------------------------------------------------------

E_ = html.escape
PAGES = [("index.html", "Overview"), ("table.html", "Exact values"),
         ("plot.html", "Exact vs. asymptotics"), ("reproduce.html", "Reproduce")]


def repo(path):
    return f"{REPO_URL}/{path}"


def link(path, text):
    return f'<a href="{E_(repo(path))}">{text}</a>'


def page(fname, title, body):
    cur = ' aria-current="page"'
    nav = " ".join(
        f'<a href="{f}"{cur if f == fname else ""}>{t}</a>' for f, t in PAGES)
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{E_(title)} | A002956</title>
<link rel="stylesheet" href="style.css">
</head>
<body>
<header>
<p class="site">A002956 &middot; minimal zero-sum multisets in cyclic groups</p>
<nav>{nav}</nav>
</header>
<main>
<h1>{E_(title)}</h1>
{body}
</main>
<footer>
<p>Paper and Lean formalization: Matan Sokolovsky. Pages generated by
<code>docs/build.py</code> from <code>data/values.csv</code>.
Source: <a href="{E_(REPO_URL.split('/blob/')[0])}">repository</a>.</p>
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


def index_html(values, S):
    ms = sorted(values)
    samples = [m for m in (10, 50, 100, 150) if m in values]
    if ms and ms[-1] not in samples:
        samples.append(ms[-1])
    sample_rows = "\n".join(
        f"<tr><td>{m}</td><td class=\"num\">{fmt_int(values[m]['a'])}</td></tr>" for m in samples)
    body = f"""
<section>
<h2>The sequence</h2>
<p>Call a nonempty multiset in the cyclic group C<sub>n</sub> = &#8484;/n&#8484; an
<em>atom</em> (a minimal zero-sum multiset) if its sum is zero and no proper nonempty
submultiset sums to zero. Let <i>a</i>(n) be the number of atoms in C<sub>n</sub>.
The singleton {{0}} counts, and multisets that differ by multiplication by a unit count
separately. This is <a href="https://oeis.org/A002956">OEIS A002956</a>:
1, 2, 4, 7, 15, 20, 48, 65, 119, 166, 348, &hellip;</p>
<p>Example: in C<sub>6</sub> the multiset {{1, 3, 4, 4}} is an atom. Its representatives
sum to 12, and no selection sums to 6.</p>
</section>

<section>
<h2>Exact values</h2>
<ul class="facts">
<li>Coverage: a(n) for <strong>{E_(S["coverage"])}</strong>. {E_(S["pending"])}</li>
<li>{E_(S["verification"])}</li>
<li>These values are numerical results of the enumeration programs; they are not part of the Lean proof.</li>
</ul>
<table class="small">
<thead><tr><th>m</th><th>a(m)</th></tr></thead>
<tbody>
{sample_rows}
</tbody>
</table>
<p><a href="table.html">Full table</a> &middot; {link("data/values.csv", "values.csv")}
&middot; {link("enumeration/METHOD.md", "method")} &middot; {link("enumeration/PROOFS.md", "proofs of the lemmas the programs rely on")}</p>
<p class="note">The enumeration programs report F = a &minus; 1 (the count without the
singleton {{0}}). This column F is not the approximation F(n) below.</p>
</section>

<section>
<h2>Asymptotics</h2>
<p>The results below are from the paper
{link("paper/A002956-preprint.pdf", "<em>Counting minimal zero-sum multisets in cyclic groups</em>")}
by Matan Sokolovsky (6 December 2026), with a
{link("paper/A002956-reference.pdf", "technical supplement")} and a
{link("lean/VERIFY.md", "Lean 4 formalization")}. Here p is the partition function and
&phi; is Euler's totient.</p>

<h3>Leading term</h3>
<p class="display">a(n) ~ &phi;(n)&thinsp;p(n) ~ &phi;(n)&thinsp;exp(&pi;&radic;(2n/3)) / (4&radic;3&thinsp;n)
&nbsp; as n &rarr; &infin; through all positive integers.</p>

<h3>Theorem 1.1 (first correction)</h3>
<p>Put c = &pi;&radic;(2/3), Z(n) = e<sup>c&radic;n</sup>,
M(n) = &phi;(n)Z(n)/(4&radic;3&thinsp;n) and &kappa; = (32/3)<sup>1/4</sup>.
For H(n) = &phi;(n)p(n) and for H(n) = M(n),</p>
<p class="display">a(n)/H(n) = 1 + &kappa;&thinsp;n<sup>&minus;1/4</sup>&thinsp;&middot;&thinsp;{{ 0 if n is odd;
1 if n &equiv; 2 (mod 4); 1/2 if 4 | n }} + O(n<sup>&minus;1/2</sup>).</p>
<p>No constant multiple of n<sup>&minus;1/2</sup> can replace the remainder with an error
o(n<sup>&minus;1/2</sup>).</p>

<h3>Theorem 1.2 (divisor expansion)</h3>
<p>Let P<sub>g</sub>(m) = [z<sup>m</sup>] &prod;<sub>j&ge;1</sub>(1 &minus; z<sup>j</sup>)<sup>&minus;g</sup>
be the g-colored partition function (P<sub>1</sub> = p), and &Delta;f(m) = f(m+1) &minus; f(m).
For K &ge; 0 put &ell; = K + 1 and d<sub>g</sub> = &lfloor;(&ell; &minus; g)/2&rfloor;, and set</p>
<p class="display">T<sub>K</sub>(U; n) = &sum;<sub>g | n, g &le; &ell;</sub> &phi;(n/g)
&sum;<sub>j=0</sub><sup>d<sub>g</sub></sup> c<sub>g,j</sub> &Delta;<sup>j</sup>U<sub>g</sub>(n/g).</p>
<p>The first approximation is E<sub>K</sub>(n) = T<sub>K</sub>(P; n). For the second, put
T = 24m &minus; g and X = &pi;&radic;(gT)/6, and</p>
<p class="display">S<sub>g</sub>(m) = 2&pi;&thinsp;(g/T)<sup>(g+2)/4</sup> e<sup>X</sup>/&radic;(2&pi;X), &nbsp;
&beta;<sub>g,h</sub> = (&minus;1)<sup>h</sup>/(8<sup>h</sup>h!) &prod;<sub>i=1</sub><sup>h</sup>((g+2)<sup>2</sup> &minus; (2i&minus;1)<sup>2</sup>),<br>
B<sub>g,d</sub>(m) = S<sub>g</sub>(m) &sum;<sub>h=0</sub><sup>d</sup> &beta;<sub>g,h</sub>X<sup>&minus;h</sup>
&nbsp;(and B<sub>g,d</sub>(m) = 0 for 24m &le; g).</p>
<p>With B<sub>g</sub> = B<sub>g,d<sub>g</sub></sub>, F<sub>K</sub>(n) = T<sub>K</sub>(B; n) uses only
totients and elementary functions. There is one array of rationals c<sub>g,j</sub>,
independent of K, such that for every fixed K &ge; 0 and U = E<sub>K</sub> or U = F<sub>K</sub></p>
<p class="display">a(n) &minus; U(n) = O<sub>K</sub>(&phi;(n)p(n)&thinsp;n<sup>&minus;(K+1)/4</sup>),</p>
<p>and the relative error O<sub>K</sub>(n<sup>&minus;(K+1)/4</sup>) is not
o(n<sup>&minus;(K+1)/4</sup>). If N<sub>g</sub> counts the zero-sum-free multisets in
C<sub>g</sub> (including the empty one), then c<sub>g,0</sub> = N<sub>g</sub>/g,
c<sub>g,1</sub> = 1 and g&thinsp;c<sub>g,j</sub> &isin; &#8484;.</p>

<h3>Table 1: the case K = 8 (E = E<sub>8</sub>, F = F<sub>8</sub>)</h3>
<p>Use row g only when g | n. Reproduce with {link("lean/verify_rows.py", "<code>lean/verify_rows.py</code>")} <code>--order 8</code>.</p>
{coef_table()}
<p>For a prime p<sub>0</sub> &gt; 9 only the first row occurs:
E(p<sub>0</sub>) = (p<sub>0</sub> &minus; 1)(p + &Delta;p + 9&Delta;<sup>2</sup>p + 68&Delta;<sup>3</sup>p + 500&Delta;<sup>4</sup>p)(p<sub>0</sub>).</p>

<h3>Theorem 1.3 (effective bound, verified in Lean)</h3>
<p>If n &ge; &lceil;exp(4&thinsp;900&thinsp;200)&rceil;, then a(n) &gt; 0 and</p>
<p class="display">max{{|a(n) &minus; E(n)|, |a(n) &minus; F(n)|}} / a(n) &le; 2e<sup>110400</sup> n<sup>&minus;9/4</sup> &lt; 1/(4n<sup>2</sup>).</p>
<p>This threshold is sufficient; the least valid threshold is unknown. The bound alone does
not justify rounding to the exact count. The final statement is in
{link("lean/A002956/TrimTheorem.lean", "TrimTheorem.lean")}; the build and audit are in
{link("lean/VERIFY.md", "lean/VERIFY.md")}.</p>
<p>At small n the approximations are far from a(n): see <a href="plot.html">exact values
against E and F</a> for n &le; {NMAX}.</p>

<h3>Earlier work and Pommerening's questions</h3>
<p>a(n) &minus; 1 is the number of indecomposable solutions of
x<sub>1</sub> + 2x<sub>2</sub> + &hellip; + (n&minus;1)x<sub>n&minus;1</sub> &equiv; 0 (mod n),
<a href="https://oeis.org/A096337">OEIS A096337</a>. Dixmier, Erd&#337;s and Nicolas
(<a href="https://users.renyi.hu/~p_erdos/1987-30.pdf">C. R. Acad. Sci. Paris 305 (1987)</a>)
proved a lower bound of order n<sup>1/2</sup>p(n)/(log n log log n). Pommerening
(<a href="https://arxiv.org/abs/1703.03708">arXiv:1703.03708</a>, &sect;7) asked four questions about
its size. Corollary 1.4 of the paper derives from a(n) ~ &phi;(n)p(n) that a(n) &minus; 1 = O(n p(n))
= O(exp(&pi;&radic;(2n/3))) and that (a(2<sup>r</sup>) &minus; 1)/(2<sup>r</sup>p(2<sup>r</sup>)) &rarr; 1/2:
his Questions 2&ndash;4 have affirmative answers and Question 1 fails for every large even n
(proved in Lean, namespace <code>A002956.Pommerening</code>). We found no later work that had answered them.</p>

<h3>Further reading</h3>
<ul>
<li>{link("paper/A002956-preprint.pdf", "Paper (PDF)")} &middot; {link("paper/A002956-preprint.tex", "TeX source")}</li>
<li>{link("paper/A002956-reference.pdf", "Supplement (PDF)")} &middot; {link("paper/A002956-reference.tex", "TeX source")}</li>
<li>{link("PROOF-OUTLINE.md", "Proof outline")}</li>
<li>{link("lean/VERIFY.md", "Lean project: build and audit")} &middot; {link("FORMALIZATION.md", "formalization map")}</li>
<li>{link("asymptotics/demo/README.md", "Computing a(n) at n = 11<sup>4000000</sup>")} &middot;
{link("asymptotics/practical/NOTES.md", "error diagnostics")}</li>
</ul>
</section>
"""
    return page("index.html", "Minimal zero-sum multisets in cyclic groups", body)


def coef_table():
    head = "<tr><th>g</th><th>d<sub>g</sub></th>" + "".join(
        f"<th>c<sub>g,{j}</sub></th>" for j in range(5)) + "</tr>"
    rows = []
    for g, row in C.items():
        cells = "".join(f'<td class="num">{q}</td>' for q in row)
        cells += "<td></td>" * (5 - len(row))
        rows.append(f"<tr><td>{g}</td><td>{len(row) - 1}</td>{cells}</tr>")
    return ('<table class="small coef"><thead>' + head + "</thead><tbody>\n"
            + "\n".join(rows) + "\n</tbody></table>")


def table_html(values, S):
    rows = []
    prev = 1
    for m in sorted(values):
        if m > prev + 1:
            gap = f"m = {prev + 1}" if m == prev + 2 else f"m = {prev + 1}&ndash;{m - 1}"
            rows.append(f'<tr class="gap"><td colspan="6">{gap}: not in this release</td></tr>')
        v = values[m]
        rows.append(
            f"<tr><td>{v['n']}</td><td>{m}</td><td class=\"num\">{v['a']}</td>"
            f"<td class=\"num\">{v['F']}</td><td>{E_(v['method'])}</td>"
            f"<td class=\"st-{E_(v['status'])}\">{E_(v['status'])}</td></tr>")
        prev = m
    if prev < NMAX:
        gap = f"m = {prev + 1}" if prev + 1 == NMAX else f"m = {prev + 1}&ndash;{NMAX}"
        rows.append(f'<tr class="gap"><td colspan="6">{gap}: not in this release</td></tr>')
    body = f"""
<p>m is the group order and a = a(m) = A002956(m). The enumeration indexes by
n = m &minus; 1 and counts F = a &minus; 1 (it leaves out the singleton {{0}}).
<code>verified</code>: the production value agrees with at least one independent source
(the tags are in the notes column of values.csv); <code>single-source</code>: one production program only.
{E_(S["verification"])} Methods are described in
{link("enumeration/METHOD.md", "METHOD.md")}. Download: {link("data/values.csv", "values.csv")}.</p>
<div class="scroll">
<table class="values">
<thead><tr><th>n</th><th>m</th><th>a</th><th>F = a &minus; 1</th><th>method</th><th>status</th></tr></thead>
<tbody>
{chr(10).join(rows)}
</tbody>
</table>
</div>
"""
    return page("table.html", "Exact values of A002956", body)


COL = {"a": "#257de0", "E": "#f47230", "F": "#00b894"}


def svg_plot(series, ylo, yhi):
    W, H = 960, 520
    L, R, T, B = 64, 24, 20, 52
    xlo, xhi = 0, 205

    def X(n):
        return L + (n - xlo) / (xhi - xlo) * (W - L - R)

    def Y(y):
        return T + (yhi - y) / (yhi - ylo) * (H - T - B)

    out = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" '
           f'role="img" aria-labelledby="t d" font-family="system-ui, sans-serif" font-size="13">',
           f'<title id="t">a(n), E(n) and F(n) divided by phi(n)p(n), n up to {NMAX}</title>',
           '<desc id="d">Exact ratio a(n)/(phi(n)p(n)) as blue dots, E(n)/(phi(n)p(n)) as orange squares '
           'and F(n)/(phi(n)p(n)) as green crosses. Values outside the plotted range are omitted.</desc>',
           f'<rect width="{W}" height="{H}" fill="#ffffff"/>']
    # grid and axes
    step = 0.5 if yhi - ylo <= 4 else 1
    y = math.ceil(ylo / step) * step
    while y <= yhi + 1e-9:
        out.append(f'<line x1="{L}" x2="{W - R}" y1="{Y(y):.1f}" y2="{Y(y):.1f}" stroke="#e6e6e6"/>')
        out.append(f'<text x="{L - 8}" y="{Y(y) + 4:.1f}" text-anchor="end" fill="#666666">{y:g}</text>')
        y += step
    for n in range(0, NMAX, 20):
        out.append(f'<line x1="{X(n):.1f}" x2="{X(n):.1f}" y1="{H - B}" y2="{H - B + 5}" stroke="#666666"/>')
        out.append(f'<text x="{X(n):.1f}" y="{H - B + 20}" text-anchor="middle" fill="#666666">{n}</text>')
    out.append(f'<line x1="{L}" x2="{W - R}" y1="{H - B}" y2="{H - B}" stroke="#666666"/>')
    if ylo < 1 < yhi:
        out.append(f'<line x1="{L}" x2="{W - R}" y1="{Y(1):.1f}" y2="{Y(1):.1f}" stroke="#191919" '
                   'stroke-dasharray="4 4"/>')
    out.append(f'<text x="{(L + W - R) / 2}" y="{H - 10}" text-anchor="middle" fill="#191919">'
               'group order n</text>')
    out.append(f'<text transform="translate(16 {(T + H - B) / 2}) rotate(-90)" text-anchor="middle" '
               'fill="#191919">value / (&#966;(n) p(n))</text>')
    # marks
    for key, pts in series.items():
        c = COL[key]
        for n, v in pts:
            if not (ylo <= v <= yhi):
                continue
            x, yy = X(n), Y(v)
            tip = f"<title>n={n}: {key}/(phi p) = {v:.4f}</title>"
            if key == "a":
                out.append(f'<circle cx="{x:.1f}" cy="{yy:.1f}" r="3.2" fill="{c}" stroke="#fff" '
                           f'stroke-width="1">{tip}</circle>')
            elif key == "E":
                out.append(f'<rect x="{x - 3.2:.1f}" y="{yy - 3.2:.1f}" width="6.4" height="6.4" '
                           f'fill="none" stroke="{c}" stroke-width="1.5">{tip}</rect>')
            else:
                out.append(f'<path d="M{x - 3.5:.1f} {yy - 3.5:.1f}l7 7m0 -7l-7 7" stroke="{c}" '
                           f'stroke-width="1.8">{tip}</path>')
    # legend
    # bottom right: empty for n >= 125, where every ratio is above 1.2
    lx, ly = W - R - 250, H - B - 70
    out.append(f'<rect x="{lx - 8}" y="{ly - 12}" width="250" height="70" fill="#ffffff" '
               'stroke="#e6e6e6"/>')
    items = [("a", "exact a(n)"), ("E", "E(n), colored partitions"), ("F", "F(n), elementary")]
    for i, (key, label) in enumerate(items):
        yy = ly + i * 21
        x = lx + 6
        c = COL[key]
        if key == "a":
            out.append(f'<circle cx="{x}" cy="{yy}" r="3.2" fill="{c}"/>')
        elif key == "E":
            out.append(f'<rect x="{x - 3.2}" y="{yy - 3.2}" width="6.4" height="6.4" fill="none" '
                       f'stroke="{c}" stroke-width="1.5"/>')
        else:
            out.append(f'<path d="M{x - 3.5} {yy - 3.5}l7 7m0 -7l-7 7" stroke="{c}" stroke-width="1.8"/>')
        out.append(f'<text x="{x + 14}" y="{yy + 4}" fill="#191919">{label}</text>')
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


def plot_html(rows, ylo, yhi, check_lines):
    hidden = {k: [r["n"] for r in rows if r[k] is not None and not (ylo <= r[k] <= yhi)]
              for k in ("ra", "rE", "rF")}
    hid_txt = "; ".join(
        f"{len(v)} of {name}, all at n &le; {max(v)}" for name, v in
        (("exact", hidden["ra"]), ("E", hidden["rE"]), ("F", hidden["rF"])) if v) or "none"
    missing = [r["n"] for r in rows if r["ra"] is None]

    def f(x, d=4):
        return "&ndash;" if x is None else f"{x:.{d}f}"

    trs = "\n".join(
        f"<tr><td>{r['n']}</td><td class=\"num\">{f(r['ra'])}</td><td class=\"num\">{f(r['rE'])}</td>"
        f"<td class=\"num\">{f(r['rF'])}</td><td class=\"num\">{f(r['eE'], 3)}</td>"
        f"<td class=\"num\">{f(r['eF'], 3)}</td></tr>" for r in rows)
    last = max((r for r in rows if r["ra"] is not None), key=lambda r: r["n"], default=None)
    lastline = ""
    if last:
        lastline = (f"<p>At n = {last['n']}, the largest n with an exact value, the relative errors are "
                    f"(a &minus; E)/a = {last['eE']:.3f} and (a &minus; F)/a = {last['eF']:.3f}.</p>")
    body = f"""
<p>Each value is divided by the leading term &phi;(n)p(n). E and F are the paper's K = 8
approximations (Table 1 and Theorem 1.2 on the <a href="index.html">overview</a>), computed
by <code>docs/build.py</code> with exact rationals for E and 60-digit decimals for F. The
dashed line is the leading term (ratio 1). Hover a mark for its value; the same numbers
are in the table below.</p>
<figure>
<img src="ratio.svg" width="960" height="520" alt="Exact a(n), E(n) and F(n) divided by phi(n)p(n) for n from 2 to {NMAX}; the table below lists every value.">
<figcaption>Group order n from 2 to {NMAX}. Plotted range {ylo:g} to {yhi:g}; values outside it
are omitted ({hid_txt}). Exact values missing from this release: {ranges(missing) or 'none'}.</figcaption>
</figure>
<p>The expansion is asymptotic: its relative error is O(n<sup>&minus;9/4</sup>) as n grows,
and the proved bound 1/(4n<sup>2</sup>) holds only for n &ge; &lceil;exp(4&thinsp;900&thinsp;200)&rceil;.
At n &le; {NMAX} the omitted terms still dominate, so E and F differ from a(n) by tens of
percent. The scatter in each series follows the divisors of n.</p>
{lastline}
<h2>Check of the implementation</h2>
<p>Before writing these pages the build recomputes E(n) and F(n) at the sample points recorded
in {link("asymptotics/practical/checks.txt", "asymptotics/practical/checks.txt")}
(output of the paper's {link("asymptotics/practical/scale_check.py", "scale_check.py")}) and stops on any
difference:</p>
<ul>
{"".join(f"<li><code>{E_(s)}</code></li>" for s in check_lines)}
</ul>
<details>
<summary>Data table (n, ratios to &phi;(n)p(n), relative errors)</summary>
<div class="scroll">
<table class="values">
<thead><tr><th>n</th><th>a/&phi;p</th><th>E/&phi;p</th><th>F/&phi;p</th><th>(a&minus;E)/a</th><th>(a&minus;F)/a</th></tr></thead>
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
<p>All paths are relative to the repository root. Full details:
{link("enumeration/README.md", "enumeration/README.md")}.</p>

<h2>Exact values (enumeration/)</h2>
<p>Requirements: Rust (stable) and cargo, a C++17 compiler, and optionally the CUDA toolkit 12.x
or 13.x for the GPU programs. The CPU programs need an x86-64 CPU with BMI2 (about 2013 or later);
the GPU programs need compute capability 7.5 or higher.</p>
<pre><code>cd enumeration
make cpu                 # CPU programs and the checker, no CUDA needed
make gpu ARCHS=120       # optional: GPU programs for one architecture
./reproduce.sh small     # build, then check every program against values.csv on small m
./reproduce.sh full      # recompute m = 2..{NMAX} and compare (long)
FROM=150 TO=160 ./reproduce.sh full   # a sub-range
./a002956 100            # one value: m=100 F=...
./a002956 --backend cpu --threads 8 60 70</code></pre>
<p><code>reproduce.sh small</code> takes about 15&ndash;25 min on 4 CPU threads, plus about 4 min for
the GPU tier. The full run is measured in GPU-days for the primes near 200; see the timing table in
the README.</p>
<h3>The driver and backends</h3>
<p><code>enumeration/a002956</code> picks a backend per machine:</p>
<table class="small">
<thead><tr><th>backend</th><th>when</th><th>programs</th></tr></thead>
<tbody>
<tr><td>GPU, 128-bit CAS</td><td>compute capability &ge; 9.0</td><td><code>zsg</code> (m &lt; 5), <code>rfg</code> (prime m), <code>sgg</code> (composite m)</td></tr>
<tr><td>GPU, 64-bit lock-then-publish claim</td><td>compute capability 7.5&ndash;8.9</td><td>the same binaries</td></tr>
<tr><td>CPU</td><td>no GPU or no CUDA toolkit</td><td><code>zsc</code> (prime m), <code>sgmemo</code> (composite m)</td></tr>
</tbody>
</table>
<p>Independent checkers (brute force, a residue DP, a block DP for primes, two canonical rules,
CPU against GPU) are run by <code>tests/run_tests.sh</code>. The method is in
{link("enumeration/METHOD.md", "METHOD.md")} and the lemmas it relies on are proved in
{link("enumeration/PROOFS.md", "PROOFS.md")}. Production logs: {link("data/logs", "data/logs/")}.</p>

<h2>Lean formalization (lean/)</h2>
<p>Lean 4.19.0 with Mathlib v4.19.0 (pinned in <code>lean-toolchain</code> and
<code>lake-manifest.json</code>). Install elan, then in <code>lean/</code>:</p>
<pre><code>lake exe cache get
LEAN_NUM_THREADS=1 lake build A002956
lake env lean -j1 -DElab.async=false Audit.lean
python3 verify_rows.py             # independent check of the nine Laurent numerators
python3 verify_rows.py --order 8   # prints Table 1</code></pre>
<p>See {link("lean/VERIFY.md", "lean/VERIFY.md")} for a sequential rebuild
(<code>lake env python3 verify_serial.py</code>), the statements to inspect and the map from
the supplement to the Lean files.</p>

<h2>Asymptotics at huge n (asymptotics/)</h2>
<p>{link("asymptotics/demo/README.md", "asymptotics/demo")} recovers the first 25 digits and the
decimal length of a(11<sup>4000000</sup>) from F(n). It needs 64-bit Linux, a C++17 compiler,
GMP, MPFR and Python 3:</p>
<pre><code>cd asymptotics/demo
sh reproduce.sh</code></pre>
<p>{link("asymptotics/practical/NOTES.md", "asymptotics/practical")} has two stdlib-only checks of
how small a common threshold for E and F could be:</p>
<pre><code>cd asymptotics/practical
python3 -B interval_witness.py
python3 -B scale_check.py</code></pre>

<h2>This site</h2>
<pre><code>python3 docs/build.py      # writes docs/_site/</code></pre>
<p>Standard library only. The GitHub Pages workflow runs the same command on every push to
<code>main</code>.</p>
"""
    return page("reproduce.html", "Build and reproduce", body)


CSS = """:root { --text: #191919; --muted: #666666; --line: #e3e3e3; --accent: #1b64be; --bg: #ffffff; --soft: #f6f6f4; }
* { box-sizing: border-box; }
body { margin: 0; color: var(--text); background: var(--bg);
  font: 17px/1.6 Georgia, "Times New Roman", serif; }
header, main, footer { max-width: 62rem; margin: 0 auto; padding: 0 1.25rem; }
header { border-bottom: 1px solid var(--line); padding-top: .8rem; padding-bottom: .6rem;
  font-family: system-ui, sans-serif; font-size: .95rem; }
header .site { margin: 0 0 .3rem; color: var(--muted); }
nav a { margin-right: 1.1rem; }
nav a[aria-current] { font-weight: 600; color: var(--text); text-decoration: none; }
a { color: var(--accent); }
h1 { font-size: 1.8rem; line-height: 1.25; margin: 1.4rem 0 1rem; }
h2 { font-size: 1.35rem; margin-top: 2rem; border-bottom: 1px solid var(--line); }
h3 { font-size: 1.08rem; margin-top: 1.5rem; }
.display { margin: .8rem 0 .8rem 1.5rem; }
.note, figcaption, footer { color: var(--muted); font-size: .92rem; }
footer { border-top: 1px solid var(--line); margin-top: 3rem; padding-top: .5rem; padding-bottom: 2rem; }
code, pre { font-family: ui-monospace, "DejaVu Sans Mono", monospace; font-size: .86em; }
pre { background: var(--soft); padding: .8rem 1rem; overflow-x: auto; border-radius: 4px; }
table { border-collapse: collapse; margin: .8rem 0; font-family: system-ui, sans-serif; font-size: .9rem; }
th, td { padding: .25rem .7rem; border-bottom: 1px solid var(--line); text-align: left; vertical-align: top; }
th { border-bottom: 2px solid var(--text); }
td.num { text-align: right; font-variant-numeric: tabular-nums; }
.coef td { text-align: right; }
tr.gap td { color: var(--muted); font-style: italic; background: var(--soft); }
.st-single-source { color: #8a4b00; }
.scroll { overflow-x: auto; }
figure { margin: 1rem 0; overflow-x: auto; }
figure img { max-width: 100%; height: auto; border: 1px solid var(--line); }
ul.facts li { margin: .2rem 0; }
details { margin: 1.5rem 0; }
summary { cursor: pointer; font-family: system-ui, sans-serif; }
"""


def main():
    ap_ = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap_.add_argument("--values", default=str(ROOT / "data" / "values.csv"))
    ap_.add_argument("--out", default=str(HERE / "_site"))
    args = ap_.parse_args()

    values = read_values(args.values)
    S = fv_summary(fv_load(Path(args.values)))
    approx = Approx(NMAX)
    check_lines = self_check(approx, values)
    for s in check_lines:
        print("check:", s)

    rows = plot_data(approx, values)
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
        "index.html": index_html(values, S),
        "table.html": table_html(values, S),
        "plot.html": plot_html(rows, ylo, yhi, check_lines),
        "reproduce.html": reproduce_html(),
        "ratio.svg": svg_plot(series, ylo, yhi),
        "style.css": CSS,
        ".nojekyll": "",
    }
    for name, text in files.items():
        (out / name).write_text(text, encoding="utf-8")
    print(f"wrote {len(files)} files to {out} ({len(values)} values, max m = {max(values) if values else '-'})")


if __name__ == "__main__":
    main()
