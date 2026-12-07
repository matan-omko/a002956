# Project site

`python3 docs/build.py` reads `data/values.csv` and `paper/A002956-preprint.tex` and writes the static
site to `docs/_site/` (ignored by git): `index.html` (overview), `details.html` (mathematical details),
`table.html` (exact values), `plot.html` (numerical comparison, with `ratio.svg` and `ratio-narrow.svg`),
`reproduce.html` (verification and reproduction), `style.css`, `site.js` and a copy of `docs/katex/`.
It needs only the Python 3.8+ standard library. `--values PATH` and `--out DIR` override the defaults;
`--audit` prints the preprint line of every displayed formula. `.github/workflows/pages.yml` runs the
same command on every push to `main` and deploys `docs/_site/` to GitHub Pages. In the repository
settings, set Pages to "GitHub Actions".

## Sources of the content

- **Formulas.** Every displayed result is cut from the preprint source at build time (`tex()` and
  `check()` in `build.py`), so the site shows the article's own TeX. The build stops if a formula, a
  theorem label, a reference URL or Table 1 is missing from the preprint or differs from it.
- **Coverage and verification.** The sentences come from `summary()` in `tools/fill_values.py`, the
  same function that writes the papers' macros and the README block; the list of counterexamples to
  Pommerening's Question 1 comes from `pommerening_q1()` there. Rows missing from `values.csv` are
  shown as gaps in the table, listed on the overview, and left out of the plot.
- **Error statements.** The sentences about the observed errors of E and F (overview, section 7, and
  `plot.html`) are generated from the computed errors (`error_facts()`), not written by hand.
- **Periodicity example.** The table of gcd classes for K = 2 and the list of periods Q for small K on the
  overview (section 5) are computed by `period_example()` from the weights w_g and Q = L_* rad(L_*); the build
  checks the K = 8 case against the preprint's 529 200 and 180.
- **Pommerening's questions.** The four questions are cut from the preprint's quotation of [Pom, §7]. The sign criterion, eventual count and limiting spectrum on the overview are extracted from Theorems 1.5 and 1.6.
- **Index convention.** On every page n is the group order. In `values.csv` the column `m` is the group
  order, `n` is the implementation index m − 1, and `F` is ℓ(n) = a(n) − 1 (A096337), unrelated to the
  approximation F(n). `table.html` states this.
- **Links** to repository files are built from `REPO_URL` at the top of `build.py` (currently
  `https://github.com/matan-omko/a002956/blob/main`).
- **KaTeX** 0.19.1 is vendored in `docs/katex/` (from the npm package `katex@0.19.1`, integrity
  `sha512-jG8uKntjSEcm2EpQOh0XturpPuuC9r3Sq5HLHdsFdWZT27E672SF19QEi+of0/YeOy15lDgRhKvr5614uRrEfA==`;
  `katex.min.js`, `katex.min.css`, `contrib/auto-render.min.js`, the woff2 fonts and the MIT licence).
  The pages load nothing from other hosts.

## The approximations E(n) and F(n)

`plot.html` compares the exact a(n) (n = group order = column `m` of values.csv) with the paper's K = 8
approximations E = E_8 and F = F_8 (Theorem 1.2, equations (1.1)-(1.2) and Table 1 of
`paper/A002956-preprint.pdf`), all divided by phi(n)p(n). `build.py` implements them directly
from the paper's text: E with exact rationals and integer colored partition numbers, F with
60-digit `decimal` arithmetic (pi by Machin's formula).

Verification record (checked on every build; the build stops on any mismatch):

- **Coefficients.** The c_{g,j} array in `build.py` equals Table 1 of the paper (checked against the
  preprint source on every build) and the
  output of `python3 lean/verify_rows.py --order 8` (run 2026-12-06; identical, 9 rows).
- **Samples.** `asymptotics/practical/checks.txt` (output of the paper's `scale_check.py`)
  lists E, F and the n^2-scaled relative errors at four n. `build.py` reproduces all of
  them exactly at the printed precision:

  | n | a(n) | E(n) | F(n) | n^2 abs. rel. err. E / F |
  |---:|---:|---:|---:|---|
  | 11 | 348 | -44200 | 4073.4141387135 | 15489.390804598 / 1295.330778116 |
  | 83 | 4337310912 | 2938843100 | 3031450210.9875979363 | 2221.202250042 / 2074.113327773 |
  | 100 | 31647300107 | 18135430120 | 18019272110.0536446215 | 4269.517444242 / 4306.221368290 |
  | 125 | 707022579779 | 465156597420 | 466243882766.4306555058 | 5345.170129560 / 5321.141429454 |

- **Minimum errors.** When `values.csv` has every m <= 125, the build also recomputes the
  smallest n^2-scaled relative errors over n <= 125 and matches `checks.txt`: 52.54936351 for
  E at n = 54 and 20.53045262 for F at n = 50 (with the values.csv of 2026-12-06: match).
- The a(n) in the samples agree with `values.csv`, and `values.csv` agrees with all 124
  overlapping rows of `asymptotics/practical/exact125.csv`.

Not checked here: the theorems themselves (see `lean/VERIFY.md`) and the huge-n demo in
`asymptotics/demo/`. The plotted range is 0 to 6; the caption lists how many E and F values
at small n fall outside it (E is negative or very large there).
