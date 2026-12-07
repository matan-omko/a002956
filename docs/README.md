# Project site

`python3 docs/build.py` reads `data/values.csv` and writes the static site to `docs/_site/`
(ignored by git): `index.html`, `table.html`, `plot.html` (with `ratio.svg`),
`reproduce.html` and `style.css`. It needs only the Python 3.8+ standard library, uses no
JavaScript, and runs in well under a second. `--values PATH` and `--out DIR` override the
defaults. `.github/workflows/pages.yml` runs the same command on every push to `main` and
deploys `docs/_site/` to GitHub Pages. In the repository settings, set Pages to "GitHub Actions".

Links to repository files (paper, supplement, Lean, code, data) are built from `REPO_URL` at
the top of `build.py` (currently `https://github.com/matan-omko/a002956/blob/main`).

Rows missing from `values.csv` are shown as gaps in the table, listed on the overview, and left out
of the plot. The coverage and verification sentences come from `summary()` in `tools/fill_values.py`,
the same function that writes the papers' macros and the README block.

## The approximations E(n) and F(n)

`plot.html` compares the exact a(n) (n = group order = column `m`) with the paper's K = 8
approximations E = E_8 and F = F_8 (Theorem 1.2, equations (1.1)-(1.2) and Table 1 of
`paper/A002956-preprint.pdf`), all divided by phi(n)p(n). `build.py` implements them directly
from the paper's text: E with exact rationals and integer colored partition numbers, F with
60-digit `decimal` arithmetic (pi by Machin's formula).

Verification record (checked on every build; the build stops on any mismatch):

- **Coefficients.** The c_{g,j} array in `build.py` equals Table 1 of the paper and the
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
