# Building the A002956 site

Run from the repository root with Python 3.8 or later. The generator uses only the standard library.

~~~sh
python3 docs/build.py --audit
python3 -m http.server 8000 --directory docs/_site
~~~

Open [the preview](http://localhost:8000/). The five existing URLs still work. The overview derives the leading term and the first correction from the all-order expansion in Paper I (`mastereq`). The mathematical details page derives the three approximations and lets readers select the rows for a given group order. The exact values and comparison pages carry the computational material. The verification page links to the Lean declarations, including the growing-order results for the actual count. The existing numerical comparison continues to use unit spacing.

## Sources and checks

- Keep the companion source and PDF in `divisor-recovery/paper/`. The build copies the two PDFs to the established public filenames `A002956-preprint.pdf` and `Divisor-recovery.pdf`. The joint proof project belongs in `extensions/lean/`. The build checks that each linked theorem occurs in its indicated file.
- Keep both `paper/A002956-preprint.tex` and its matching PDF. The generator copies the PDF and takes the divisor sum, elementary approximation, common error estimate and polynomial parity law from the TeX displays labelled `eq:sum`, `eq:bessel`, `eq:expansion` and `eq:parity`.
- The growth section reads the rounded spacing, partition error estimate and sharp limit from `mesh`, `exactE` and `type`. The build also checks for the theorem and derivation labels `main`, `eq:strongloc`, `even`, `change`, `grow` and `transition`.
- The arithmetic section uses `cost` and `split` from Paper I. Keep the labels `arith` and `gap` for the arithmetic law and factorization criterion. Its deep asymptotic statement concerns a sufficiently small fixed ratio of order to square root of input. The plots remain the original unit-step, fixed-order comparison.
- Keep `thm:first`, `thm:main`, `coro:eight` and `tab:nine`. The build checks the overview against the first theorem, compares every entry and cutoff in the nine-row table with the numerical implementation, and stops if a required label is missing or duplicated. `--audit` reports the source lines. Review the explanatory prose and the Lean links when changing a statement.
- The generator reads `data/values.csv` and imports the coverage calculation from `tools/fill_values.py`. The group order is column `m`. Column `n` is the implementation index `m − 1`. Column `F` omits the singleton zero. The table displays the source status of each count.
- The comparison evaluates `E_8` with rational arithmetic and `F_8` with 60-digit decimals. It checks four sample orders and, when the counts are available, two minima against reference values stored in the generator, taken from the [original calculation log](https://github.com/matan-omko/a002956/blob/797de46f40af0bacf5f3bfda351783a241dd1c93/asymptotics/practical/checks.txt). Use ordinary Python without `-O` so the numerical assertions run. These checks and the exact counts are separate from the Lean audit.
- `docs/katex/` contains KaTeX 0.19.1, the auto-render extension, woff2 fonts and the MIT license. The generated pages load all scripts, fonts, plots and both PDFs locally. Repository links use `REPO_URL` in `docs/build.py`.

## Publication

`--values PATH` selects another CSV and `--out DIR` selects another output directory. Use a fresh output directory to exclude files left by older builds. Publish the generated site only. Keep the build script, notes and vendored assets in version control.

The existing workflow in `.github/workflows/pages.yml` runs `python3 docs/build.py` on pushes to `main` and publishes `docs/_site/`. Choose **GitHub Actions** as the Pages source. No workflow or route changes are required.
