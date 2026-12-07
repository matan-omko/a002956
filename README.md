# Counting minimal zero-sum multisets in cyclic groups

**Matan Sokolovsky · 6 December 2026**

Start with the [article](paper/A002956-preprint.pdf). The example in the cyclic group of order six explains why ordinary partitions almost suffice and where the first correction comes from.

## What is proved

A002956 counts nonempty multisets of residues modulo n whose sum is zero and which have no proper nonempty zero-sum submultiset. The singleton zero counts once. Multiplying by a unit may give a different multiset, which counts separately.

Let p(n) be the partition function and φ(n) Euler’s totient. As n grows through all positive integers,

    a(n) ~ φ(n)p(n) ~ φ(n) exp(π√(2n/3)) / (4√3 n).

The first relative correction is zero for odd n. For n ≡ 2 modulo 4 it is (32/3)^(1/4) n^(−1/4). For multiples of four it is half as large.

The divisor expansion gives two approximations at every fixed order K. Their relative errors are O_K(n^(-(K+1)/4)), sharp for each formula. Taking K = 8 gives the nine-row formulas E (colored partitions) and F (elementary functions and totients) in Table 1 of the article. For every integer n ≥ ⌈exp(4,900,200)⌉, Lean verifies that a(n) > 0 and

    max(|a(n) − E(n)|, |a(n) − F(n)|) / a(n)
        ≤ 2 exp(110400) n^(−9/4) < 1/(4n²).

The threshold is sufficient and has 2,128,130 decimal digits. The least valid threshold is unknown. This relative error bound alone cannot justify rounding to the exact count.

Separately, an exact enumeration gives a(n) for all n ≤ 201 ([data/values.csv](data/values.csv), article §6, supplement §12.5).

## Where to look

| Question | Start here |
|---|---|
| How does the argument work? | [Proof outline](PROOF-OUTLINE.md) and [article source](paper/A002956-preprint.tex) |
| Full technical and computational details | [Supplement](paper/A002956-reference.pdf), with its own numbering, and [source](paper/A002956-reference.tex) |
| Which statement is which Lean theorem? | [Formalization map](FORMALIZATION.md), [build guide](lean/VERIFY.md) and [audit transcript](lean/audit.txt) |
| Where is the final theorem? | [TrimTheorem.lean](lean/A002956/TrimTheorem.lean) and [TrimLocal.lean](lean/A002956/TrimLocal.lean) |
| How can I reproduce the coefficients? | [Table calculator](lean/verify_rows.py) and [adaptive estimate](lean/adaptive.py) |
| What is practical at astronomical n? | [Large-input computation](asymptotics/demo/README.md) and [threshold diagnostics](asymptotics/practical/NOTES.md) |
| How are the exact values computed? | [Method](enumeration/METHOD.md), [proofs](enumeration/PROOFS.md) and [values](data/values.csv) |

The example takes n = 11^4,000,000, where only one row contributes. The interval programs recover the first 25 digits of a(n) and its full [decimal length](asymptotics/demo/digit-count.txt), which itself has 2,082,786 digits. Lean proves the estimate and the scaled formula; the interval programs and outputs are separate numerical work.

The Lean project uses Lean 4.19.0 and Mathlib v4.19.0; external dependencies are fetched separately. The audit of 5,427 theorem declarations in 365 modules finds only propositional extensionality, classical choice and quotient soundness.

## Repository layout

| path | contents | licence |
|---|---|---|
| `paper/` | the article and the supplement (PDF and LaTeX source); `values-table.tex` is generated from `data/values.csv` | CC BY 4.0 (`paper/LICENSE`) |
| `lean/` | the Lean 4 project (unchanged from the author's build; see `lean/VERIFY.md`) | MIT |
| `asymptotics/` | `demo/` (n = 11^4,000,000) and `practical/` (threshold diagnostics) | MIT |
| `enumeration/` | exact-count programs: CPU (Rust) and GPU (CUDA) counters, checkers, tests, method, proofs, lemma map; see [enumeration/README.md](enumeration/README.md) | MIT |
| `data/` | [values.csv](data/values.csv) (n, m, a, F, method, binary_md5, status, notes) and per-value run-log summaries in `logs/` | MIT |
| `docs/` | the project site, [matan-omko.github.io/a002956](https://matan-omko.github.io/a002956/), built by `docs/build.py` | MIT |
| `tools/` | `build_values.py` (data/values.csv from run logs), `fill_values.py` (paper tables), `make_archive.sh` (SHA256SUMS, PDFs, release archive) | MIT |

## Exact values: quick start

```
make -C enumeration cpu checkers        # CPU programs, no CUDA needed
enumeration/a002956 60                  # m=60 F=... (F = a(60) - 1)
enumeration/reproduce.sh small          # every program against data/values.csv on small n
make -C enumeration gpu                 # GPU programs (CUDA 12/13, compute capability 7.5 or higher)
```

In `data/values.csv`, `status` is `verified` when at least two independent methods agree and `single-source`
otherwise (e.g. the primes near 200). `enumeration/README.md` lists backends and measured run times.

## Licence, citation and acknowledgement

Code (including `lean/`) is MIT-licensed ([LICENSE](LICENSE)); the texts in `paper/` are CC BY 4.0. Cite via
[CITATION.cff](CITATION.cff). Source: https://github.com/matan-omko/a002956

AI agents (OpenAI Codex, Anthropic Claude) assisted with the research, formalization, computations and writing.
