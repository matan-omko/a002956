# enumeration: exact counts of minimal zero-sum sequences over Z_m, m ≤ 201

**Index convention.** In this directory and in `data/values.csv`, m is the group order (the paper's and the website's n), and n = m − 1 is an implementation index, not the group order. F(n) = a(m) − 1 is the count without the singleton {0} (ℓ(m) in the paper, OEIS A096337); it is unrelated to the paper's approximation F.

This repository computes **F(n) = A002956(n+1) − 1** exactly, targeting n = 1..200 (m = n + 1 = 2..201; see `data/values.csv` and the top-level README for current coverage), where
[OEIS A002956](https://oeis.org/A002956) counts the minimal zero-sum sequences over the cyclic group Z_m. Equivalently,
F(n) is the number of non-zero vectors x ∈ ℕⁿ with Σ i·xᵢ ≡ 0 (mod n+1) that are not the sum of two such vectors.
The "− 1" removes the one-element sequence {0}.

Every value is an exact integer. No program in this repository samples or approximates, and any failed internal
check aborts a run without printing a value.

## Results

`../data/values.csv` holds one row per n, with these columns:

- `n` (implementation index m − 1, not the group order), `m` (the group order, = n + 1), `a` (= A002956(m)), `F` (= a − 1 = ℓ(m), the count without {0});
- `method`: the program that produced the value, and `binary_md5` where it was recorded;
- `status`: `verified` (at least two independent sources agree) or `single-source`;
- `notes`: the independent checks (section 7 of `METHOD.md`) or the run log under `../data/logs/`.

| range | status |
|---|---|
| m = 2..181 | complete; every value has at least one independent check, most have several |
| m = 182..201 | composite m from the GPU subgroup memo `sgg`; F(197), F(199) from the prime counter `rfg`; F(191), F(193) from `zsg`. Check `values.csv` for the rows present in this release. |

The first values (m = 2..39) agree with OEIS A002956. The largest values are about 10¹⁵.

## How it works (short)

- **Base search.** An MZS T minus one copy of its largest element is a zero-sum-free sequence S whose
  completion −σ(S) is ≥ max(S). The search walks the zero-sum-free sequences with a bitset of the forbidden next
  elements (one bit test, one rotate, one OR per step).
- **Symmetry.** The unit group (Z/m)* acts on sequences. Only one canonical representative per orbit is searched,
  with an exact rational weight. Two different canonical rules ("ratio" and "top") check each other.
- **Composite m.** A subgroup-chain memo splits each sequence at a subgroup pZ_m. It merges equal states
  ("keys") and counts each distinct key once.
- **Prime m.** These have no subgroup. A dedicated counter `rfg` uses first-gap prefixes, a prefix DP and the
  peak-ratio canonical rule.

`METHOD.md` describes the method in full. `PROOFS.md` proves every lemma the programs rely on (Lemmas 0–24),
including the GPU-specific ones.

## Layout

```
a002956                driver: picks a backend (GPU with 128-bit CAS / GPU with 64-bit claim / CPU) and a program per m
cpu/                   Rust crate (cargo): src/lib.rs shared bitset + exact arithmetic (gcd, phi, D = lcm(1..40))
  src/bin/zsc.rs       CPU orbit DFS, rules ratio and top
  src/bin/sgmemo.rs    CPU subgroup-chain memo
  src/bin/bf.rs        brute-force checker (no symmetry, re-verifies each sequence)
  src/bin/dp.rs        residue DP checker (shares no code with the DFS)
gpu/zsg.cu             GPU orbit DFS (warp-cooperative), dead-end filter; -DDMERGE: double merge for primes
gpu/sgg.cu             GPU subgroup-chain memo; one source for sm_75..sm_120
gpu/rfg.cu, rfg_host.inc   GPU prime counter (first-gap prefixes + peak-ratio rule), built -DRFG -DMINB=5
gpu/devinfo.cu         prints the compute capability (used by the driver)
checkers/logblock.cpp  independent block-DP checker for primes ≤ 127
tests/                 run_tests.sh (test tiers), compare.py (compares "m=M F=..." lines with ../data/values.csv)
docs/LEMMAS.md         lemma map: each lemma the code relies on and where it is proved
METHOD.md, PROOFS.md   method and proofs
../data/values.csv     the results; ../data/logs/ per-value run-log summaries
../tools/              build_values.py (rebuilds data/values.csv), make_archive.sh (SHA256SUMS + release archive)
```

Every program accepts `prog M` or `prog LO HI` and prints one line per m: `m=M F=... nodes=... t=...s`, with
extra fields per program.

## Build

You need:

- Rust (stable, edition 2021) and cargo, for the CPU programs;
- a C++17 compiler, for the checker;
- optionally the CUDA toolkit (12.x or 13.x, nvcc), for the GPU programs.

```
make            # CPU programs + checker; GPU programs too if nvcc is found
make cpu        # CPU only, no CUDA needed
make gpu        # GPU programs for sm_75, sm_86, sm_87, sm_120 + compute_90 PTX
make gpu ARCHS=120   # one target only (faster build)
```

`sgmemo` uses the x86-64 BMI2 instruction `pext`, so the CPU programs need an x86-64 CPU from about 2013 or later.
The GPU programs need compute capability 7.5 or higher.

## Reproduce

```
./reproduce.sh small    # build, then check every program against values.csv on small m (CPU ~15-25 min, GPU ~4 min)
./reproduce.sh full     # recompute m = 2..201 with the driver and compare (long; see the times below)
FROM=150 TO=160 ./reproduce.sh full   # a sub-range
./a002956 100           # one value: m=100 F=...
./a002956 --backend cpu --threads 8 60 70
```

The test tiers in `tests/run_tests.sh` are listed below. Each prints `compare: ok=K bad=0` per program.

- `quick`: small ranges of everything built.
- `cpu`: `zsc` (both rules) for m ≤ 60, `dp` for m ≤ 56 (4 GB; m = 60 needs about 8 GB), `bf` for m ≤ 57,
  `sgmemo` for 4..100, `logblock` on the primes 3..53.
- `gpu`: `zsg` (ratio, top, DMERGE) for m ≤ 60, `sgg` for 4..120, `rfg` on the primes 11..113.
- `gpu-claim64`: `sgg` with the sm < 90 slot claim forced on.
- `driver`: the `./a002956` driver.

## Backends and expected run times

The driver `./a002956` picks a backend per machine:

| backend | when | programs |
|---|---|---|
| GPU, 128-bit CAS | compute capability ≥ 9.0 (e.g. RTX 50xx, H100) | `zsg` (m < 5), `rfg` (prime m), `sgg` (composite m) |
| GPU, 64-bit lock-then-publish claim | compute capability 7.5–8.9 (e.g. RTX 20xx/30xx/40xx, Jetson AGX Orin) | the same binaries; `sgg` claims hash slots in two steps (PROOFS.md Lemma 16) |
| CPU | no GPU or no CUDA toolkit | `zsc` (prime m), `sgmemo` (composite m); `--threads N` |

These are measured wall-clock times, not projections:

| task | RTX 5070 Ti (sm_120) | Jetson AGX Orin (sm_87, MAXN) | CPU (21 threads, desktop x86-64) |
|---|---|---|---|
| test tier `gpu` / `cpu` (4 threads) | about 3-4 min | – | about 15-25 min |
| `sgg` / `sgmemo`, composites | 4..140: ~78 s in total | – | `sgmemo` m = 140: 64 s; m = 170: 29 min |
| `zsc`, prime m = 113 / 131 | – | – | 139 s / 2056 s |
| `rfg`, p = 113 / 131 / 139 | – | 6.2 s / 30.4 s / 61.8 s | – |
| `sgg` production, m = 183 / 184 / 188 | 82 s / 94 s / 98 s | – | – |
| `sgg` production, m = 182 / 189 / 192 / 196 | 268 s / 322 s / 388 s / 311 s | – | – |
| `sgg` production, m = 195 | 1077 s | – | – |
| `rfg` production, p = 199 / 197 | – | about 5 h / 4 h (estimate before the run; see `../data/logs/`) | – |

Here is what the full table costs:

- **Composites 182–201** take about 2.5–4 GPU-hours on an RTX 5070 Ti. m = 187 and 198 are the slowest, at up
  to about 1–2 h each.
- **The primes near 200** dominate the rest. Allow about 9 h on a Jetson AGX Orin for 197 and 199. A desktop
  GPU of the RTX 5070 Ti class should be several times faster.
- **The CPU backend** grows by about 1.1–1.2× per unit of m. It stays practical, at hours per value, up to about
  m = 140 for primes and m = 175 for composites. Beyond that it needs days to weeks.

On a GPU with less memory, `sgg` sizes its key table from free memory. When the table fills, it redoes the level
in more slices, which costs time but never correctness.

## Verification

Each shipped program reproduces values.csv on its test range. The GPU sources were cleaned up for release by
removing experiment-only switches and unused kernels. Their compiled device code (SASS) is byte-identical to the
production builds for sm_87 and sm_120.

The independent checks are:

- brute force (m ≤ 57);
- the residue DP (m ≤ 60);
- the block DP `logblock` (primes ≤ 79);
- two canonical rules (ratio and top);
- CPU vs GPU, and orbit DFS vs memo;
- for prime m, the unit-group congruence (PROOFS.md Lemma 11).

Some values still have only one source, among them F(197) and F(199). `../data/values.csv` marks each such value
`single-source`.

## Licence

MIT, see `../LICENSE`.
