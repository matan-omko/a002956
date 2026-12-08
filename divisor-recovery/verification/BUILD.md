# Verification record for Paper II

Both clean source builds completed on 8 December 2026 with Lean 4.19.0 and mathlib v4.19.0, revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The release pins the Git dependencies in **lean/lake-manifest.json**. Reproduction requires elan, Git, Python 3.9 or later, network access for the initial download, and enough disk space for the mathlib cache.

The original audit covers the general theory and the original counting application. The extra §5 deductions use [the separate joint project](../../FORMALIZATION.md). Its proofs are checked independently. Keep `lean/A002956` linked to `../../lean/A002956`.

## Reproduce from the divisor-recovery directory

~~~sh
sha256sum -c verification/SHA256SUMS
cd lean
lake exe cache get
lake env python3 verify.py --general -j 5
lake env python3 verify.py -j 6
~~~

Reduce the job counts to fit the machine. The two builds are independent. The general command starts at General.lean, reaches 34 local modules and imports no counting modules. The full command starts at DivisorMinimax.lean, reaches 38 Paper II modules plus 219 Paper I modules, then runs Audit.lean. Each run compiles local sources in dependency order into a fresh temporary output directory with `lean -j1 -DElab.async=false`. Each compiler sees that directory first. The script deletes the temporary outputs on exit.

The verification runs used locally available copies of the pinned packages and cached third-party objects through a temporary Lake path manifest. Lake warned about the changed dependency source kind. No path override is in the release. The clean audit used 219 counting modules through the shared source tree. The online bootstrap on an empty machine was not exercised.

## Results

The full run's audit output, including selected theorem signatures, is in **audit.txt**. It reports 549 theorem declarations for the recovery theory and its application, and 3,020 for the counting dependency. Counts include private and generated declarations and may vary with elaboration options. Both groups use only `propext`, `Classical.choice` and `Quot.sound`. The audit rejects any other axiom, including a proof by `sorry`. This verifies the Lean statements. The interpretation in the article and the priority assessment are separate editorial judgments.

The supplied PDF was built with Tectonic from the enclosed TeX. To reproduce it, run `tectonic Divisor-recovery.tex` in **paper/**. The output has five A4 pages. The local checksum list covers the tracked files in this subdirectory except the list itself and the linked counting tree. The top-level list covers the original counting sources. A fresh PDF may have different metadata. The counting sources are covered by the repository [LICENSE](../../LICENSE).

## Repository check

On 8 December 2026 the 38 Paper II modules were compiled with `lean -j1 -DElab.async=false` against this repository's Lake build of **lean/A002956**, and Audit.lean was rerun. The output matched **audit.txt** line for line except the counting declaration count, 3,054 instead of 3,020, which depends on the build settings. The axiom set was the same.
