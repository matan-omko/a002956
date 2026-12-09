# Verification record

Lean 4.19.0 · mathlib v4.19.0 · 9 December 2026

The combined audit found 5,831 theorem declarations in 513 project modules. This includes earlier results, auxiliary lemmas and the project’s own dependencies.

| Audit group | Modules | Theorem declarations |
| --- | ---: | ---: |
| Integrated revision | 255 | 2,218 |
| Project dependencies | 258 | 3,613 |
| Total | 513 | 5,831 |

All 513 project modules were compiled from source with a fresh Lean environment and the pinned upstream mathlib cache. The 494 earlier modules, including the revised FarFloor, and the 19 additions were built in dependency order. The combined audit, followed by individual checks for 40 named results, succeeded on these objects. Each named result depends only on propext, Classical.choice and Quot.sound. The audit traverses theorem dependencies and rejects any axiom outside this set, including sorryAx.

- [Audit driver](../lean/Audit.lean) and [combined output](audit.txt)
- [Individual axiom checks](Entrypoints.lean) and [output](entrypoints.txt)
- [All project modules](modules.txt) and [19 new modules](unification.txt)
- [Previous uniform-law additions](additions.txt) and [earlier standalone Paper II modules](earlier-paper-II.txt)

The package verifier checks that the source files match the import closure, builds every project module in a fresh temporary directory, then runs both drivers. Follow the instructions in the [Paper II README](../../divisor-recovery/README.md). The repository [SHA256SUMS](../../SHA256SUMS) covers these files.

Lean checks the mathematical declarations. The accuracy of the exposition, literature assessment and release instructions is outside that audit. The theorem is asymptotic and the cutoff is sufficient. The project does not give an explicit numerical onset for a particular precision.
