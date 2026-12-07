# Prime number theorem dependency

These 13 Lean modules come from Alex Kontorovich, Terence Tao and contributors,
[Prime Number Theorem and More](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/0766218b21b11ddf24103352ece7f0cb730945e0/PrimeNumberTheoremAnd),
commit `0766218b21b11ddf24103352ece7f0cb730945e0` for Lean and Mathlib 4.19.0.
The upstream Apache 2.0 license and citation metadata accompany this copy.
The upstream license governs these files.

Only the dependency closure needed for `pi_alt` and `prime_between` is included.
The copy changes internal import paths to `A002956.SignPrimes.PNT` and records
the upstream implicit-variable settings in each source file.
`Wiener.lean` contains upstream lines 1–2255 through `WeakPNT`.
`Consequences.lean` contains lines 1–1832 and 2053–2482 through `prime_between`.
These excerpts omit unrelated results, including unfinished sections.
The parent project's axiom audit traverses dependencies of the theorems that
use these results.
