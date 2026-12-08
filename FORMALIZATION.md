# From the paper to Lean

Start with [Core.lean](lean/A002956/Core.lean). The [declaration map and build commands](lean/VERIFY.md) give the exact names. The [audit driver](lean/AuditCore.lean) checks the union of axiom dependencies over all imported project theorems, then prints the counting definitions and central statements.

## Which statements to read

All names have prefix `A002956.`. The group order is `n`, and the lower-level cutoff `L` equals the paper's $K+1$.

| Preprint | Lean |
|---|---|
| Theorem 1.1, leading term and first correction | `leading_equivalents`, `SecondOrder.first_estimate`, `SecondOrder.first_sharp` |
| Section 1, Pommerening's questions | `Pommerening.ell_isBigO`, `Pommerening.ell_isBigO_exp`, `Pommerening.ell_two_pow_ratio` |
| Theorem 1.2, two divisor sums | `Deep.all_orders`, `Power.optimal` |
| Theorem 1.2, uniquely determined periodic polynomial | `Power.canonical`, `Power.exists_local`, `Power.Local.canonical_parity` |
| Sections 2 and 3, counting and differences | `Deep.localization`, `Deep.profile`, `Deep.colour_vanish`, `Deep.expansion` |
| Section 4, partition estimate and cancellation | `AllColors.explicit_estimate`, `Deep.local_diff`, `Power.Local.individual_independent` |
| Table 1 and the nine-row corollary | `Deep.coeff_nine`, `Deep.recover_E`, `Deep.recover_F`, `Power.exactParity_eight`, `strict_bounds_unconditional` |

The hypothesis `Power.Local` in the parity theorem specifies a family of row coefficients. The family exists by `Power.exists_local`, and uniqueness identifies its expansion with the canonical one.

The two growth bounds answer Questions 2–4 after enlarging the constants on a finite initial interval. The powers-of-two limit disproves Question 1. The stronger statement for all sufficiently large even inputs follows in the text from Theorem 1.1 and $\varphi(n)\le n/2$ on even inputs.

## Where the arguments differ

The article uses one defect cutoff throughout. Lean first localizes with the coarser condition `quarterCost g b < L` in `Deep.kept`. For positive defect this uses depth $1+\lfloor b/2\rfloor$. The profile estimate and `Deep.colour_vanish` eliminate the excess terms. The resulting short coefficient formula is `Deep.coeff_short`.

The paper invokes the exact series of Iskander, Jain and Talvola to obtain the fixed-color partition estimate. Lean proves the estimate independently by contour integration. The transcendence argument uses an [adaptation of Yuyang Zhao's work](lean/A002956/Lindemann.lean) under the [Apache 2.0 license](lean/A002956/Lindemann/LICENSE).

The formalization checks the mathematical conclusions. The [table checker](lean/verify_rows.py) separately compares the printed numbers with the finite counting rule. The decimal plots, exact-enumeration programs and typeset text have separate checks.
