# A002956 · The count and the cost of recovering it

Matan Sokolovsky · 9 December 2026

**Start with [Paper I](../paper/A002956-preprint.pdf), page 1.** A minimal zero-sum multiset in the cyclic group of order $n$ sums to zero and has no proper nonempty submultiset that does. The number $a(n)$ of such nonempty multisets satisfies

$$
 a(n)\sim\varphi(n)p(n)\sim M(n),\qquad
 M(n)=\frac{\varphi(n)}{4\sqrt3\,n}\exp(\pi\sqrt{2n/3}).
$$

Theorem 1.1 gives a single expansion to all orders. It contains periodic coefficients and one nonnegative correction independent of the truncation order. The correction is smaller than every fixed inverse power. It determines the scale of the largest errors when the order grows.

**Then read [Paper II](paper/Divisor-recovery.pdf), pages 3–5.** How much of that error can one remove with a limited number of readings of $\varphi(n/g)/\varphi(n)$, taken as zero when $g\nmid n$? The indices are chosen before seeing $n$. The polynomial uses powers of $n^{-1/4}$, while its coefficients see only the readings. Theorem 3 identifies an optimal design on every tail. Theorem 4 gives a finite approximation to the loss of every possible final coefficient. Theorem 5 describes how the optimum changes as the tail moves.

## One remainder, two questions

Use $s$ for the number of retained powers, called $m$ in Paper I. Write $Y_n=n^{1/4}$ and

$$
 Z_s(n)=Y_n^s\left(\frac{a(n)}{M(n)}-\sum_{k<s}C_k(n)Y_n^{-k}\right).
$$

On $n\ge N$ group the values by their identical readings $y$. Let $I_y$ be the interval between the infimum and supremum in that group, with midpoint $\mu_y$ and radius $r_y$. A prediction $d(y)$ of the next coefficient has exact scaled loss

$$
 L(d)=\max_y\{r_y+|\mu_y-d(y)|\}.
$$

| Question | Answer |
| --- | --- |
| How large is the unadjusted error in Paper I? | $H_s(N)=L(0)$. The original uniform error is $H_s(1)$. |
| What is possible with budget $b$ in Paper II? | At the highest feasible degree $s$, the optimal readings give $\mathcal E_b(N)=\min_d L(d)=\max_y r_y$. |
| What information suffices to evaluate all rules? | Exactly the intervals. The largest change in loss over all rules equals their largest Hausdorff displacement. Two predictions supported on each state recover both endpoints. |

At a fixed starting point, as the budget grows, $\mathcal E_b(N)\sim H_s(1)/2$. In a state of maximum radius the normalized interval approaches $[0,2]$ after division by $\mathcal E_b(N)$. Farther out, the recurrent coefficient range controls the interval. The factor of two is restricted to the range in Paper II, Theorem 5.

## From Paper I to Paper II

Paper I, Corollary 6.4 bounds the error at each input for every fixed model satisfying its moment condition. One choice works for every order. Use the normalized Bessel sum from Paper I below $T_s=s^{4s}$ and the periodic coefficient $C_s$ for the scaled residual thereafter. Only a finite prefix and one period are needed for the unadjusted error. For the optimal readings at a budget increase, two explicit coefficient endpoints per state suffice in place of a period. When $N\ge T_s$ the finite model has value exactly $K_s$. Equality for the original count does not follow.

With $D>0$ allowed to increase between estimates, put $\eta_s=(D\sqrt{\log s/s})^s$. The bounds hold simultaneously on every integer tail $N\ge1$ for all sufficiently large orders or budgets, respectively.

- **All sufficiently large orders.** Paper I, Corollary 6.4 approximates $H_s(N)$ to relative error $\eta_s$. For any finite set of positive readings, every interval and every decoder loss has absolute error at most $\eta_s H_s(N)$.
- **At the budget degree.** The stronger error is $\eta_s\mathcal E_b(N)$. The minimum has relative error at most $\eta_s$. The list midpoint has loss at most $(1+\eta_s)\mathcal E_b(N)$. For a given tolerance the midpoint pays it once. This improves the earlier factor $1+2\eta_s$ without changing the asymptotic rate.

Paper II needs just one change of scale. Its arithmetic lower bound and (21) give $H_s(N)/\mathcal E_b(N)\le(2+48C)^s$ at the budget degree. Replacing $D$ by $(2+48C)D$ absorbs this factor. The interval lemma then gives the full loss estimate, and minimizing gives the value estimate.

The tolerance is measured against a global loss. It gives no relative estimate for an individual interval of tiny or zero width. The cutoff is sufficient and extremely large. The onset and constants are existential. This is a finite mathematical approximation, with no practical runtime guarantee or exact enumeration claim.

## A second link through linear approximation

For $m=s+1$ the best linear error from all earlier rows is $J_s=b_{m,0}/(2^{\omega(m)}\varphi(m))$, where $\omega$ counts distinct prime factors. In every degree $J_s\le\|C_s\|_\infty\le H_s(N)$ and $J_s^{1/s}/\sqrt s\to24^{-1/4}$. Thus the same constant is a lower bound on the liminf for the coefficient norm. Equality for that norm has not been established. The unrestricted arithmetic error in Paper II has the same root constant along budget increases.

## Files and verification

Both papers have TeX source beside the PDF: [Paper I](../paper/A002956-preprint.tex) and [Paper II](paper/Divisor-recovery.tex). The [proof map](../extensions/verification/README.md) links the statements to Lean and the audit outputs. [Prior work](Novelty-review.md) records the scope of the earlier literature review.

The combined Lean project for both papers is in [extensions/lean](../extensions/lean/), with a pinned manifest. With Git, Python 3.9 or later and Lean via elan, run from the repository root

~~~sh
(cd extensions/lean && lake exe cache get && lake env python3 verify.py -j 4)
(cd paper && tectonic A002956-preprint.tex)
(cd divisor-recovery/paper && tectonic Divisor-recovery.tex)
~~~

The first build needs network access for the toolchain, dependencies and fonts. Reduce the worker count for a smaller machine. The verifier checks the import closure and compiles into an empty temporary directory before running the two audit drivers. The repository [SHA256SUMS](../SHA256SUMS) covers these files.

## Earlier standalone project

The five-page version's 38-module project remains in [lean/](lean/) with its [build record](verification/BUILD.md). It links to the core counting sources in [../lean/A002956](../lean/A002956). The combined project under [extensions/lean](../extensions/lean/) contains all of its results and is the one to use for reproduction.
