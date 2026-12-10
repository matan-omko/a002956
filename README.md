# Counting minimal zero-sum multisets in cyclic groups

**Matan Sokolovsky** · [Paper I](paper/A002956-preprint.pdf) · [Paper II](divisor-recovery/paper/Divisor-recovery.pdf) · [LaTeX](paper/A002956-preprint.tex) · [Proof outline](PROOF-OUTLINE.md) · [Lean formalization](FORMALIZATION.md) · [Website](https://matan-omko.github.io/a002956/)

Let $a(n)$ count the nonempty multisets in the cyclic group of order $n$ whose sum is zero and which contain no proper nonempty zero-sum submultiset. We count the singleton zero and distinguish multisets related by a unit. This is [OEIS A002956](https://oeis.org/A002956).

A partition of $n$ and a unit modulo $n$ give such a multiset. The question is how closely the $\varphi(n)p(n)$ choices approximate the count.

## One expansion, every order

Put $x=n^{-1/4}$ and $M(n)=\varphi(n)e^{\pi\sqrt{2n/3}}/(4\sqrt3\,n)$. Theorem 1.1 of Paper I gives periodic coefficients $C_k$ and one nonnegative correction $\mathcal S(n)$ independent of the number of terms. For all $m\ge1$ and sufficiently large $n$,

$$
\frac{a(n)}{M(n)}=\sum_{k<m} C_k(n)x^k+\mathcal S(n)+O\big((B\sqrt m\,x)^m\big),
\qquad 0\le\mathcal S(n)\le e^{-\beta/x}.
$$

For fixed $m$ the correction is smaller than $x^m$ eventually. Since $C_0=1$, one term gives

$$
a(n)\sim M(n)\sim\varphi(n)p(n).
$$

Two terms give $a(n)/M(n)=1+(32/3)^{1/4}w_2(n)x+O(x^2)$. The weight $w_2$ is zero on odd inputs, one on twice an odd number and one half on multiples of four. The same expansion holds relative to $\varphi(n)p(n)$ because its ratio to $M(n)$ is $1+O(x^2)$. Eight terms give relative error $O(n^{-2})$ and nine give $O(n^{-9/4})$.

This answers the four growth questions in [§7 of Pommerening’s paper](https://arxiv.org/abs/1703.03708). The count $a(n)-1$ is $O(n p(n))$ and hence $O(\exp(\pi\sqrt{2n/3}))$. His proposed lower bound $n p(n)$ fails on every sufficiently large even input.

## Three ways to evaluate the fixed-order expansion

For every fixed nonnegative integer $K$, retain the pairs $g\mid n$, $j\ge0$ with $g-1+2j\le K$. The kernel has order $g$ and $j$ counts forward differences. The resulting formulas have relative error $O_K(n^{-(K+1)/4})$.

| Formula | What to evaluate |
|---|---|
| $E_K$ | Totient-weighted differences of $g$-colored partition counts at $n/g$ |
| $F_K$ | The same finite sum using elementary approximations to those counts |
| $T_K$ | $M(n)$ times the unique periodic-coefficient expansion through degree $K$ in $n^{-1/4}$ |

All three attain this order along some progression. For $T_K$ the error gains one more power of $n^{-1/4}$ precisely when $K$ is even and $n$ is odd. At $K=8$ the original nine rows give this parity law for all three formulas. Table 1 and the numerical comparison use unit shifts.

**Even spacings give the same sharp parity law at every fixed order.** In each row choose a positive even step $h_g$, replace the forward difference by $(f(q+h_g)-f(q))/h_g$ and change the coefficients as in §4. After multiplication by $j!$ every transformed coefficient of positive degree $j$ is an odd integer. The three first omitted coefficient functions have the same level sets.

## What happens when the order grows?

Let $m=K+1$ count the retained powers and $R=\sqrt n$. With $h_g=2\lceil m/(2g)\rceil$, the absolute error of the partition sum divided by $M(n)$ is at most $(C\sqrt{m/R})^m$ for $1\le m\le c_0R$. A sufficiently small fixed multiple of $R$ therefore gives exponentially small relative error in $\sqrt n$.

For the polynomial the same choice of depth makes $B\sqrt m\,x$ smaller than a fixed number below one. The error is then $r_m(n)=(a(n)-T_{m-1}(n))/M(n)=\mathcal S(n)+O(e^{-cR})$. The correction now decides the accuracy.

**Which inputs give exponential accuracy?** Fix a sufficiently small $\varepsilon>0$ and take $m=\lfloor\varepsilon R\rfloor$. Along a sequence tending to infinity, the normalized polynomial error is $O(e^{-cR})$ for some $c>0$ exactly when every sufficiently large input is a bounded multiple of a prime or of two comparable primes. The two primes may coincide. The bounds on the multiplier and the prime ratio must hold across the sequence.

For a quantitative test put $\lambda_0=\pi/\sqrt6$ and

$$
D(n)=\min_{g\mid n,\ g\le R}
\left(\frac g2\log\frac{\sqrt{24}R}{g}+\frac{24\lambda_0R}{g}\right).
$$

The depth may vary between two fixed positive multiples of $R$ if the upper multiple is sufficiently small. For $D(n)\le\eta R$ with a sufficiently small fixed $\eta>0$, the error is positive and

$$
\log r_m=-D+O\left(\sqrt D\log^5(2D)+D^2/R\right).
$$

When $D(n)=o(R)$ the polynomial eventually underestimates the count and $\log r_m(n)\sim-D(n)$. The same conclusions hold for the elementary sum with any positive integer spacings satisfying $gh_g\le B_1 m$ in every retained row, provided $\varepsilon$ is small enough in terms of the fixed bound $B_1$. This includes unit steps and the rounded steps above.

For the worst error over all inputs, write $x=n^{-1/4}$ and $H_m=\sup_{n\ge1}x^{-m}|r_m(n)|$. The coefficients have exact Gevrey order $1/2$, while $H_m$ has order $1$ with the sharp logarithmic improvement

$$
\lim_{m\to\infty}\frac{\sqrt{\log m}}{m}H_m^{1/m}
=\frac{1}{e\sqrt{48\lambda_0}},\qquad \lambda_0=\frac{\pi}{\sqrt6}.
$$

[Paper I](paper/A002956-preprint.pdf), §§5–6, proves the growing-order estimates. The [Lean guide](FORMALIZATION.md) links the proofs of the exponential comparisons, the secondary row estimates, the arithmetic error law and the sharp uniform limit for the actual count.

## Reproduce the paper and site

Run from the repository root with Python 3.10+ and Tectonic. The [formalization guide](FORMALIZATION.md) gives the separate Lean builds and their scope.

```sh
python3 lean/verify_rows.py
python3 extensions/examples/even_rows.py
python3 lean/core_sources.py --strict
(cd paper && tectonic A002956-preprint.tex)
(cd divisor-recovery/paper && tectonic Divisor-recovery.tex)
python3 docs/build.py --audit
python3 -m http.server 8000 --directory docs/_site
```

Open [the local site](http://localhost:8000/). The [build notes](docs/README.md) explain how to update it. To verify an unmodified archive before rebuilding, run `sha256sum --quiet -c SHA256SUMS`.

## Independent exact counts

<!-- coverage: generated by tools/fill_values.py from data/values.csv -->
The exact enumeration (independent of the asymptotic results) gives a(n) for every n ≤ 201. 142 of the 200 values for 2 ≤ n ≤ 201 are verified (the production value agrees with at least one independent source; every n ≤ 136 is verified) and 58 are single-source (one production program only, including every n ≥ 179 present).
<!-- /coverage -->

The [data](data/values.csv) and [enumeration programs](enumeration/README.md) are independent of the proof. The CSV column `m` is the group order called $n$ in the paper. Its column `n` is the program index $m-1$, and `F` excludes the singleton zero.

## Companion paper on optimal recovery from divisor weights

Paper I estimates the error left after truncating the expansion; its Corollary 6.4 approximates that error at every input on every tail. [Optimal recovery from divisor weights](divisor-recovery/paper/Divisor-recovery.pdf) ([LaTeX](divisor-recovery/paper/Divisor-recovery.tex)), a separate twelve-page paper, asks how much of it can be removed by reading a few divisor weights. Given a budget of readings, one choice is optimal on every tail. Group the integers that give identical readings and form, for each group, a finite list from two arithmetic endpoints and Paper I's approximations. Predicting zero gives Paper I's unadjusted error; predicting the midpoint of each list comes within a factor $1+\eta_s$ of the smallest possible worst-case error, where $s$ is the highest order the budget allows and $\eta_s$ decreases faster than any geometric sequence, and the same lists estimate the error of every other prediction (Theorem 4, page 4). The six readings at 2, 3, 5, 7, 8 and 27 recover the coefficients of $a(n)$ through degree nine. The bounds are asymptotic with existential constants, with no claim about computation. Its Lean proofs are part of the [combined extension project](extensions/lean/) ([proof map](extensions/verification/README.md)). See [its README](divisor-recovery/README.md) and the [novelty review](divisor-recovery/Novelty-review.md).

In §5 the same readings recover the first omitted error profiles of the two even-step sums. This follows from equality of level sets. Numerical minimax constants still depend on the target values.

## Citation and credits

See [CITATION.cff](CITATION.cff). Original code is [MIT licensed](LICENSE), the [article](paper/LICENSE) is CC BY 4.0, and the adapted [Lindemann proof](lean/A002956/Lindemann/LICENSE) retains its Apache 2.0 license. [KaTeX](docs/katex/LICENSE) is distributed under its own license. OpenAI Codex and Anthropic Claude assisted with research, formalization, computations and writing.
