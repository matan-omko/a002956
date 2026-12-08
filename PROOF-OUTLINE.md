# Why the exponents are quarters

[The paper](paper/A002956-preprint.pdf) starts from an ordinary partition. Multiplication by a unit gives $\varphi(n)p(n)$ descriptions of atoms. Why does this give the right leading term, and what accounts for the atoms that it misses?

## 1. Find the right quotient

The atom $\{1,3,4,4\}$ in the group of order six cannot be turned into a partition of six by multiplication by a unit. Modulo three it becomes three ones and a zero. The ones form a partition of three. The zero comes from the kernel.

For a kernel of size $g$, write $q=n/g$. Orient the quotient by a unit and represent its residues by weights in $(-q/2,q/2]$. A description of total weight $q$ and negative mass $b$ has positive mass $q+b$. **Localization** says that up to the prescribed error a finite list of these descriptions counts the atoms, with repetitions controlled.

Section 3 retains the records with $g(1+b)\le\delta\sqrt n$ for a small fixed $\delta>0$. The exceptional count is exponentially small relative to the leading term. The key is to find a short interval in a quotient. Many disjoint pairs realize each popular sum. Reduce modulo a popular sum of maximal height, obtain representatives of a subgroup and add fresh pairs of that height. The resulting strip supplies every lift at each level of an interval. Minimality forces the remaining mass into a narrow range. Euler-product estimates and a comparison of occupied weights control missing and repeated descriptions.

## 2. Turn exclusions into differences

Each quotient part has $g$ lifts. Without restrictions the positive parts therefore give the colored partition function $P_g$. Negative parts force the absence of certain small positive submultisets. Excluding a pattern of mass $i$ introduces a factor $1-z^i$ after clearing its geometric series. In the shift variable this gives a factor divisible by $Y-1=\Delta$.

For $b>0$, the forbidden singleton and complementary pairs force at least $1+\lceil g(b-1)/2\rceil$ such factors. Only finitely many defects can affect any given difference. The remaining congruence divides the count by $g$ to arbitrary fixed precision. The counting rule in §2 collects these finite counts into rational coefficients $c_{g,j}$.

## 3. Read the cutoff from the partition estimate

The exponential in $P_g(n/g)$ is the same as in $p(n)$. The prefactor costs $n^{-(g-1)/4}$ and the $j$th difference costs $n^{-j/2}$. Thus the terms through degree $K$ in $x=n^{-1/4}$ are exactly the indices allowed by

$$
g-1+2j\le K, \qquad g\mid n.
$$

The first row gives the leading term. The second is present only on even inputs. Its totient ratio gives the two possible nonzero first corrections. Keeping degrees through eight permits nine rows and gives relative error smaller than $n^{-2}$ eventually.

## 4. Identify the first omitted power

Expanding the finite sum relative to $M(n)$ gives periodic coefficients. At a fixed degree the participating rows have the same parity of $g$ and different difference orders. In the Laurent polynomial in $\pi$, an extreme power belongs to just one row. Its coefficient is nonzero by the Bessel product for even $g$ and a parity argument for odd $g$. Transcendence of $\pi$ rules out cancellation.

Every even degree contains $g=1$. An odd degree contains a contributing row exactly when $n$ is even. This proves the parity law for the periodic polynomial. At cutoff eight the two unit-step sums have the same law by direct evaluation of the extra coefficients $55$ and $5892$.

For a uniform argument at every fixed order, change coordinates from the unit shift $Y$ to $z=(Y^h-1)/h$. The shear on colors gives $i c_{g,i}\in\mathbb Z$. Together with $c_{g,1}=1$ and the integrality of $c_{g,2}$, the chain rule makes $j![z^j]f_g((1+hz)^{1/h})$ odd for every positive $j$ when $h$ is positive and even. Thus every eligible row survives. Keep the spacings fixed when comparing adjacent cutoffs. The three first omitted coefficient functions distinguish precisely the same inputs.

## 5. Let the order grow

Put $m=K+1$ and $R=\sqrt n$. In row $g$, the step $h_g=2\lceil m/(2g)\rceil$ balances the interpolation nodes across rows. The number of partition values is unchanged and $g(q+ih_g)\le n+9m^2/16$ at every node. Section 5 bounds the error of the resulting partition sum by $(C\sqrt{m/R})^m$ relative to $M(n)$ for $m\le c_0R$. Taking $m$ proportional to $R$ with a small enough constant gives exponential accuracy.

## 6. Separate the coefficients from the remainder

The newest divisor weight at degree $k$ has index $k+1$. A linear functional supported on its divisors kills every other row and extracts that coefficient. This gives the lower bound on coefficient growth. The matching upper bound comes from the principal partition term. Up to exponential factors the coefficient norm grows like $\sqrt{k!}$.

## 7. Read the error from the divisors

The principal Bessel term produces the power expansion. Keep all the remaining terms of denominator one in the positive sum $\mathcal S(n)$. For each cap in §2 the corresponding differences are integrals of nonnegative derivatives. Thus the rows of the correction cannot cancel. Subtract the principal expansion at a fixed small multiple of $R$, then use the coefficient bound to return to depth $m$. The normalized polynomial error is $\mathcal S(n)+O((C\sqrt{m/R})^m)$.

At depth $m=\lfloor\varepsilon R\rfloor$ for sufficiently small fixed $\varepsilon>0$, the additive error is exponentially small in $R$. The first secondary term for a divisor $g$ costs

$$
L_g=\frac g2\log\frac{\sqrt{24}R}{g}+\frac{24\lambda_0R}{g},
\qquad \lambda_0=\pi/\sqrt6.
$$

Minimize over $g\mid n$ with $g\le R$. If the minimum $D(n)$ is $o(R)$, the minimizing divisor eventually lies in the range of the secondary sum, its contribution is positive, and the logarithm of the signed error is asymptotic to $-D(n)$. A uniform exponential bound along an entire sequence is equivalent to requiring $D(n)$ to be bounded below by a positive multiple of $R$.

Equivalently, for some fixed integer $B\ge1$ and all sufficiently large inputs, no divisor lies strictly between $B$ and $R/B$. For $n>B^6$ take the largest divisor $b\le B$ and the least prime factor $p$ of $n/b$. The gap first puts $bp$ above $B^2$, then puts $p$ above $B^2$ and gives $n\le B^2p^2<p^3$. Thus $n=bp$ or $bpq$ with $p\le q$ prime and $bq\le B^2p$. Conversely in either case every divisor exceeding $B$ is at least $p\ge R/B$.

The elementary sum differs from the polynomial by an exponentially small amount at the same depth for positive steps with $gh_g\le C_1m$ and fixed $C_1$, taking $\varepsilon$ sufficiently small in terms of $C_1$. It inherits the same criterion. The rounded partition sum already retains the secondary terms and gives exponential accuracy on all inputs.

## 8. Recover the worst-case transition

For $s>1$ solving $e^s=Rs$, put $U=\sqrt{R/s}$, $V=\sqrt{Rs}$ and $A=\sqrt{24\lambda_0}$. The largest secondary contributions occur near $g=2AU$. The correction can then be as large as $\exp(-AV+O(U))$. Comparing this with the power bound locates the transition at $4AU$ with a window of order $U/s$. Maximizing over inputs gives the sharp uniform limit in the [overview](README.md).

[Paper II](divisor-recovery/paper/Divisor-recovery.pdf) uses the same divisor functional for linear recovery. The level-set result in §4 transfers exact recovery to the two even-step error profiles. Minimax constants also depend on the numerical values of those profiles.
