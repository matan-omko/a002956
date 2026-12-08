# Why the exponents are quarters

[The paper](paper/A002956-preprint.pdf) starts from an ordinary partition. Multiplication by a unit gives $\varphi(n)p(n)$ descriptions of atoms. Why does this give the right leading term, and what accounts for the atoms that it misses?

## 1. Find the right quotient

The atom $\{1,3,4,4\}$ in the group of order six cannot be turned into a partition of six by multiplication by a unit. Modulo three it becomes three ones and a zero. The ones form a partition of three. The zero comes from the kernel.

For a kernel of size $g$, write $q=n/g$. Orient the quotient by a unit and represent its residues by weights in $(-q/2,q/2]$. A description of total weight $q$ and negative mass $b$ has positive mass $q+b$. **Localization** says that up to the prescribed error a finite list of these descriptions counts the atoms, with repetitions controlled.

This is the hard part, deferred to §3. A short interval in a quotient leads to an interval of subset sums containing every lift at each level. Minimality then forces the total weight. Euler-product bounds discard exceptional partitions, a comparison of occupied weights rules out repeated orientations, and induction absorbs the proper-subgroup case.

## 2. Turn exclusions into differences

Each quotient part has $g$ lifts. Without restrictions the positive parts therefore give the colored partition function $P_g$. Negative parts force the absence of certain small positive submultisets. Excluding a pattern of mass $i$ introduces a factor $1-z^i$ after clearing its geometric series. In the shift variable this gives a factor divisible by $Y-1=\Delta$.

For $b>0$, the forbidden singleton and complementary pairs force at least $1+\lceil g(b-1)/2\rceil$ such factors. Only finitely many defects can affect any given difference. The remaining congruence divides the count by $g$ to arbitrary fixed precision. Equation (2.3) collects these finite counts into rational coefficients $c_{g,j}$.

## 3. Read the cutoff from the partition estimate

The exponential in $P_g(n/g)$ is the same as in $p(n)$. The prefactor costs $n^{-(g-1)/4}$ and the $j$th difference costs $n^{-j/2}$. Thus the terms through degree $K$ in $x=n^{-1/4}$ are exactly the indices allowed by

$$
g-1+2j\le K, \qquad g\mid n.
$$

The first row gives the leading term. The second is present only on even inputs. Its totient ratio gives the two possible nonzero first corrections. Keeping degrees through eight permits nine rows and gives relative error smaller than $n^{-2}$ eventually.

## 4. Identify the first omitted power

Expanding the finite sum relative to $M(n)$ gives periodic coefficients. At a fixed degree the participating rows have the same parity of $g$ and different difference orders. In the Laurent polynomial in $\pi$, an extreme power belongs to just one row. Its coefficient is nonzero by the Bessel product for even $g$ and a parity argument for odd $g$. Transcendence of $\pi$ rules out cancellation.

Every even degree contains $g=1$. An odd degree contains a contributing row exactly when $n$ is even. This proves the parity law for the periodic polynomial. The two finite sums have a separate sharpness argument using independence of the divisor weights. At order eight the two extra coefficients $55$ and $5892$ give the parity law for those sums as well.
