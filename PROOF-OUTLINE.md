# A guide to the argument

The question is why a problem about multisets in a finite group should have an answer involving ordinary integer partitions. One construction explains the main term. Understanding what it misses explains the whole expansion.

## The central example

An ordinary partition of n gives an atom modulo n. Its proper nonempty partial sums lie strictly between 0 and n. Applying any of the φ(n) unit multipliers gives another representation. Duplicate representations are negligible to every fixed order.

Some atoms have no such representation. In the group of order six, take {1, 3, 4, 4}. It sums to 12 and no selection sums to 6. Multiplication by 5, the only other unit, leaves the ordinary sum at 12. Reducing modulo 3 gives three ones and a zero. The ones form a partition of 3, each with two possible lifts. The zero records a kernel element.

## The proof in five steps

1. **Choose a quotient.** The localization lemma reduces almost all atoms to records in quotients of order q = n/g. Each record specifies an orientation, a kernel multiset, a small amount of negative mass, and a positive partition. The proof must bound both missed atoms and repeated records.
2. **Count one record.** Each positive part has g possible lifts. Once the small parts are specified, the remaining choices give a finite linear combination of shifted g-colored partition numbers. A congruence distributes the lifts among g classes up to a small error.
3. **Extract the coefficients.** Expand the shift polynomial at 1. Its powers of Y − 1 act as forward differences. A kernel of order g costs (g − 1)/4 powers of n, and each difference costs another half power. Thus the order-K formula keeps precisely g − 1 + 2j ≤ K. The same rational array works at every order.
4. **Justify the reduction.** A Fourier argument finds a quotient in which almost all occurrences have small representatives. Subset sums fill an interval together with all admissible lifts. Minimality then forces the remaining mass into a partition or a proper subgroup. Bounds for exceptional partitions, repeated records and the smaller-group recurrence complete the argument.
5. **Read off the arithmetic.** Expanding the colored partition estimates gives periodic coefficients. The divisor g first appears at order g − 1 in powers of n^(−1/4). This triangular dependence yields the gcd classification and prevents cancellation of the first omitted order for either approximation.

The article first uses the localization lemma to compute the coefficients, then proves it. The analytic estimates and the explicit threshold are in appendices.

**Why prime squares appear.** For n coprime to six, the order-two approximation reduces to φ(n)p(n+1). On the √n scale, the partition shift contributes (π/√6) φ(n)/n and the totient costs (n − φ(n))/√n. This cost tends to zero on primes, equals one on prime squares and is at least 2 − 1/√n on all other large orders. Since 1 < π/√6 < 2, the sign follows. Multiples of two or three are already settled by the leading term. Varying the ratio of two distinct prime factors gives the full ray of negative limits.

## What is new, and what is borrowed

The partition asymptotics (Hardy–Ramanujan, Rademacher, Meinardus; for colored partitions the exact formula of Iskander, Jain and Talvola) and the Bessel expansion are classical; the article rederives them only to get explicit constants and uniformity in the number of colors. Exact counts were known only for long atoms (length ≥ ⌊n/2⌋ + 2), which are exponentially rare. The new work is step 1 and step 4: a localization valid for atoms of every length and modulus, and the control of atoms the records omit and of atoms they represent more than once. Corollary 1.4 turns the leading term into answers to Pommerening's four questions about a(n) − 1.

## Choosing a level of detail

For the original question, take K = 8 and read Table 1 and Theorem 1.3 in the opening section. For uniform control of the error, follow the proof through the two appendices. For exact values, see Section 6 of the article and Section 12 of the [supplement](paper/A002956-reference.pdf); that argument counts atoms directly and is independent of the asymptotics. The supplement has its own page and theorem numbers. [FORMALIZATION.md](FORMALIZATION.md) maps each statement to its Lean name and separates proved estimates from numerical experiments.
