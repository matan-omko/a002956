# Novelty review · Optimal recovery from divisor weights

Matan Sokolovsky · Paper II · 8 December 2026

## Editorial judgment

The strongest case for a separate paper is the pair of exact characterizations in Theorems 3 and 4. One determines when a single fiber controls the worst error for **every** observation compatible with gcd. The other identifies **all** contractive unital multipliers on the divisor-weight span, independently of its peak and tail values. Theorem 1 and the A002956 calculation provide a concrete reason to study this family.

The search did not locate a prior statement of these precise characterizations for the present model. Several parts are short consequences of classical results. In particular, there is an alternative derivation of the multiplier theorem from the theory of cones once the one-prime case is known. I would circulate the draft for specialist feedback before making a priority claim or predicting journal acceptance. The Lean checks establish the stated mathematics. They cannot determine novelty.

## What is stronger than in the first draft of Paper II?

| Question | Previous draft | Revised paper |
|---|---|---|
| How much does a cheapest design reveal? | It recovers a prefix, with a unique nested choice. | Every minimum design leaves **all** next profiles compatible with the preceding profile. This holds separately on each observation fiber. |
| Which expansions have an intrinsic error? | Each new row enters with fixed nonzero slope. | At the chosen order only the joint information of the preceding coefficients matters. The last coefficient may be any function of the next profile. Its error can be zero. |
| What if only selected rows matter? | Exact initial segments. | Arbitrary finite collections of prime-power rows, with a tolerance per row or a common optimum at an exact budget. |
| When does the peak give the global error? | A product construction and observations described by divisibility tests. | Necessary and sufficient subadditivity for a decreasing profile, uniformly over all gcd-compatible observations. This applies to every target dictionary in the model. |
| Which diagonal maps are contractive? | Deletion of selected coordinates. | All real multipliers fixing the constant, equivalently local probability mixtures or positive semidefinite lcm kernels. The deletion result follows by restricting to zero-one symbols. |
| Which older conclusions survive? | Sharp linear recovery, consecutive formulas and six readings. | All three survive with the same constants. The six-reading exponent was already proved in the first draft of Paper II. |

## 1. Arithmetic observations and optimal design

**Classical combinatorics.** For test \(p^j\mid n\), the admissible pure query exponents form an interval \([\max(1,j-1),j]\). Gallai’s interval transversal theorem identifies the minimum number of hitting points with the maximum disjoint packing. See [Su and Zerbib, Theorem 18](https://arxiv.org/pdf/1710.09493#page=10). The path version, its greedy algorithm, and thresholding by error tolerances are elementary. The arithmetic reduction needs the witnesses \(p^{j-1},p^j\). Every observation with another prime factor vanishes on both. This explains why a very large mixed index cannot bypass the interval constraints.

**Conditional range.** Theorem 1, equation (3), is the deterministic concept of variation conditional independence. Compare [Constantinou and Dawid, §2.2, Definition 2.5 and Proposition 2.5](https://arxiv.org/pdf/1512.00245#page=8). The paper proves when that property follows from cardinality optimality. At a cost increase, all slots are occupied by pure prime powers, and none can see the next unresolved crossing on the new prime chain. Changing just that prime coordinate realizes every admissible extension. The resulting error formula does not require linear or triangular dependence of the last coefficient. The positive contribution here is the arithmetic exchange argument and its precise hypotheses.

**Restrictions matter.** Query sets are fixed before observing the input, with no cap on the index size. Querying 27 to recover information through row 10 is permitted. Nesting is a statement about successive full prefixes. For a single target \(w_{p^2}\), the unique one-query solution uses \(p^2\). When the requested set becomes \(w_p,w_{p^2},w_{p^3}\), the unique two-query solution uses \(p,p^3\). This follows directly from the two-test rule and shows why arbitrary target arrival orders require care. The cost and error conclusions do not address adaptive queries, finite precision or bit complexity.

## 2. Which fiber carries the worst error?

**Known ingredients.** The radius and diameter inequalities are standard in information-based complexity, for example [Krieg and Kritzer, equation (6)](https://arxiv.org/pdf/2311.15767#page=5). For bounded scalar targets, a midpoint attains half the oscillation on each fiber. The reduction to a distinguished zero fiber is classical in a different setting, linear problems with linear nonadaptive information. See [Novak and Woźniakowski, volume 1, Lemma 4.3](https://web.maths.unsw.edu.au/~josefdick/preprints/Novak_Wozniakowski_book_1.pdf#page=116). Monotone subadditive losses vanishing at the empty set are standard submeasures, as in [Fremlin, Measure Theory, §392](https://www1.essex.ac.uk/maths/people/fremlin/chap39.pdf).

**What the proof adds.** For a pair of active sets \(I,J\), intersecting both inputs by gcd with the input supported by \(J\setminus I\) above the peak yields a permitted comparison with the peak itself. Subadditivity controls the difference. Conversely, observing only coordinates outside an arbitrary set \(B\) forces each subadditivity inequality. This equivalence for all compatible observations is the claim worth comparing with work on semilattice congruences and submeasures. For a single chosen observation the condition need not be necessary.

**Arithmetic decoding.** [Tao, Lemma 2.1 and Remark 2.3](https://doi.org/10.1007/s44007-024-00115-z) explicitly identifies equality of Euler ratios with equality of prime supports. [Tóth and Haukkanen, §2.3](https://arxiv.org/pdf/1009.5281#page=3) describe the classical space of functions of a gcd. The lcm of satisfied tests is the least representative of its class, the familiar interior-operator construction on a meet semilattice. Compare [Järvinen, Knowledge Representation and Rough Sets, §3.5](https://citeseerx.ist.psu.edu/document?doi=e826af34620a5cbdaa520d8826f282596ff922a3&repid=rep1&type=pdf#page=60). The latter comparison was available through indexed text. Its full PDF could not be inspected independently. Euler readings encode their divisibility tests. General products of tail ratios can collide, so the stronger statement for arbitrary targets explicitly assumes gcd compatibility of the *observations*.

## 3. Linear recovery, positivity and earlier representation theorems

For a finite divisor set \(D_M\), put \(W_{x,d}=w_d(x)\) and \(Z_{a,d}=\mathbf1_{a\mid d}\). If the symbol \(u\) fixes 1, write \(u=Zr\) on this set. The comparison can be made exactly.

\[
 \|W\operatorname{diag}(u)W^{-1}\|_{\infty\to\infty}\le1
 \Longleftrightarrow W\operatorname{diag}(u)W^{-1}\ge0\ \text{entrywise}
 \Longleftrightarrow r\ge0
 \Longleftrightarrow [u_{\operatorname{lcm}(a,b)}]_{a,b\mid M}\succeq0.
\]

* The first equivalence follows from the row sums being one.
* The second is the basis-specific step. Positive divisor interpolation realizes every principal mask. Testing the image of a divisor indicator at \(d\,\operatorname{rad}(M)\) isolates its mixture coefficient times a strictly positive factor. The test point may lie outside the finite box. Positive interpolation justifies using it.
* The third follows by congruence with \(Z\). It is the finite reverse-divisibility case of [Kaarnioja, Haukkanen, Ilmonen and Mattila, Theorem 2.5](https://arxiv.org/pdf/1804.03047#page=3). Work on each finite divisor set, whose least element in the reversed order is \(M\). The reversed order on all positive integers has no least element.
* The mixture description is finite Möbius inversion and the finite Choquet representation in the dual order. See [Machida, equation (5), Theorem 1 and Corollary 2](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1819-10.pdf#page=2). These are probability laws on finite boxes. A law on ordinary positive integers need not exist, as the identity symbol illustrates.
* [Bakry and Huet, Definition 2.3 and Theorem 2.1](https://arxiv.org/pdf/math/0601605#page=13) describe a simplex of Markov multipliers for orthonormal bases satisfying the hypergroup property. The constant and a nonzero nonnegative divisor row cannot be orthogonal under any full-support probability. Their hypotheses therefore differ.

### A short alternative derivation that tempers the novelty claim

A matrix’s **spectracone** is the set of \(u\) making \(W\operatorname{diag}(u)W^{-1}\) entrywise nonnegative. [Dockter, Paparella, Perry and Ta, Theorem 6](https://emis.de/ft/34195#page=5) prove an inclusion for pure tensor spectra. One can go further in the present setting. On a single chain, the first subdiagonal forces adjacent differences to be nonnegative and the diagonal forces nonnegativity. Positive prefix projections supply the converse. The cone is therefore simplicial.

For a tensor product, the defining row-entry functionals are all products of the corresponding one-chain functionals. Thus the resulting cone is the maximal tensor cone of the chain cones. When a factor is simplicial this equals the cone generated by product rays, the elementary direction discussed in [Aubrun, Lami, Palazuelos and Plávala, Theorem A and preceding paragraph](https://arxiv.org/pdf/1911.09663#page=4). Iteration gives the principal divisor rays. This derivation is a comparison drawn from the cited facts. The paper and the Lean proof use the shorter positive-interpolation argument. A referee could reasonably see this characterization as a useful explicit application of general cone theory.

### Unitary divisors

The centered product and the factor \(2^{-\omega(m)}\) are familiar from cube approximation, as reviewed by [Xu, introduction, p. 2](https://pages.uoregon.edu/yuan/paper/FAAT04.pdf). [Diliberto and Straus (1951)](https://msp.org/pjm/1951/1-2/pjm-v1-n2-p04-p.pdf) treat sums of functions of fewer variables. Here intermediate rows can depend on all prime coordinates. The relevant extra step is constructing a signed functional which annihilates every such row and charges every divisor. Equality then determines the residual on those divisors. The resulting necessary and sufficient support condition is the precise statement to compare with prior work. The general distance-to-a-hyperplane argument alone is classical.

## Search scope and publication advice

The review used indexed web sources, primary papers, and full-text arXiv searches across divisor queries, nonadaptive tests, interval piercing, deterministic conditional independence, lcm and gcd matrices, congruences, capacities, submeasures, optimal recovery, Chebyshev approximation, nonnegative matrices, tensor cones and positive multipliers. The most serious remaining overlap risk is work phrased in terms of ordered bases or incidence matrices. The search did not include a comprehensive MathSciNet or zbMATH review, private correspondence, or unpublished manuscripts.

The extended A002956 working draft already included the two consecutive-prefix constants. The previous Paper II included the minimum prefix cost and the six-reading application. The present comparison used the supplied manuscript and local project snapshots. The live project page could not be independently retrieved. Record the public dates of earlier versions before submission. If disseminating this revision, replace the earlier Paper II draft, retain Paper I independently, and cite its stable preprint or archive identifier when available.
