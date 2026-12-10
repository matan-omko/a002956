# Prior work and novelty assessment

Paper II · Growing observation budgets and moving tails · 9 December 2026

This note preserves the literature review from the preceding release. Its searches concerned the arithmetic design problem and the two transition laws. The present revision had no new systematic priority search for the finite formula, the isometry, the perturbation or the linear limit. The labels below refer to the current Paper II.

## What changed

- **Theorem 3** reduces exact tail optimization to the diameter within a state of the optimal arithmetic design. The scalar midpoint construction is classical.
- **The interval lemma on p. 4** uses two test predictions per state to recover both endpoints. It gives an exact equality of distances for scalar absolute loss. We make no independent priority claim for it.
- **Paper I, Corollary 6.4** controls the scaled remainder pointwise on every tail for a fixed admissible approximation. **Paper II, Theorem 4** changes the normalization to the optimum at a budget increase. The resulting estimate controls all decoder losses, the value and the list midpoint.
- **Theorems 5 and 6** describe two cutoff scales and the transfer of estimates for weighted suprema. The interval description gives the shape of maximizing states before the second transition and bounds deviations from the arithmetic intervals far beyond it. Equation (23) gives a shorter approximation to the value alone.
- **Theorem 7** changes the target while preserving two scalar inputs. It rules out a general inference from those inputs and leaves the conjecture for the original count open.
- **Theorem 10 and its application** identify the linear error in every degree. Its normalized root limit follows from the same diagonal estimate as the arithmetic floor. This gives a lower bound for the liminf of the normalized coefficient norm.

The strongest candidate for originality is the combination of these statements for this observation model. The prior review found no direct match. The positive model and full remainder type come from Paper I. The prefix cost and the fixed-budget gap were already in the earlier Paper II.

## Closest precedents

| Ingredient | Prior result and relevance |
|---|---|
| Optimal decoding | [Novak and Woźniakowski, *Tractability of Multivariate Problems* I, §4.1, (4.6)–(4.7)](https://web.maths.unsw.edu.au/~josefdick/preprints/Novak_Wozniakowski_book_1.pdf#page=98) give the radius of information and its relation to diameter. [Krieg and Kritzer, (6)](https://arxiv.org/pdf/2311.15767#page=5) give the general inequalities. Here the answer is real, so the midpoint of the supremum and infimum attains half the diameter even when neither endpoint is attained. [Foucart, Theorem 1](https://foucart.github.io/publi/OR_Max_v4.pdf#page=4) provides another exact center-and-radius example for a different information model. |
| Comparing designs | [Blackwell, *Equivalent Comparisons of Experiments* (1953)](https://doi.org/10.1214/aoms/1177729032) supplies the general setting for comparing information. In the deterministic case, if one design determines another, it can reproduce all its decisions. The arithmetic question is which minimum designs have this property. Equality of possible next profiles at fixed degree is an instance of [Constantinou and Dawid, Definition 2.5](https://arxiv.org/pdf/1512.00245#page=8) on variation conditional independence. That equality alone need not identify the range of the actual remainder on a finite tail. |
| Prime-power tests | [Su and Zerbib, Theorem 18](https://arxiv.org/pdf/1710.09493#page=10) recall Gallai’s interval transversal theorem. Once each query covers two consecutive valuation thresholds, the covering count is elementary. The dictionary-specific step is excluding mixed-index shortcuts and determining how much extra information a cheapest design can carry. |
| Arithmetic functions | [Schlage-Puchta, Schwarz and Spilker, *Uniformly-almost-even functions with prescribed values III* (2003), §1](https://ac.inf.elte.hu/Vol_022_2003/doi/317_22.pdf) study arithmetic functions determined by a gcd with a fixed modulus and uniform limits of such functions. Any finite set of the present readings depends on finitely many truncated valuations. Their question concerns existence and uniqueness of interpolants. Here each weight costs one observation and the target is a weighted uniform error on a tail. |
| Separated scales and small remainders | [NIST DLMF `2.1(iii)–(v)](https://dlmf.nist.gov/2.1#iii) give uniqueness, asymptotic scales and examples of functions with zero power expansion. Apply uniqueness along progressions on which every coefficient and observation is constant. [DLMF §2.11(iii)–(v)](https://dlmf.nist.gov/2.11#iii) surveys exponentially improved expansions. Classical optimal truncation concerns approximating a given function. The extra constraint here is that all coefficient decoders must use the same limited arithmetic information. |
| Counting problem | [Pommerening, §7](https://arxiv.org/pdf/1703.03708#page=21) poses growth questions for indecomposable congruence solutions. Paper I supplies the signed remainder estimate and sharp uniform type. The earlier Paper II supplies the prefix design and fixed-order minimax law. The present revision uses both as inputs. |

## Closest comparison for the cutoff calculation

[Akian, Gaubert and Kolokoltsov, *Solutions of max-plus linear equations and large deviations* (2005), Theorem 5.2 and Corollary 5.4](https://arxiv.org/pdf/math/0509279#page=4) are especially relevant. They obtain closed-set upper and open-set lower bounds from convergence of generalized logarithmic transforms under regularity and tightness conditions. Their setting includes suprema as well as probability integrals. Compare also [Jiménez-Garrido, Sanz and Schindl, *Log-convex sequences and nonzero proximate orders*, Theorem 3.6](https://arxiv.org/pdf/1607.08027#page=10) on the relation between regular variation of consecutive quotients and their ratios to geometric roots.

To see the overlap, write $M_s=\sup_n x_n^s S_n$ for the positive envelope, $L_s=M_s^{1/s}$ and $y_n=\log(x_n/(eL_s))$. With $L_s\sim c s/\sqrt{\log s}$, the normalized log supremum of $e^{szy_n}x_n^s S_n/M_s$ tends to $(1+z)\log(1+z)-z$ for $z>-1$, by comparison with the moment of index $(1+z)s$. The Legendre transform is $e^y-1-y$. This explains the appearance of $u e^{1-u}$ beyond the unconstrained maximum at $u=1$ when imposing $x_n\ge ueL_s$. The preprint gives a direct proof. Its discrete argument handles integer indices, accessible near-maximizers and the arithmetic tail. The transform alone gives an exponential rate. A multiplicative equivalent, a cutoff diverging in the normalized coordinate, and the transition to a lower bound forced by arithmetic readings each need separate justification.

## Scope of the comparison

The earlier fixed-budget result takes a limsup as the input tends to infinity. The new objective takes a supremum over all integers above a cutoff, with the observation budget and the cutoff allowed to vary together. On a fixed tail the admissible approximant must be a polynomial in the prescribed scales with coefficients determined by the readings. Allowing an unrestricted lower-order residual would permit arbitrary corrections at any finite number of inputs. Giving the decoder the numerical scale itself would reveal the integer.

The general Laplace principle for maxitive integrals in [Kupper and Zapata (2021)](https://arxiv.org/abs/2103.15102) provides further context for suprema. In the present proof one also changes the order from $s$ to approximately $as\log s$. This turns a cutoff escaping the first rescaling into a bounded one at a higher moment. A fixed-scale rate function by itself would not justify substituting a diverging argument into a pointwise limit.

The finite formula gives uniform relative accuracy by retaining the individual observation states. A closed scalar description of the exact onset of the arithmetic floor for the unperturbed count remains open.

## Search scope

We searched public mathematical literature and arXiv full-text results for combinations of divisor weights, prime-power and divisibility queries, gcd and uniformly almost-even arithmetic functions, information radius and diameter, periodic coefficient recovery, minimax asymptotic series, least-term truncation, exponentially improved remainders, max-plus large deviations, regular variation of log-convex sequences and minimal zero-sum counts. We checked the sources above against the specific arguments. No matching prior theorem surfaced. This is a targeted priority assessment, with no exhaustive MathSciNet or zbMATH review. It cannot establish priority or exclude unpublished work.

## Earlier review of the five-page version

Matan Sokolovsky · Paper II · 8 December 2026

### Editorial judgment

The strongest case for a separate paper is the pair of exact characterizations in Theorems 3 and 4. One determines when a single fiber controls the worst error for **every** observation compatible with gcd. The other identifies **all** contractive unital multipliers on the divisor-weight span, independently of its peak and tail values. Theorem 1 and the A002956 calculation provide a concrete reason to study this family.

The search did not locate a prior statement of these precise characterizations for the present model. Several parts are short consequences of classical results. In particular, there is an alternative derivation of the multiplier theorem from the theory of cones once the one-prime case is known. I would circulate the draft for specialist feedback before making a priority claim or predicting journal acceptance. The Lean checks establish the stated mathematics. They cannot determine novelty.

### What is stronger than in the first draft of Paper II?

| Question | Previous draft | Revised paper |
|---|---|---|
| How much does a cheapest design reveal? | It recovers a prefix, with a unique nested choice. | Every minimum design leaves **all** next profiles compatible with the preceding profile. This holds separately on each observation fiber. |
| Which expansions have an intrinsic error? | Each new row enters with fixed nonzero slope. | At the chosen order only the joint information of the preceding coefficients matters. The last coefficient may be any function of the next profile. Its error can be zero. |
| What if only selected rows matter? | Exact initial segments. | Arbitrary finite collections of prime-power rows, with a tolerance per row or a common optimum at an exact budget. |
| When does the peak give the global error? | A product construction and observations described by divisibility tests. | Necessary and sufficient subadditivity for a decreasing profile, uniformly over all gcd-compatible observations. This applies to every target dictionary in the model. |
| Which diagonal maps are contractive? | Deletion of selected coordinates. | All real multipliers fixing the constant, equivalently local probability mixtures or positive semidefinite lcm kernels. The deletion result follows by restricting to zero-one symbols. |
| Which older conclusions survive? | Sharp linear recovery, consecutive formulas and six readings. | All three survive with the same constants. The six-reading exponent was already proved in the first draft of Paper II. |

### 1. Arithmetic observations and optimal design

**Classical combinatorics.** For test \(p^j\mid n\), the admissible pure query exponents form an interval \([\max(1,j-1),j]\). Gallai’s interval transversal theorem identifies the minimum number of hitting points with the maximum disjoint packing. See [Su and Zerbib, Theorem 18](https://arxiv.org/pdf/1710.09493#page=10). The path version, its greedy algorithm, and thresholding by error tolerances are elementary. The arithmetic reduction needs the witnesses \(p^{j-1},p^j\). Every observation with another prime factor vanishes on both. This explains why a very large mixed index cannot bypass the interval constraints.

**Conditional range.** Theorem 1, equation (3), is the deterministic concept of variation conditional independence. Compare [Constantinou and Dawid, §2.2, Definition 2.5 and Proposition 2.5](https://arxiv.org/pdf/1512.00245#page=8). The paper proves when that property follows from cardinality optimality. At a cost increase, all slots are occupied by pure prime powers, and none can see the next unresolved crossing on the new prime chain. Changing just that prime coordinate realizes every admissible extension. The resulting error formula does not require linear or triangular dependence of the last coefficient. The positive contribution here is the arithmetic exchange argument and its precise hypotheses.

**Restrictions matter.** Query sets are fixed before observing the input, with no cap on the index size. Querying 27 to recover information through row 10 is permitted. Nesting is a statement about successive full prefixes. For a single target \(w_{p^2}\), the unique one-query solution uses \(p^2\). When the requested set becomes \(w_p,w_{p^2},w_{p^3}\), the unique two-query solution uses \(p,p^3\). This follows directly from the two-test rule and shows why arbitrary target arrival orders require care. The cost and error conclusions do not address adaptive queries, finite precision or bit complexity.

### 2. Which fiber carries the worst error?

**Known ingredients.** The radius and diameter inequalities are standard in information-based complexity, for example [Krieg and Kritzer, equation (6)](https://arxiv.org/pdf/2311.15767#page=5). For bounded scalar targets, a midpoint attains half the oscillation on each fiber. The reduction to a distinguished zero fiber is classical in a different setting, linear problems with linear nonadaptive information. See [Novak and Woźniakowski, volume 1, Lemma 4.3](https://web.maths.unsw.edu.au/~josefdick/preprints/Novak_Wozniakowski_book_1.pdf#page=116). Monotone subadditive losses vanishing at the empty set are standard submeasures, as in [Fremlin, Measure Theory, §392](https://www1.essex.ac.uk/maths/people/fremlin/chap39.pdf).

**What the proof adds.** For a pair of active sets \(I,J\), intersecting both inputs by gcd with the input supported by \(J\setminus I\) above the peak yields a permitted comparison with the peak itself. Subadditivity controls the difference. Conversely, observing only coordinates outside an arbitrary set \(B\) forces each subadditivity inequality. This equivalence for all compatible observations is the claim worth comparing with work on semilattice congruences and submeasures. For a single chosen observation the condition need not be necessary.

**Arithmetic decoding.** [Tao, Lemma 2.1 and Remark 2.3](https://doi.org/10.1007/s44007-024-00115-z) explicitly identifies equality of Euler ratios with equality of prime supports. [Tóth and Haukkanen, §2.3](https://arxiv.org/pdf/1009.5281#page=3) describe the classical space of functions of a gcd. The lcm of satisfied tests is the least representative of its class, the familiar interior-operator construction on a meet semilattice. Compare [Järvinen, Knowledge Representation and Rough Sets, §3.5](https://citeseerx.ist.psu.edu/document?doi=e826af34620a5cbdaa520d8826f282596ff922a3&repid=rep1&type=pdf#page=60). The latter comparison was available through indexed text. Its full PDF could not be inspected independently. Euler readings encode their divisibility tests. General products of tail ratios can collide, so the stronger statement for arbitrary targets explicitly assumes gcd compatibility of the *observations*.

### 3. Linear recovery, positivity and earlier representation theorems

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

### Search scope and publication advice

The review used indexed web sources, primary papers, and full-text arXiv searches across divisor queries, nonadaptive tests, interval piercing, deterministic conditional independence, lcm and gcd matrices, congruences, capacities, submeasures, optimal recovery, Chebyshev approximation, nonnegative matrices, tensor cones and positive multipliers. The most serious remaining overlap risk is work phrased in terms of ordered bases or incidence matrices. The search did not include a comprehensive MathSciNet or zbMATH review, private correspondence, or unpublished manuscripts.

The extended A002956 working draft already included the two consecutive-prefix constants. The previous Paper II included the minimum prefix cost and the six-reading application. The present comparison used the supplied manuscript and local project snapshots. The live project page could not be independently retrieved. Record the public dates of earlier versions before submission. If disseminating this revision, replace the earlier Paper II draft, retain Paper I independently, and cite its stable preprint or archive identifier when available.
