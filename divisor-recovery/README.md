# Optimal recovery from divisor weights

Matan Sokolovsky · Paper II · 9 December 2026

[Read the preprint](paper/Divisor-recovery.pdf). Theorem 4 on page 4 is the main result. Page 3 defines the optimization problem. Pages 5–7 explain its two asymptotic scales. Page 8 proves the relative estimate and gives a shorter alternative. Page 9 shows why a reduction to two independent scalars fails in general. The final three pages retain the earlier results on composite targets and linear recovery.

## The question

Given only $b$ exact divisor readings, how well can one approximate the normalized count $F(n)=a(n)/M(n)$ simultaneously for every $n\ge N$? Here $a(n)$ counts minimal zero-sum multisets in the cyclic group of order $n$. Choose all indices before seeing $n$. The evaluator may use $Y_n=n^{1/4}$ in the prescribed polynomial. Only the readings are available to the coefficient maps. They may be designed for the chosen budget and starting index.

Sort the primes and positive even powers of primes. If $m$ is item $b+1$, the highest degree with finite scaled error is $s=m-1$. Read every prime through $s$ and $p^{2j+1}$ whenever $p^{2j}\le s$, $j\ge1$. This design determines the lower coefficients $c_0,\ldots,c_{s-1}$ and can simulate every cheapest rival recovering that prefix. The unknown final coefficient is determined by the list construction below.

## The uniform formula

Use Paper I’s full positive Bessel sum $G$ at any sufficiently small fixed proportional depth $\lfloor\delta\sqrt n\rfloor$. The same $G$ works at all budgets. Form

$$
 f_s(n)=Y_n^s\left(G(n)-\sum_{i<s}c_i(n)Y_n^{-i}\right).
$$

1. Start the answer at the fixed-order lower bound $K_s$ in equation (8).
2. Group the finite samples $N\le n<s^{4s}$ by their reading vectors. Include the two explicit endpoints from equation (10) in each group. Keep just the minimum and maximum of each augmented group.
3. Take the larger of $K_s$ and the largest half-width. This is $\widehat E$. The last coefficient for each group is the midpoint of its extremes. States absent from the interval use the midpoint of their two endpoints.

The exact optimum $E=\mathcal E_b(N)$ and the decoder supplied by these lists satisfy, for some $D>0$, all sufficiently large budgets and **all positive cutoffs**,

$$
 \left|\widehat E/E-1\right|\le\eta_s,
 \qquad \text{decoder error}\le(1+2\eta_s)E,
 \qquad \eta_s=\left(D\sqrt{\log s/s}\right)^s.
$$

The guarantee survives the transition where the analytic error and the first unread coefficient have comparable size. The relative tolerance decays faster than every fixed geometric sequence. The theorem also applies to any $G$ satisfying equation (13).

A second implementation needs only the positive secondary term and $k=\lceil s/\sqrt{\log s}\rceil=o(s)$ additional coefficients. It starts at $\max(N,s^3)$. For every fixed $\rho>0$, a sufficiently large $D_\rho$ and any integer endpoint $T\ge D_\rho^s$ give relative error at most $\rho^s$. This version estimates the optimum. Removing the early inputs requires care if one also wants a decoder for them.

The cutoff bounds are sufficient and very large. The theorem charges readings, with no bound on computation or preprocessing. The constants and onset are existential. Lean uses noncomputable definitions for the coefficients and extrema. This is a mathematical formula, with no claim of a practical enumeration algorithm.

## Why keep the reading vectors?

The canonical answer is a maximum of ranges within states. Replacing those ranges by just the largest positive correction and the fixed-order floor can discard essential information. In Theorem 7 one fixed perturbation preserves both scalar data and all coefficient partitions. At $N=16^s$, the perturbed optimum is at least $2^s$ times the original optimum and at least $2^s$ times the suggested two-scalar answer, for all sufficiently large budgets. The validity of that simpler conjecture for A002956 itself remains open.

## Reading the two scales

Write $H_s(N)=\sup_{n\ge N}|Z_s(n)|$, $A=(48\pi/\sqrt6)^{-1/2}$, $q_s=\sqrt{\log s}/s$, $U=q_sN^{1/4}/A$ and $V=U/\log s$. As $b\to\infty$ both estimates are uniform over every positive starting index.

$$
q_s\,\mathcal E_b(N)^{1/s}=\frac{A}{e}\Phi(U)+o(1),
\qquad
\frac{\log\mathcal E_b(N)}{s\log s}=\max\{1/2,1-V\}+o(1).
$$

Here $\Phi(u)=1$ through $u=1$ and $\Phi(u)=u e^{1-u}$ afterwards. Before $U=1$ with a fixed positive margin, $\mathcal E_b(N)\sim H_s(1)/2$. Before $V=1/2$ with a fixed positive margin, $\mathcal E_b(N)\sim H_s(N)/2$. The distinction matters when the tail has already lost the largest errors.

The exact fixed-budget limit $K_s$ is equation (8) in the preprint. Its root satisfies $K_s^{1/s}\sim24^{-1/4}\sqrt s$. For some $D>1$, all sufficiently large budgets and every $N\ge D^s$, the ratio $\mathcal E_b(N)/K_s$ is between $1$ and $1+2^{-s}$. The finite formula now gives a relative approximation throughout the second transition. The exact onset of relative agreement with the floor alone remains open.

## Check the proof

Install Python 3.9 or later, Git and Lean via elan. From the repository root run

~~~sh
cd extensions/lean
lake exe cache get
lake env python3 verify.py -j 4
~~~

This fetches the pinned external dependencies and uses a fresh temporary directory for project objects. An initial network connection is required. Reduce the worker count on a small machine. For the PDF use `cd divisor-recovery/paper && tectonic Divisor-recovery.tex` from the repository root. The source project uses Lean 4.19.0 and mathlib v4.19.0. The project and the vendored Lindemann development retain their respective license files.

## Where to look in Lean

The main application namespace below is `A002956.Joint`. The Lean variables called $m$ in some analytic lemmas denote the order $s$, whereas the paper uses $m=s+1$. The definition of $E$ takes an order and a cutoff. The budget enters through `degree b`.

| Result | Source and declarations |
| --- | --- |
| All application results | [PaperII](../extensions/lean/PaperII.lean) imports the full uniform recovery theorem and the scalar counterexample |
| Theorem 4, value and decoder | [UnifiedResult](../extensions/lean/UnifiedResult.lean) · recovery_of, uniform_recovery, rate_root |
| Model error measured against the optimum | [StableModel](../extensions/lean/StableModel.lean) · stable_profile, stable_formula, bessel_formula |
| Finite formula and two endpoints | [FiniteOptimum](../extensions/lean/FiniteOptimum.lean), [Unread](../extensions/lean/Unread.lean) · formula_eq, unread_endpoints, unread_width |
| General recovery from finite samples | [TwoEnds](../extensions/lean/TwoEnds.lean), [Midrange](../extensions/lean/Midrange.lean) · Joint.anchored_two, Joint.midrange_transfer |
| Short coefficient formula | [CompactModel](../extensions/lean/CompactModel.lean), [ShortDepth](../extensions/lean/ShortDepth.lean) · short_formula, shortDepth_small |
| Theorem 7, perturbed optimum | [PaperII](../extensions/lean/PaperII.lean) · obstruction_for_reference, with [ShiftInvariant](../extensions/lean/ShiftInvariant.lean) and [ScalarPair](../extensions/lean/ScalarPair.lean) |
| Canonical design and strict comparison | [DesignTail](../extensions/lean/DesignTail.lean) and [DesignStrict](../extensions/lean/DesignStrict.lean) · Minimax.Design.refines, refines_canonical_iff |
| Separated scales and general tail optimum | [TailDesign](../extensions/lean/TailDesign.lean) · Minimax.SameInfo.exact_design, finite_budget_iff |
| Actual scaled objective, optimal design and maximal degree | [Rigidity](../extensions/lean/Rigidity.lean) · tail, E, budget_minimax, feasible_degree_iff |
| Growth of the unrestricted remainder | [Unconditional](../extensions/lean/Unconditional.lean) · A002956.ArithmeticLaw.sharp_uniform_type |
| Comparison with the raw remainder and a positive supremum | [Recovery](../extensions/lean/Recovery.lean) · raw_estimate, representation |
| General theorem for weighted powers | [Window](../extensions/lean/Window.lean), [UniformTail](../extensions/lean/UniformTail.lean), [UniversalRoot](../extensions/lean/UniversalRoot.lean), [UniversalLog](../extensions/lean/UniversalLog.lean) · Tilt.Law.uniform_moving, uniform_late, uniform_root, uniform_transfer |
| Both uniform limits in one statement | [Transition](../extensions/lean/Transition.lean) · joint_uniform |
| Multiplicative equivalents | [JointResult](../extensions/lean/JointResult.lean) · budget_endpoint, half_uniform, relative_uniform |
| Arithmetic floor and far tail | [Floor](../extensions/lean/Floor.lean), [SharpFloor](../extensions/lean/SharpFloor.lean), [FarFloor](../extensions/lean/FarFloor.lean) · floor_bound, sharp_budget_root, far_floor |
| Earlier fixed-budget, sparse and linear results | [DivisorMinimax](../extensions/lean/DivisorMinimax.lean) imports General, Six and Closed |

The [verification record](../extensions/verification/README.md) gives the audit scope.

## Earlier standalone project

The five-page version's 38-module project remains in [lean/](lean/) with its [build record](verification/BUILD.md). It links to the core counting sources in [../lean/A002956](../lean/A002956). The combined project under [extensions/lean](../extensions/lean/) contains all of its results and is the one to use for reproduction.
