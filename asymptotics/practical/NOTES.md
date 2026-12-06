# A002956 | How far could a common threshold fall?

These checks concern the two nine-row formulas on page 3 of the supplement. Here n is the cyclic group order, called m in METHOD.md. The upper bound proved in Lean applies to every larger n. The calculations below address a different question, how small such a bound could plausibly be.

## Two independent checks

From this directory, run Python 3.10 or later with assertions enabled. No third-party packages are needed.

```sh
python3 -B interval_witness.py
python3 -B scale_check.py
```

The first script uses integer intervals and an analytic tail bound, without knowing the count. The second uses exact inputs for small n and a leading-term extrapolation for large n. Lean proves the general incompatibility test in LowObstruction.lean. The particular numerical interval and its analytic tail estimate below have not been formalized in Lean.

## An obstruction near 3.68 trillion

For any a > 0 and t ≥ 1, if both |a−E|/a and |a−F|/a are strictly below 1/t, then

    t |E−F| < E+F.

Indeed both estimates lie strictly between (1−1/t)a and (1+1/t)a. Cross multiplication gives the inequality. This is Low.joint_gap, specialized in Low.obstruction.

Take n = 3,682,113,048,184. The normalized interval calculation gives

    1.0000000000026784 ≤ n² (F−E)/(F+E) ≤ 1.0000000000026813.

The sum E+F is positive. Thus the two estimates cannot both attain the target at this n, regardless of the actual count. Subject to the independently checkable calculation below, any universal threshold must be at least 3,682,113,048,185. The test alone does not say which estimate fails, or that larger n pass.

### Why these enclosures suffice

Here n ≡ 8 modulo 16 and gcd(n,105) = 1. The only divisors through nine are 1, 2, 4 and 8. Their respective totient ratios φ(n/g)/φ(n) are 1, 1/2, 1/4 and 1/4. Divide both formulas by the positive common factor M(n) from page 1 of the supplement. This lets us exponentiate only X−π√(2n/3), which lies in [−1,1] at every shift used. The code checks this as well as X ≥ 4,000,000.

For E, use sections 2.1–2.2 of the supplement. The only additional estimate needed at each argument is

    |P_g(m)/S_g(m) − Σ_{h=0}^{10} β_{g,h}/X^h| ≤ 10^30 / X^11.

The following bounds justify it without using the astronomical size hypothesis of the main theorem.

1. **Contour.** With c_g = π²g/3, C = 5g·6^g, D = C + π(C+2^g) + 2^g and δ = min(1/4,1/(105 c_g)), the estimate in §2.1 after normalization is at most (2D/c_g) X² exp(−δX). To see the constants, the reflected argument has real part at least 1/t and its partition product differs from one by at most 5 exp(−1/t). Here t = c_g/X ≤ 1/2. The product has modulus below three, so the g-th power differs from one by at most 5g·3^g exp(−1/t). The central error, minor arc and connector now have coefficients bounded by C, π(C+2^g) and 2^g after extracting the common exponential and saddle amplitude, exactly as in Appendix E of the supplement. For g ≤ 8, 1 ≤ c_g ≤ 43, 2D/c_g ≤ 10^10 and δ ≥ 1/5000. Hence the contour error is at most X^(−11). In fact 10 log 10 + 13 log X ≤ X/5000 at X = 4,000,000 and the right side grows faster thereafter.
2. **Polynomial.** Use k = 11 in §2.2. The coefficient norm of Q₀ is at most 3^10 by the Chebyshev recurrence. At each of the next eleven steps the numerator has degree at most 11 and norm at most twice the preceding norm. Division by 1−u uses partial sums. Thus every Q_h through h = 11 has norm at most B = 3^10·22^11. For 0 ≤ z ≤ 1/2, the remainder of W_g(z) is bounded by 2B z^11 because u ≥ 1/2 and 1−u ≤ z. For z > 1/2 each z^h is at most 2^(11−h) z^11, and each coefficient has absolute value at most B. Both bounds are at most 10^24 z^11 since 11·2^11·B < 10^24.
3. **Gaussian.** The normalized moment of s^22 is 21!!/2^11 < 10^7. With z = s²/(2X) the integral error is at most 10^24·10^7/(2X)^11. Adding the contour error gives the stated 10^30/X^11 envelope.

For F use the prescribed truncation at d_g with no analytic error. All operations in interval_witness.py round outwards on a mesh of 10^(−110). Square roots use integer square root. Machin’s identity for π uses alternating arctangent series with the next term bounding the error. Taylor’s formula on [−1,1] bounds the exponential error by 3/81! < 10^(−110).

## What the first omitted term suggests

For E, the next retained entries at order K = 9 are (55, 3, 5, 1, 217/5) for g = (2,4,6,8,10). Reproduce the list with verify_rows.py --order 9 in the Lean directory. Write k = (10−g)/2, c = π√(2/3), w_g(n) = φ(n/g)/φ(n) on multiples of g and zero otherwise, and G_g = g^((g+2)/2)/24^((g−1)/4). The leading residual from §11.3 has contributions

    E     w_g(n) G_g c[g,k] (cg/2)^k
    F     the same plus w_g(n) G_g c[g,0] β[g,k] / c^k for g < 10.

These follow by expanding one more order. Each forward difference of the partition term contributes the leading factor cg/(2√n). In E−F the omitted Watson coefficient at this order contributes only through the zeroth difference, since a positive difference cancels its common leading term. The five weights are determined by gcd(n,3600). Checking every divisor of 3600 gives the largest absolute leading residual for both formulas at gcd(n,3600) = 30.

| Formula | Maximum leading magnitude | Its fourth power |
|---|---:|---:|
| E | 16,425.51 | 7.28 × 10^16 |
| F | 16,743.38 | 7.86 × 10^16 |

The fourth power comes from equating the leading prediction |R| n^(−1/4) for n² times the relative error to one. **This is only a scale estimate.** The ignored terms have no certified numerical bound in this range. It gives neither a sufficient threshold nor a necessary one.

## Small-input check

The two columns in exact125.csv are the 125 completed rows from the earlier A002956-exact-values-and-bounds.csv project data, including the singleton zero. No estimates or lower bounds were used. scale_check.py recomputes E using integer array multiplication and rational weights, and F using 75-digit decimal arithmetic. For n from 1 through 125 the smallest observed n²-scaled absolute relative errors are 52.55 for E at n = 54 and 20.53 for F at n = 50. The large interval witness does not depend on this file.
