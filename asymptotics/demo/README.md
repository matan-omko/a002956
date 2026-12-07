# Leading digits and digit count of a(n) at n = 11⁴⁰⁰⁰⁰⁰⁰

The input is a power of 11 so that only the first of the nine rows contributes. The input still has 4,165,571 decimal digits. A short description of the output fits on a page.

| Quantity | Result |
|---|---|
| First 25 digits of a(n) | **3024881436079007295439796** |
| Decimal length D of a(n) | 2613394691203668686610667…1586942342038127363378428 |
| Decimal length of D | 2,082,786 |
| F(n)/Z(n) in hexadecimal | 0x0.21975ead062e62009a1c31fce25b88639a23c5f072f56283… |
| Relative interval width for F(n)/Z(n) | Less than 2⁻⁸⁰/n² |

The full integer D is in `digit-count.txt`. The count a(n) itself has D decimal digits. The calculation encloses the normalized elementary approximation and recovers the leading digits and the length of the true count. It avoids writing out a(n).

The relative error theorem is proved in Lean. This numerical demonstration is separate. Its correctness also relies on the arithmetic below, the C++ implementation and the GMP and MPFR libraries. The digit extraction uses the theorem at this input. The full-precision approximation does not require factoring an arbitrary integer or evaluating a huge exponential directly.

## Reproduce

Run from this directory on 64-bit Linux with a C++17 compiler, GMP, MPFR, Python 3 and coreutils. On Debian the development packages are `libgmp-dev` and `libmpfr-dev`. The script compiles in a temporary directory, computes both outputs, compares them byte for byte, checks the polynomial coefficients, checks the width and verifies the checksums.

```sh
sh reproduce.sh
```

For 64-bit Debian with GMP development headers and only the MPFR 4.x runtime, use `MPFR_LIB=-l:libmpfr.so.6 sh reproduce.sh`. The compatibility header prefers the official MPFR header whenever available.

On one Xeon Platinum 8573C process with GMP 6.3.0 and MPFR 4.2.2, the two stages took 13.65 s and 16.86 s excluding compilation. These are individual measurements. See `result.txt` and `digits-result.txt`.

## Stage 1 · Normalize before evaluating

Set N = 11²⁰⁰⁰⁰⁰⁰, n = N², d = 1/N, c = π√(2/3), Z(n) = exp(cN). The totient is 10n/11. The one-color elementary formula has only two nonzero terms in its Bessel polynomial. In the nine-row formula the difference coefficients are 1, 1, 9, 68 and 500. Expanding the differences gives weights 441, −1813, 2805, −1932 and 500 on the arguments n through n+4.

For each j from 0 to 4 put u = j−1/24 and r = √(1+u d²). The exact shifted factor is

    Gⱼ(d) = exp(c u d / (r+1)) · (1 − d/(c r)) / (1+u d²).
    F(n)/Z(n) = (5√3/66) Σⱼ weightⱼ Gⱼ(d).

Rationalizing the exponent avoids subtracting two close numbers. To bound the error after degree four, consider complex d with |d| ≤ 1/16. The principal root r has positive real part, |r| ≥ √(63/64) > 1/2, and |1+r| ≥ 1. Since |u| ≤ 4 and 1 < c < 4, the exponential has modulus at most e and |Gⱼ| < 20. Cauchy’s coefficient bound and the geometric series give the following estimate for real d ≤ 1/32.

    |Σⱼ weightⱼ (Gⱼ − Taylor₄ Gⱼ)| ≤ 7491 · 20 · 2 · 16⁵ d⁵ < 2⁴⁰ d⁵.

Let s be the binary length of N and put p = 4s+128. Since d ≤ 2^(1−s) and s ≥ 174, this tail is less than 2^(−p). The program widens each endpoint by one unit before multiplying by the amplitude. The polynomial itself is evaluated in `scaled.cpp` using z = cd, v = d/c and w = d². The independent rational expansion in `check.py` verifies its coefficients.

All fixed-point endpoints are integers in units of 2^(−p). Let r₀ = 3s+160. MPFR rounds π downward with r₀+16 bits of precision, then the program shifts by r₀ and rounds downward to an integer π₀. The dyadic grid is nested, so π₀ = floor(π·2^r₀). With c₀ = floor(√(2π₀²/3)) we have c₀ ≤ c·2^r₀ < c₀+2. GMP floor roots and directed integer divisions enclose each remaining arithmetic operation. Products use nonnegative intervals. Negative polynomial coefficients exchange the two endpoints before directed division.

The three lines of `F-over-Z.hex` contain p in decimal, L in hexadecimal and W in decimal. The interval is [L/2^p, (L+W)/2^p]. For this input p = 27,675,584 and W = 30. An integer comparison verifies W·n²·2⁸⁰ < L, so even selecting the lower endpoint gives relative error less than 2⁻⁸⁰/n² with respect to F(n)/Z(n).

## Stage 2 · Recover digits of the count

The proved inequality |F(n)/a(n) − 1| < 1/n² implies |log₁₀(a(n)/F(n))| ≤ 2/n² < 2⁻²⁰⁰. In `digits.cpp` the bounds for log₁₀ a(n) therefore come from

    c N / log(10) + log₁₀(F(n)/Z(n)) ± 2⁻²⁰⁰,

where log is natural. For the first term the precision is s+256 bits. The lower and upper constants for π and log(10) are formed by rounding down and taking the next representable number. Division uses the opposite endpoint in the denominator. The second term uses directed 320-bit arithmetic and the full interval from Stage 1. The small symmetric margin covers the theorem’s error.

Both endpoints have the same integer part J. Consequently D = J+1 is the decimal length. If f is the fractional part of log₁₀ a(n), the leading 25 digits are floor(10^(24+f)). Directed evaluation at both ends gives the same integer here as well. The program fails if either agreement test fails.
