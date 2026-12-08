"""Exact rational coefficients for the row-dependent even-step formula.

Run with Python 3.10+ from anywhere in the unpacked bundle. For larger orders
the original defect enumeration can be very expensive. No floating-point
partition approximations enter the tests.
"""
from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path
import argparse
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'lean'))
from verify_rows import coefficients


def step(m, g):
    return 2 * ((m + 2 * g - 1) // (2 * g))


def transform(c, h):
    """Jet recurrence in Section 2. Entries c[j] already include division by g."""
    row = [factorial(i) * a for i, a in enumerate(c)]
    result = []
    for j in range(len(c)):
        result.append(row[0] / factorial(j))
        row = [row[i+1] + (i - j*h)*row[i] for i in range(len(row)-1)]
    return result


def recover(d, h):
    """Independent polynomial substitution z=((1+u)^h-1)/h."""
    size = len(d)
    power = [F(1)] + [F(0)]*(size-1)
    out = [F(0)]*size
    w = [F(comb(h, j), h) if 0 < j <= h else F(0) for j in range(size)]
    for c in d:
        out = [a+c*b for a, b in zip(out, power)]
        power = [sum((power[j]*w[i-j] for j in range(i+1)), F(0)) for i in range(size)]
    return out


def weights(d, h):
    """Return coefficients of P_g(q+i*h) directly."""
    return [sum((d[j]*(-1)**(j-i)*comb(j,i)/h**j for j in range(i, len(d))), F(0))
            for i in range(len(d))]


def check(m):
    print('g  h  d_j (in increasing order)   |   weights of P_g(q+i*h)')
    total = 0
    for g in range(1, m+1):
        h = step(m, g)
        c = coefficients(g, (m-g)//2)
        if not (m <= g*h < m+2*g and 16*g*(len(c)-1)*h <= 9*m*m):
            raise ValueError(('node bound', m, g))
        for h0 in sorted({1, 2, 3, 4, h}):
            d = transform(c, h0)
            if recover(d, h0) != c or (h0 == 1 and c != d):
                raise ValueError(('polynomial mismatch', m, g, h0))
            for j in range(1, len(c)):
                a = d[j]*factorial(j)
                if h0%2 == 0 and (a.denominator != 1 or a.numerator%2 != 1):
                    raise ValueError(('oddness', m, g, h0, j))
            wt = weights(d, h0)
            for i in range(len(c)):
                if sum(a*comb(j*h0, i) for j,a in enumerate(wt)) != c[i]:
                    raise ValueError(('node polynomial mismatch', m, g, h0, i))
            total += 1
        d = transform(c, h)
        print(g, h, *d, '  |  ', *weights(d, h), flush=True)
    print(f'{total} exact change-of-basis tests passed for m={m}, K={m-1}.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('-m', type=int, default=9, help='number of power terms, equal to K+1')
    args = parser.parse_args()
    if args.m < 1:
        parser.error('m must be positive')
    check(args.m)
