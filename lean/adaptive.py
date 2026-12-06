"""Exact-rational A002956 approximations and the current-input order test.

The cap is a resource limit. For the asymptotic theorem use a cap that
tends to infinity. The output does not certify a rounding decision.
"""
import argparse
from fractions import Fraction
from functools import lru_cache
from math import comb
from verify_rows import coefficients

def phi(n):
    a, p = n, 2
    while p*p <= n:
        if n % p == 0:
            a -= a//p
            while n % p == 0:
                n //= p
        p += 1
    return a - a//n if n > 1 else a

@lru_cache(None)
def partitions(g, m):
    """All P_g(i) for 0 <= i <= m via logarithmic differentiation."""
    sig = [0]*(m+1)
    for d in range(1,m+1):
        for t in range(d,m+1,d):
            sig[t] += d
    P = [1]
    for i in range(1,m+1):
        a, r = divmod(g*sum(sig[t]*P[i-t] for t in range(1,i+1)),i)
        if r:
            raise ArithmeticError('nonintegral partition coefficient')
        P.append(a)
    return P

@lru_cache(None)
def coeff(g,j):
    return coefficients(g,j)[j]

def approximations(n, cap):
    """Accumulate precisely the terms newly visible at k = g-1+2j."""
    total = Fraction(0)
    for k in range(cap+1):
        for g in range(k+1,0,-2):
            if n % g:
                continue
            q, j = n//g, (k+1-g)//2
            P = partitions(g, q + (cap+1-g)//2)
            diff = sum((-1)**(j-i)*comb(j,i)*P[q+i] for i in range(j+1))
            total += phi(q)*coeff(g,j)*diff
        yield total

def select(n, cap):
    if n < 1 or cap < 0:
        raise ValueError('require n >= 1 and cap >= 0')
    E = []
    for k, x in enumerate(approximations(n,cap)):
        E.append(x)
        if any(abs(x-E[4*r])*n**r > E[0] for r in range(1+k//4)):
            return k-1, E[-2], k
    return cap,E[-1],None

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n',type=int,nargs='+')
    parser.add_argument('--cap',type=int,default=8)
    args = parser.parse_args()
    print('n,cap,selected_order,partition_estimate,first_rejected_order')
    for n in args.n:
        k, val, stop = select(n,args.cap)
        print(n,args.cap,k,val,'' if stop is None else stop,sep=',')
