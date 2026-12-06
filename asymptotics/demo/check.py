"""Recompute the Taylor polynomial exactly and check the endpoint width."""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb, factorial
from pathlib import Path
from sys import argv

# Exponents of d and c. Keep d-degree at most four.
def mul(f,g):
    v = defaultdict(Q)
    for (a,b),x in f.items():
        for (i,j),y in g.items():
            if a+i <= 4:
                v[a+i,b+j] += x*y
    return dict(v)

def coeffs():
    moments = [1,1,9,68,500]
    weights = [sum((-1)**(k-j)*comb(k,j)*moments[k] for k in range(j,5)) for j in range(5)]
    assert weights == [441,-1813,2805,-1932,500]
    assert sum(map(abs,weights)) == 7491
    total = defaultdict(Q)
    for j,w in enumerate(weights):
        u = j-Q(1,24)
        delta = {(1,1):u/2,(3,1):-u*u/8}
        exponential = defaultdict(Q)
        f = {(0,0):Q(1)}
        for k in range(5):
            for key, value in f.items():
                exponential[key] += value/factorial(k)
            f = mul(f,delta)
        den = {(0,0):Q(1),(2,0):-u,(4,0):u*u}
        correction = {(0,0):Q(1),(1,-1):-1,(3,-1):u/2}
        for key, value in mul(exponential,mul(den,correction)).items():
            total[key] += w*value
    return {k:v for k,v in total.items() if v}

expected = {(0,0):1,(1,1):Q(23,48),(1,-1):-1,
            (2,2):Q(10897,4608),(2,0):-Q(23,16),
            (3,3):Q(6367751,663552),(3,1):-Q(10897,768),(3,-1):Q(23,16),
            (4,4):Q(4810098721,127401984),(4,2):-Q(31838755,331776),
            (4,0):Q(54485,1536)}
assert coeffs() == expected
print("All Taylor coefficients match exact rational expansion.")
if len(argv)>1:
    k = int(argv[2]) if len(argv)>2 else 2000000
    N = 11**k
    lines = Path(argv[1]).read_text().splitlines()
    p, lo, width = int(lines[0]), int(lines[1],16), int(lines[2])
    assert p == 4*N.bit_length()+128 and p>=824
    assert 0 < width and (width*N**4 << 80) < lo
    print(f"Relative width < 2^-80/n^2 at n = 11^{2*k}.")
