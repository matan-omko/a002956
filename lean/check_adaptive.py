"""Independent tests for the adaptive partition estimate at orders zero through eight."""
from math import gcd
from fractions import Fraction as Q
from adaptive import approximations, select

# Page 3. Entries are copied here to make this check independent of the calculator.
rows = [[1,1,9,68,500],[1,1,3,15],[Q(5,3),1,2,12],[Q(5,2),1,3],
        [5,1,4],[Q(19,3),1],[Q(97,7),1],[Q(73,4)],[Q(95,3)]]
def coin_products(g, m):
    values = [1]+[0]*m
    for a in range(g):
        for j in range(1,m+1):
            for s in range(j,m+1):
                values[s] += values[s-j]
    return values

def check(N=250):
    products = {g:coin_products(g,N//g+4) for g in range(1,10)}
    for n in range(1,N+1):
        inc = [Q(0) for _ in range(9)]
        for g,row in enumerate(rows,1):
            if n % g:
                continue
            q = n//g
            phi = sum(gcd(i,q)==1 for i in range(1,q+1))
            d = products[g][q:q+len(row)]
            for j,v in enumerate(row):
                inc[g-1+2*j] += phi*v*d[0]
                d = [b-a for a,b in zip(d,d[1:])]
        table = [sum(inc[:i+1]) for i in range(9)]
        assert table == list(approximations(n,8)), n
        passed = [all(abs(table[i]-table[t]) <= table[0]/n**(t//4)
                      for t in (0,4,8) if t<=i) for i in range(9)]
        for cap in range(9):
            k = max(j for j in range(cap+1) if all(passed[:j+1]))
            assert select(n,cap) == (k,table[k],k+1 if k<cap else None), (n,cap)
    print('Verified',N,'inputs at nine orders and',9*N,'cap selections.')
if __name__ == '__main__':
    check()
