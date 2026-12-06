"""Independent finite certificate for all nine Laurent numerators. Python 3.10+."""
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
import argparse
import ast
import re

def kernels(g):
    # Reachable kernel colors, with multiplicity of multisets giving that set.
    answer = Counter()
    def visit(first, K):
        answer[K] += 1
        for c in range(first, g):
            if (-c) % g not in K:
                visit(c, K | frozenset((r+c) % g for r in K))
    visit(1, frozenset({0}))
    return answer

def numerator(g,b):
    types = [(j,c) for j in range(1,b+1) for c in range(g)]
    empty = frozenset({(0,0)})
    def add(U,j,c):
        return U | frozenset((w+j,(r+c)%g) for w,r in U if w+j<=b)
    # Negative colors are defined by writing a negative residue as -j-cq.
    negatives = Counter()
    def visit(first, remaining, N):
        if remaining==0:
            negatives[N]+=1
            return
        for i in range(first,len(types)):
            j,c = types[i]
            if j>remaining: break
            visit(i,remaining-j,add(N,j,c))
    visit(0,b,empty)
    forbidden = Counter()
    for K,km in kernels(g).items():
        for N,nm in negatives.items():
            F = frozenset((w,(r-k)%g) for w,r in N if w>0 for k in K)
            forbidden[F] += km*nm
    # State U records all reachable positive (weight,color) pairs through weight b.
    # Its signed polynomial is the ordinary small-part series with its
    # geometric denominators cleared. No truncation in polynomial degree.
    states = {empty:Counter({0:1})}
    for j,c in types:
        nxt = defaultdict(Counter)
        for U,poly in states.items():
            V = U
            for u in range(b//j+1):
                W = add(V,j,c)
                if not all((b,r) in V for r in range(g)):
                    dst = nxt[V]
                    for d,a in poly.items():
                        dst[d+u*j] += a
                        if W!=V: dst[d+(u+1)*j] -= a
                if W==V: break
                V = W
        states = nxt
    row = Counter()
    for U,poly in states.items():
        count = sum(m for F,m in forbidden.items() if U.isdisjoint(F))
        for d,a in poly.items(): row[b-d] += a*count
    return row

def choose(s,k):
    v=1
    for i in range(k): v=v*(s-i)//(i+1)
    return v

def coefficients(g, d):
    """Exact row from the kernel histogram and the all-colour defect cutoff."""
    H=Counter()
    for K,m in kernels(g).items():
        H[len(K)]+=m
    row=[sum(H.values())]
    for j in range(1,d+1):
        row.append(g*sum(H[r]*choose(1-r,j-r) for r in range(1,j+1)))
    for b in range(2,2+2*(d-1)//g):
        depth=1+(g*(b-1)+1)//2
        for shift,multiplicity in numerator(g,b).items():
            for j in range(depth,d+1):
                row[j]+=multiplicity*choose(shift,j)
    return [Fraction(v,g) for v in row]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--order', type=int, metavar='K',
                        help='print the general expansion table; larger K can be costly')
    K = parser.parse_args().order
    if K is not None:
        if K < 0:
            parser.error('order must be nonnegative')
        print('g  c[g,0] ... c[g,d]')
        for g in range(1,K+2):
            d = (K+1-g)//2
            print(g, *coefficients(g,d), flush=True)
        return
    root=Path(__file__).resolve().parent
    lean=(root/'A002956/Moments.lean').read_text().split('def shiftNumerators')[1].split('| _ =>')[0]
    rows={int(g):ast.literal_eval(v) for g,v in re.findall(r'\| (\d+) => (\[.*\])',lean)}
    assert set(rows)==set(range(1,10))
    for g,bmax in enumerate([7,5,5,3,3,1,1,0,0],1):
        total=Counter()
        for b in range(bmax+1):
            total.update(numerator(g,b))
        T=sorted((s,n) for s,n in total.items() if n)
        if T!=rows[g]: raise ValueError((g,T,rows[g]))
        moments=[Fraction(sum(n*choose(s,k) for s,n in T),g) for k in range((9-g)//2+1)]
        print(g,bmax,len(T),' '.join(map(str,moments)),flush=True)
    print('All nine integer Laurent polynomials agree exactly.')
if __name__=='__main__': main()
