"""Recompute the preprint table and both extra sharpness coefficients. Python 3.10+."""
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
import argparse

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
                        help='print the general expansion table (larger K can be costly)')
    K = parser.parse_args().order
    if K is not None:
        if K < 0:
            parser.error('order must be nonnegative')
        for g in range(1, K+2):
            print(g, *coefficients(g, (K+1-g)//2), flush=True)
        return

    paper = Path(__file__).resolve().parents[1] / 'paper/A002956-preprint.tex'
    body = paper.read_text().split(r'\label{tab:nine}', 1)[1]
    rows = body.split(r'\midrule', 1)[1].split(r'\bottomrule', 1)[0].strip().splitlines()
    if len(rows) != 9:
        raise ValueError('Expected nine rows in Table 1')
    for g, line in enumerate(rows, 1):
        d = (9-g)//2
        cells = line.strip().removesuffix(r'\\').split('&')
        expected = [Fraction(v.strip('$ ')) for v in cells[2:] if v.strip()]
        row = coefficients(g, d)
        if [int(v) for v in cells[:2]] != [g,d] or row != expected:
            raise ValueError((g, d, row, cells))
        print(g, *row)
    if coefficients(2,4)[4] != 55 or coefficients(1,5)[5] != 5892:
        raise ValueError('Incorrect boundary coefficient')
    print('Table 1 agrees in all 25 entries. Also c[2,4] = 55 and c[1,5] = 5892.')


if __name__ == '__main__':
    main()
