"""A002956 diagnostic. Requires Python 3.10+, no third-party packages.

Normalize by M(n) = phi(n) exp(pi sqrt(2n/3))/(4 sqrt(3)n).
Use integer intervals on a mesh of 10^(-110); every operation rounds outwards.
See NOTES.md for the explicit bound attached to the Watson polynomial.
The arithmetic here is independent of Lean. Run with assertions enabled.
"""
from math import comb, gcd, factorial, isqrt, prod
from fractions import Fraction as Q

D = 10**110
class I:
    __slots__ = ("lo","hi")
    def __init__(self, x, hi=None):
        if hi is None:
            self.lo = int((D*x)//1)
            self.hi = -int((-D*x)//1)
        else:
            self.lo, self.hi = x, hi
            assert x <= hi
    def __neg__(a):
        return I(-a.hi,-a.lo)
    def __add__(a,b):
        b=iv(b)
        return I(a.lo+b.lo,a.hi+b.hi)
    __radd__=__add__
    def __sub__(a,b):
        return a+(-iv(b))
    def __rsub__(a,b):
        return iv(b)+(-a)
    def __mul__(a,b):
        b=iv(b)
        v=[x*y for x in (a.lo,a.hi) for y in (b.lo,b.hi)]
        return I(min(v)//D, -((-max(v))//D))
    __rmul__=__mul__
    def __truediv__(a,b):
        b = iv(b)
        assert b.lo>0
        return a*I(D*D//b.hi, -((-D*D)//b.lo))
    def __rtruediv__(a,b):
        return iv(b)/a
    def __pow__(a,k):
        assert isinstance(k,int) and k>=0
        out=I(1)
        for _ in range(k):
            out=out*a
        return out
    def sqrt(a):
        assert a.lo>=0
        return I(isqrt(D*a.lo),isqrt(D*a.hi)+1)
    def exp_small(a):
        assert -D<=a.lo<=a.hi<=D
        p=I(1)
        for k in range(80,0,-1):
            p=1+a*p/k
        # |R_80| ≤ e/81! < 10^(-110)
        assert 3*D<factorial(81)
        return p+I(-1,1)
    def brackets(a,d=20):
        unit=D//10**d
        f=lambda x: ('-' if x<0 else '')+str(abs(x)//10**d)+'.'+str(abs(x)%10**d).zfill(d)
        return '['+f(a.lo//unit)+', '+f(-((-a.hi)//unit))+']'
def iv(x):
    if isinstance(x,I):return x
    assert isinstance(x,(int,Q))
    return I(x)

def atan_inv(q):
    v = sum(Q((-1)**k,(2*k+1)*q**(2*k+1)) for k in range(90))
    return I(v)+I(0,I(Q(1,181*q**181)).hi)
pi=16*atan_inv(5)-4*atan_inv(239)
assert 3*D<pi.lo<pi.hi<4*D
rows={1:[1,1,9,68,500],2:[1,1,3,15],4:[Q(5,2),1,3],8:[Q(73,4)]}
weights={1:1,2:Q(1,2),4:Q(1,4),8:Q(1,4)}

def poly(g,d,x):
    ans=I(1)
    for k in range(1,d+1):
        b=Q(prod((2*i-1)**2-(g+2)**2 for i in range(1,k+1)),8**k*factorial(k))
        ans+=b/(x**k)
    return ans

def values(n,g):
    q=n//g
    d=len(rows[g])-1
    base=pi*I(Q(2*n,3)).sqrt()
    for j in range(d+1):
        T=24*(q+j)-g
        x=pi*I(g*T).sqrt()/6
        assert x.lo >= 4_000_000*D
        scale=8*I(3).sqrt()*n*pi*I(Q(g,T)).sqrt().sqrt()**(g+2)*(x-base).exp_small()/(2*pi*x).sqrt()
        err=I(10**30)/(x**11)
        yield scale*(poly(g,10,x)+I(-err.hi,err.hi)),scale*poly(g,d,x)

def stencil(A,coeffs):
    return sum(c*sum((-1)**(j-k)*comb(j,k)*A[k] for k in range(j+1))
               for j,c in enumerate(coeffs))
def witness(n, trace=True):
    assert n%16==8 and gcd(n,105)==1
    e=f=I(0)
    for g,C in rows.items():
        a,b=zip(*values(n,g))
        e+=weights[g]*stencil(a,C)
        f+=weights[g]*stencil(b,C)
    gap=n*n*(f-e)/(e+f)
    if trace:print(n,'E/M',e.brackets(34),'F/M',f.brackets(34),'n^2(F-E)/(E+F)',gap.brackets(16))
    return gap

if __name__=="__main__":
    assert __debug__
    assert witness(3_682_113_048_184).lo>D
