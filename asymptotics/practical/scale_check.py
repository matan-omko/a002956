"""Numerical exploration only. Requires the Python standard library."""
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
from math import comb, gcd, prod, factorial
from pathlib import Path
import csv
from interval_witness import pi as interval_pi, D as mesh
getcontext().prec=75
pi=D(interval_pi.lo)/mesh
c=pi*(D(2)/3).sqrt()
rows={1:[1,1,9,68,500],2:[1,1,3,15],3:[Q(5,3),1,2,12],
      4:[Q(5,2),1,3],5:[5,1,4],6:[Q(19,3),1],7:[Q(97,7),1],8:[Q(73,4)],9:[Q(95,3)]}
def dec(v):return D(v.numerator)/v.denominator
def phi(n):return sum(gcd(n,k)==1 for k in range(1,n+1))
def partitions(g,N):
    P=[1]+[0]*N
    for _ in range(g):
        for j in range(1,N+1):
            for k in range(j,N+1):P[k]+=P[k-j]
    return P
def beta(g,k):
    return Q(prod((2*i-1)**2-(g+2)**2 for i in range(1,k+1)),8**k*factorial(k))
def elementary(g,m,d):
    T=24*m-g
    x=pi*D(g*T).sqrt()/6
    S=2*pi*(D(g)/T).sqrt().sqrt()**(g+2)*x.exp()/(2*pi*x).sqrt()
    return S*sum(dec(beta(g,k))/x**k for k in range(d+1))
def approx(n,P):
    E,F=Q(0),D(0)
    for g,C in rows.items():
        if n%g:continue
        q=n//g
        B=[elementary(g,q+k,len(C)-1) for k in range(len(C))]
        for j,u in enumerate(C):
            for k in range(j+1):
                w=phi(q)*u*(-1)**(j-k)*comb(j,k)
                E+=w*P[g][q+k]
                F+=dec(w)*B[k]
    return E,F

def exact_checks():
    P={g:partitions(g,125//g+4) for g in rows}
    values=[]
    for row in csv.DictReader(Path(__file__).with_name('exact125.csv').open()):
        n,a=map(int,(row['n'],row['a']))
        E,F=approx(n,P)
        e,f=abs(E-a)*n*n/a,abs(F-a)*n*n/a
        values.append((n,a,E,F,e,f))
        if n in (11,83,100,125):print('n =',n,'  a =',a,'  E =',E,'  F =',f'{F:.10f}','  scaled errors',f'{dec(e):.9f}',f'{f:.9f}')
    for j in (4,5):
        n,a,E,F,e,f=min(values,key=lambda r:r[j])
        print('EF'[j-4],'minimum n² relative error',f'{dec(e) if j==4 else f:.8f}','at',n)
    print('Simultaneous passes:',[row[0] for row in values if max(row[-2:])<1])
def residuals():
    # Coefficients retained for the first time at order K=9.
    # Cross-check using 'python verify_rows.py --order 9' in the Lean directory.
    added={2:55,4:3,6:5,8:1,10:Q(217,5)}
    R={}
    for g,u in added.items():
        k=(10-g)//2
        G=D(g)**((g+2)//2)/D(24).sqrt().sqrt()**(g-1)
        e=G*dec(u)*(c*g/2)**k
        f=e+(G*dec(rows[g][0])*dec(beta(g,k))/c**k if k else D(0))
        R[g]=(e,f)
    # D_g = g*rad(g). All D_g for g=2,4,6,8,10 divide 3600.
    for j in (0,1):
        def coeff(n):
            return sum(v[j]*phi(n//g)/phi(n) for g,v in R.items() if n%g==0)
        top,d=max((abs(coeff(n)),n) for n in range(1,3601) if 3600%n==0)
        print('EF'[j],'max |first residual|',f'{top:.8f}','at gcd(n,3600) =',d,'  heuristic fourth power',f'{top**4:.9E}')
if __name__=='__main__':
    exact_checks()
    residuals()
