"""Regression test for the finite interpolation target, using exact rationals.
Run with Python 3.8+ without optimization. No external dependencies.
"""
from itertools import combinations
from math import prod
from fractions import Fraction as F

# Pfaffian and boundary routines from the paper's bounded.py checks.
Fr = F
def pf(A):
    n=len(A)
    if n==0:return Fr(1)
    t=Fr(0)
    for j in range(1,n):
        idx=[k for k in range(n) if k not in(0,j)]
        t+=(-1)**(j+1)*A[0][j]*pf([[A[a][b] for b in idx] for a in idx])
    return t
def poch(z,q,n):
    r=Fr(1)
    for k in range(n): r*=1-z*q**k
    return r
def dw(M,z,s,d,e,q):
    L=[Fr(1),1-z*s+d]
    for m in range(M): L.append((1-z)*(1+s*q**(m+1))*L[m+1]+((z-s*q**(m+1))*(1-z*s*q**m)+e*q**m)*L[m])
    return [L[m]/poch(q,q,m) for m in range(M+1)]
def R(u,q,z,s0,d,e):   # right side of thm:four
    N=len(u)
    Nn=lambda a,b:(1-z*a)*(1-z*b)*((1-q)*(1-s0*a)*(1-s0*b)+(1-s0)*(q-s0)*(1-a*b))+d*(1-s0)*(1-z)*(1-a*b)*(1-q*a*b)+e*(1-a)*(1-b)*(1-a*b)
    odd=N%2; n=N+odd
    A=[[Fr(0)]*n for _ in range(n)]
    for i in range(N):
        if odd:
            b=(1-s0)*(1-z*u[i])+d*(1-u[i]);A[0][i+1]=b;A[i+1][0]=-b
        for j in range(N):
            if i!=j:A[i+odd][j+odd]=(u[i]-u[j])*Nn(u[i],u[j])/((1-u[i]*u[j])*(1-q*u[i]*u[j]))
    r=pf(A)
    for i in range(N):
        r/=(1-u[i])*(1-s0*u[i])
        for j in range(i+1,N): r*=(1-q*u[i]*u[j])/(u[i]-u[j])
    return r

q = F(2, 7)
alphabet = [F(1,7), F(2,9), F(3,11), F(4,13)]

def uniform(u, z):
    n = len(u)
    offset = n % 2
    mat = [[F(0) for _ in range(n+offset)] for _ in range(n+offset)]
    value = F(1)
    for i, a in enumerate(u):
        value /= 1-a
        if offset:
            mat[0][i+1] = 1-z
            mat[i+1][0] = z-1
        for j in range(i+1, n):
            b = u[j]
            value *= (1-q*a*b)/(a-b)
            Q = 1-(1+q)*z+z*z-(1-q)*z*(a+b)+((1+q)*z-q*(1+z*z))*a*b
            m = (a-b)*Q/((1-a*b)*(1-q*a*b))
            mat[i+offset][j+offset] = m
            mat[j+offset][i+offset] = -m
    return value * pf(mat)

def candidate(u,z,c,d,e):
    weights = dw(len(u),z,c,d,e,q)
    val = F(0)
    for m in range(len(u)+1):
        for S in combinations(u,m):
            T = [x for x in u if x not in S]
            val += weights[m]*poch(q,q,m)*uniform(T,z)*prod(x-c for x in T)*prod(
                (x-q*y)/(x-y) for x in T for y in S)
    return val

def target(u,z,c,d,e):
    return prod(1-c*x for x in u)*R(u,q,z,c,d,e)

tests = nodes = 0
for z in [F(-4,3), F(0), F(1), F(3,5)]:
    for n in range(5):
        u = alphabet[:n]
        for c in [F(1,3), F(-1), F(0)] + u:
            for d,e in [(F(1,6),F(-2,5)), (c-z,(c-z)*(q-z*c)), (z*c-1,(q*c-z)*(1-z*c))]:
                assert candidate(u,z,c,d,e) == target(u,z,c,d,e)
                tests += 1
                d1 = 1-z*c+d
                if c in u and d1:
                    for f in [candidate, target]:
                        assert f(u,z,c,d,e) == d1*f([x for x in u if x != c],z,q*c,(e+(q*c-z)*d)/d1,q*e)
                    nodes += 1
print(tests, "finite identities,", nodes, "node reductions on both sides")
