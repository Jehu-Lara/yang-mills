"""Exact B7 polynomial certificate on a single quaternion with a binary boundary."""
from fractions import Fraction as F
from math import comb,factorial
from functools import lru_cache

def add(*a):
    return [sum((p[i] for p in a if i<len(p)),F(0)) for i in range(max(map(len,a)))]
def scale(p,b): return [b*x for x in p]
def mul(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c
def product_series(x,n,f):
    a=[F(f(n))]
    for i in reversed(range(n)): a=add([F(f(i))],mul(x,a))
    return a
def w(n): return product_series([-1,1],n,lambda i:F(1,factorial(i)))
@lru_cache(None)
def haar_moment(i):
    if i%2: return F(0)
    m=i//2
    return F(comb(2*m,m), (m+1)*4**m)
def J(p):return sum((x*haar_moment(i) for i,x in enumerate(p)),F(0))
def deriv(p): return [i*x for i,x in enumerate(p) if i]
def invlap(p):
    # Delta x^k = k(k-1)x^(k-2) - k(k+2)x^k
    a=p[:]
    phi=[F(0)]*len(p)
    for k in reversed(range(1,len(a))):
        phi[k]=-a[k]/(k*(k+2))
        if k>1:a[k-2]-=k*(k-1)*phi[k]
    if a[0]!=0: raise ValueError("not centered")
    return phi
def certificate(n):
    wn=w(n)
    rn=product_series(add([1],scale(wn,-1)),n,lambda i:1)
    d=J(mul(wn,[0,1]))*sum((1-J(wn))**i for i in range(n+1))
    p=mul(wn,[d,-1])
    p[0]-=J(p)
    a=mul(rn,deriv(invlap(p)))
    # X=a(x) grad x ; D X=(a'+a)(1-x^2)-3xa
    res=add([0,1],mul([1,0,-1],add(a,deriv(a))),mul([0,-3],a))
    upper=J(mul(w(12),mul(res,res)))
    # after averaging b, 2WG-W^2=1-d^2+2dx
    lower=J(mul(w(13),[1-d*d,2*d]))-F(2**14,factorial(14))*(1+d*d+2*abs(d))
    return upper,lower,len(a)-1
if __name__=="__main__":
    for n in (2,4,6,8):
        u,l,k=certificate(n)
        print("n degree upper lower margin",n,k,float(u),float(l),float(l/10-u))
    if not (0<=10*u<l): raise ValueError("certificate failed")
    print("Exact rational test passed for eta=9/10.")
