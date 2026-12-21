"""Controles de PERDIDA_T00. Sólo cálculo local y modelos de prueba."""
from fractions import Fraction as Q
from itertools import product
from math import sqrt
import numpy as np

if not __debug__:
    raise RuntimeError('Se necesitan las aserciones.')
def anillo(H,d,h,lam):
    assert d>0 and d+h<H-1
    def value(x,y,n,l):
        return (x*lam**n+y*lam**(l-n))/(1+x*y*lam**l)
    def response(x,y,n,l):
        return value(x,y,n,l)-value(x,y,n+h,l)
    # Orden en el ciclo: X_{-1}, X_0, X_{H-1}, X_H
    def prob(a,b,c,e):
        return ((1+a*b*lam)*(1+b*c*lam**(H-1))*(1+c*e*lam)*(1+e*a*lam**(H-1))) / (16*(1+lam**(2*H)))
    total=I=J=L=R=Z=Q(0)
    for a,b,c,e in product((-1,1),repeat=4):
        p=prob(a,b,c,e)
        f=response(b,e,d,H)
        g=response(a,c,d+1,H)
        z=response(a,e,d+1,H+1)
        I+=p*f*f; J+=p*g*g; L+=p*(f-z)**2; R+=p*(g-z)**2
        Z+=p*z*z; total+=p
    assert total==1 and I==Z+L and J==Z+R and I-J==L-R
    assert I==(1-lam**h)**2*(lam**(2*d)+lam**(2*H-2*d-2*h))/(1+lam**(2*H))
    return I,J,L,R

i,j,l,r=anillo(6,2,1,Q(1,2))
print("Anillo de 12 sitios: I =",i,"I' =",j,"L =",l,"R =",r)
assert i==j and l==r and l>0
for H in (6,9,12,16):
    for d in range(1,H-2):
        for lam in (Q(1,5),Q(1,2),Q(9,10)):
            anillo(H,d,1,lam)
print("Proyecciones condicionales del anillo verificadas con fracciones.")
rng=np.random.default_rng(20261221)
def norm(x):
    return np.linalg.norm(x,axis=-1,keepdims=True)
def mul(x,y):
    a,b=x[...,0:1],x[...,1:]
    c,d=y[...,0:1],y[...,1:]
    return np.concatenate([a*c-np.sum(b*d,axis=-1,keepdims=True),a*d+c*b+np.cross(b,d)],axis=-1)
def inv(q):
    return q*np.array([1.,-1.,-1.,-1.])
def exp(Y):
    t=norm(Y)
    return np.concatenate([np.cos(t),np.sinc(t/np.pi)*Y],axis=-1)
def rand(n):
    q=rng.normal(size=(n,4))
    return q/norm(q)
N=500
Y=rng.normal(size=(N,3))
W=rand(N)
Q0=rand(N)
Q1=rand(N)
Q2=rand(N)
# plaqueta espacial-temporal U0 Q1 U1^-1 W^-1
p=mul(mul(Q0,Q1),inv(mul(W,Q2)))
a,b=.61,.27
Y1=mul(mul(inv(W),np.c_[np.zeros(N),Y]),W)[:,1:]
def plaq(s):
    z0=mul(exp(a*s*Y),Q0)
    z1=mul(exp(b*s*Y1),Q2)
    return mul(mul(z0,Q1),inv(mul(W,z1)))[:,0]
np.testing.assert_allclose(plaq(.53),mul(exp(.53*(a-b)*Y),p)[:,0],atol=2e-14)
step=1.e-4
Hess=(plaq(step)-2*plaq(0)+plaq(-step))/step**2
np.testing.assert_allclose(Hess,-(a-b)**2*norm(Y)[:,0]**2*p[:,0],atol=2.e-7)
print("500 plaquetas SU(2) con transportes no conmutativos. Traza y Hessiano verificados.")
def inner(x,y):
    return (x*y).sum(-1)
def crossprod(gens,W):
    ident=np.zeros_like(W);ident[:,0]=1.
    prod=ident
    D=np.zeros_like(prod); DD=np.zeros_like(prod)
    for v in gens:
        z=np.c_[np.zeros(N),v]
        DD=DD+2*mul(D,z)+mul(prod,mul(z,z))
        D=D+mul(prod,z)
    return mul(DD,W)[:,0]
G=rng.normal(size=(4,N,3))
U=rand(N)
last=mul(mul(U,np.c_[np.zeros(N),G[0]]),inv(U))[:,1:]
upper=sum(inner(G[k]+G[k+1],G[k]+G[k+1]) for k in range(3))+inner(G[3]+last,G[3]+last)
assert np.all(abs(crossprod(G,U))<=upper+1e-11)
V=rng.normal(size=(6,N,3))
lhs=sum(inner(V[i]-V[j],V[i]-V[j]) for i in range(6) for j in range(i+1,6) if i//2!=j//2)
rhs=6*inner(V,V).sum(0)-inner(V.sum(0),V.sum(0))-sum(inner(V[i]-V[i+1],V[i]-V[i+1]) for i in (0,2,4))
np.testing.assert_allclose(lhs,rhs,atol=1e-11)
print("500 formas de esquinas y vértices. Holonomía conservada.")
for m in (1,2,8,20):
    matrix=14*np.eye(m)-np.eye(m,k=1)-np.eye(m,k=-1)
    c=np.r_[0.,1.,np.linalg.solve(matrix,np.eye(m)[0]),0.]
    cost=12*np.sum(c*c)+np.sum(np.diff(c)**2)
    assert abs(cost-(14-c[2]))<1e-12 and cost>=7+4*sqrt(3)-1e-12
    print("capas adicionales",m,"coste",round(cost,12))
print("Controles superados. No se ha acotado el término de recuperación de Wilson en la trayectoria física.")
