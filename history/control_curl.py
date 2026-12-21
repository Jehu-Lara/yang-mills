"""Controles algebraicos auxiliares. No prueban la estimación en Wilson."""
from fractions import Fraction as Q
from itertools import product
import math
import numpy as np

H, d, h, lam = 18, 2, 2, Q(3, 5)
def signal(s, x, y):
    def mean(i):
        return (x * lam**i + y * lam**(H-i)) / (1+x*y*lam**H)
    return mean(d+s)-mean(d+s+h)

def gram(s, t):
    return sum((1+x*y*lam**H)**2 * signal(s,x,y)*signal(t,x,y)
               for x,y in product([-1,1], repeat=2)) / (4*(1+lam**(2*H)))

def J(s):
    return (1-lam**h)**2*(lam**(2*d+s)+lam**(2*H-2*d-2*h-s))/(1+lam**(2*H))

for s,t in product(range(H-d-h),repeat=2):
    assert gram(s,t)==J(s+t)
    assert gram(s,t)**2 <= gram(s,s)*gram(t,t)
print("Gram exacto en el anillo, pares de posiciones:", (H-d-h)**2)

for p in [(1,1,0,0),(5,3,4,0),(3,2,2,1)]:
    assert p[0]**2==sum(x*x for x in p[1:])
    T=np.outer(p,p)
    assert not (np.diag([1,-1,-1,-1])@p@T).any()
    for a,b in product(range(4),repeat=2):
        assert (p[a]*T[b]==p[b]*T[a]).all()
    assert np.array_equal(p[0]**2*T[1:,1:],T[0,0]*np.outer(p[1:],p[1:]))
print("Tres polarizaciones nulas, conservación, rotacional y ecuación C correctos")

# Para J(t)=exp(-M*t) t**(-p), la razón de P no depende de M.
for p in (5,12,14):
    for M in (0,2):
        def logj(t):
            return -M*t-p*math.log(t)
        for t in (2,4,8,16,32):
            lhs=logj(2*t)-2*logj(t)-12*math.log(t)
            assert abs(lhs-((p-12)*math.log(t)-p*math.log(2)))<1e-12
    print("p =",p,"exponente del cociente de P =",p-12)

# Paso Z para P+ y peso integrado con P=1, en aritmética racional.
for n in range(64):
    for Y in [Q(1,1000), Q(2,3), Q(11,2)]:
        K=Q(4096,3)
        Ynext=K*(n+1)*Y**2
        assert 2*K*(n+2)*Ynext <= (2*K*(n+1)*Y)**2
for j in range(1,101):
    s=Q(j,100)**2
    assert s*s*(s**-2-1)/4==(1-s**2)/4 <= Q(1,4)
print("192 pasos extremos en P+ y 100 pesos en S+ comprobados")
