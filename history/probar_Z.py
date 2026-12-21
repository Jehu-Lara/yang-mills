"""Pruebas locales de fórmulas. No son mediciones de la brecha de Wilson."""
from fractions import Fraction as R
from math import log
from random import Random
import numpy as np

def cociente(z, r):
    return (1+r*z)*(1+r*z**3)/(1+r*z**2)**2

assert cociente(R(1,6),8)==R(196,121)
assert cociente(R(1,4),8)==R(3,2)
assert R(196,121)*R(31,33)**2>R(21,16)*R(17,16)
assert R(17,13)<R(21,16)
assert 600000*R(1,2**32)*2<R(1,100)
assert R(197,603)>R(13,40)
assert R(98-26,3)==24 and R(24,4**4)==R(3,32)
for a in (R(31,27),R(17,13),R(21,16),R(196,121)):
    print(a, "log", round(log(float(a)),12))

def test_moments():
    rng=Random(210016)
    for i in range(3000):
        ys=[(R(rng.randrange(1001),1000),rng.randint(1,50)) for j in range(rng.randint(1,7))]
        w=sum(v for _,v in ys)*R(13,27)
        a,b,c=[w+sum(v*z**k for z,v in ys) for k in (1,2,3)]
        assert b*b<=a*c and 13*a*c<=17*b*b
    print("3000 leyes finitas con peso de borde 13/40, aritmetica racional")

def test_force():
    rng=np.random.default_rng(1906)
    q=rng.normal(size=(2000,6,4))
    q/=np.linalg.norm(q,axis=2,keepdims=True)
    x=q[:,:,0]
    # Coordenadas del producto de enlace y grapa, orientadas en el mismo sentido.
    # Derivada por las tres multiplicaciones izquierdas unitarias de SU(2).
    deriv=-q[:,:,1:].sum(axis=1)
    true=(deriv**2).sum(axis=1)
    adj=4*x*x-1
    loops=((3-adj)/4).sum(axis=1)
    for i in range(6):
        for j in range(i):
            minus=(q[:,i]*q[:,j]).sum(axis=1)
            plus=x[:,i]*x[:,j]-(q[:,i,1:]*q[:,j,1:]).sum(axis=1)
            loops+=minus-plus
    error=np.max(np.abs(true-loops))
    assert error<1e-12
    print("2000 grupos de seis grapas SU(2), error maximo",error)

if __name__=="__main__":
    test_moments()
    test_force()
