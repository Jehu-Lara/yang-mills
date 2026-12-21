"""Controles matemáticos auxiliares del canal T00. NumPy, sin muestreo de Wilson."""
import math
import numpy as np
from fractions import Fraction as Q
if not __debug__:
    raise RuntimeError("Se necesitan las aserciones.")
rng=np.random.default_rng(20261221)
# Resto de tapas por productos de transformadas. Mismo perfil temporal y espacial por mezcla.
def check(seedN, order):
    nodes,weights=np.polynomial.legendre.leggauss(order)
    ntests=0
    rr=np.random.default_rng(seedN)
    for j in range(65):
        r=rr.uniform(.2,1.5)
        U=rr.uniform(.1,.6)
        h=rr.uniform(.2,1.4)
        b=rr.uniform(.5,2.5)
        t=rr.uniform(.5,12.)
        # Medida auxiliar de masas con un posible átomo nulo.
        masses=rr.uniform(0,1.6,5)
        if j%2==0:
            masses[0]=0.
        massw=rr.dirichlet(np.ones(5))
        # Pruebas temporales atómicas positivas y espaciales en dos puntos opuestos.
        tau=rr.uniform(0,U,4)
        tw=rr.dirichlet(np.ones(4))
        # x=t(E-m), truncado a 75.
        x=(nodes+1)*37.5
        E=masses[:,None]+x[None,:]/t
        k=np.sqrt(E**2-masses[:,None]**2)
        A=(1+np.sinc(2*r*k/np.pi))/2
        prof=np.exp(-E[:,:,None]*tau)@tw
        measure=weights*massw[:,None]*np.exp(-t*E)*prof**2*np.expm1(-h*E)**2*k**5*A
        ratio=np.sum(measure*np.exp(-b*E))/np.sum(measure)
        T=t+2*U+2*h+2*r
        p=(nodes+1)/(4*r)
        base=weights*p**7*np.exp(-T*p)
        bound=np.sum(base*np.exp(-b*p))/np.sum(base)
        assert 0<ratio<bound<1
        ntests+=1
    return ntests
for order in (128,256):
    print("Mezclas espectrales, orden", order, "controles",check(42,order))
# Control del factor k^4 y del umbral por creación de dos partículas.
for _ in range(100):
    p=rng.normal(size=3)
    m=rng.uniform(.1,1.)
    E=math.sqrt(p@p+m*m)
    assert abs(m*m-E*E+p@p)<1e-13
    assert abs(m*m-E*E-p@p+2*p@p)<1e-13
print("100 verificaciones del cambio entre momentos opuestos e iguales.")
# Valores exactos para la ley de mejora E^5 y Maxwell E^7.
def response(t,k):
    return Q(1,t**k)-Q(2,(t+1)**k)+Q(1,(t+2)**k)
for k in (6,8):
    for t in (10,100,1000,10**6):
        step=response(t+1,k)/response(t,k)
        double=response(2*t,k)/response(t,k)
        assert 0<step<1 and Q(1,2**(k+2))<double<1
        assert double <= Q(t+2,2*t+2)**(k+2)
        print("k =",k,"t =",t,"un paso",round(float(step),9),"doble",round(float(double),10))
    assert abs(float(double)*2**(k+2)-1)<1e-5
# Contracciones de Wick del campo libre en x=(1,0,0,0) sin el factor 1/pi².
from itertools import combinations
pairs=list(combinations(range(4),2))
delta=np.eye(4)
H=np.diag([1.5,-.5,-.5,-.5])
mat=np.array([[-H[a,c]*delta[b,d]+H[a,d]*delta[b,c]+H[b,c]*delta[a,d]-H[b,d]*delta[a,c]
               for c,d in pairs] for a,b in pairs])
assert np.array_equal(mat,np.diag([-1,-1,-1,1,1,1]))
assert .5*np.sum(mat**2)==3
# Matriz de momentos de las correcciones. Densidad beta de soporte [1,2] para el control algebraico.
def moment(i):
    return Q(2**(i+1)-1,i+1)
matrix=[[moment(i+j) for j in range(3)]+[Q(int(i==j)) for j in range(3)] for i in range(3)]
for i in range(3):
    pivot=matrix[i][i]
    assert pivot>0
    matrix[i]=[x/pivot for x in matrix[i]]
    for j in range(3):
        if i!=j:
            matrix[j]=[x-matrix[j][i]*y for x,y in zip(matrix[j],matrix[i])]
for i in range(3):
    for j in range(3):
        assert sum(moment(i+k)*matrix[k][3+j] for k in range(3))==int(i==j)
print("Signos de las seis orientaciones, factor de Wick y álgebra de tres momentos correctos.")
