"""Revisión auxiliar. NumPy y biblioteca estándar. No es un Monte Carlo de Wilson."""
from decimal import Decimal as Dec, getcontext
from fractions import Fraction as Q
import itertools
import math
import numpy as np

getcontext().prec = 65

def bessel(n, b):
    term = (b/2)**n/Dec(math.factorial(n))
    acc = term
    for k in range(1,2000):
        term *= (b/2)**2 / (k*(k+n))
        acc += term
        if term < acc*Dec('1e-60'):
            return acc
    raise ArithmeticError('serie')

def coeff(B):
    b = Dec(B)
    i = bessel(1,b)
    r, u = bessel(2,b)/i, bessel(3,b)/i
    f = lambda x: (1+x)/(1-x)
    q = (f(r**2)/4+3*f(r**2*u)/4-f(r**4))/8
    assert 1>r>u>0 and q>0 and (1+3*u)/4>r**2
    return float(r),float(u),float(q)

for b in ['0.000001','0.001','0.01','0.1','1','4','10','50','200','500']:
    r,u,q=coeff(b)
    print('B',b,'r %.9g u %.9g b(B) %.9g 16b/r² %.10g'%(r,u,q,16*q/r**2))
    if float(b)<1e-4:
        assert abs(16*q/r**2-1)<1e-10

# La geometría se genera por bordes de caras, con índices duplicados para centros.
axes=np.eye(3,dtype=int)
origin=np.zeros(3,dtype=int)
def edges(i,x):
    j,k=[a for a in range(3) if a!=i]
    return {(j,tuple(x)),(j,tuple(x+axes[k])),(k,tuple(x)),(k,tuple(x+axes[j]))}
def cubes(i,x):
    return {tuple(x),tuple(x-axes[i])}
def center(i,x):
    return 2*x+1-axes[i]

pairs=[]
for i in range(3):
    for j in range(3):
        for X in itertools.product(range(-1,2),repeat=3):
            x=np.array(X)
            if i==j and not x.any():
                continue
            a=len(edges(i,origin)&edges(j,x))
            c=len(cubes(i,origin)&cubes(j,x))
            if a or c:
                pairs.append((i,j,(center(j,x)-center(i,origin))/2,a,c))
assert len(pairs)==42

def symbols(k):
    c=np.cos(k/2)
    off=4*(np.outer(c,c)-np.diag(c**2))
    return off+2*np.diag(np.cos(k).sum()-np.cos(k)),off+2*np.diag(np.cos(k))
rng=np.random.default_rng(71)
for k in rng.uniform(-np.pi,np.pi,(200,3)):
    A,C=symbols(k)
    direct=np.zeros((2,3,3),complex)
    for i,j,x,a,c in pairs:
        direct[:,i,j]+=np.exp(1j*k@x)*np.array([a,c])
    assert np.max(abs(direct-np.array([A,C])))<1e-12
    # Forma a orden u^4 en la diagonal, con el escalar independiente de k retirado.
    p2=4*np.sum(np.sin(k/2)**2)
    h=2*np.cos(k/2)
    assert np.max(abs(A+C-((6-p2)*np.eye(3)+2*(np.outer(h,h)-np.diag(h**2)))))<1e-12
print("200 símbolos desde incidencias, grados y término de dispersión isotrópico verificados")

# Integral del cubo por índices de color en 24 esquinas de caras.
vertices={}
links={}
for i in range(3):
    for side in range(2):
        face=(i,side)
        for j,x in edges(i,side*axes[i]):
            links.setdefault((j,x),[]).append(face)
            for y in (x,tuple(np.array(x)+axes[j])):
                vertices[face,y]=(face,y)
def find(z):
    while z!=vertices[z]:
        z=vertices[z]
    return z
for (j,x),(a,b) in links.items():
    for y in (x,tuple(np.array(x)+axes[j])):
        vertices[find((a,y))]=find((b,y))
v=len({find(z) for z in vertices})
assert len(links)==12 and v==8 and Q(2**v,2**(len(links)+4))==Q(1,256)
print("Cubo SU(2), índices libres",v,"integral 1/16, peso con las cuatro caras restantes 1/256")

for theta in [0,.1,.5,.9,1]:
    def loss(k):
        a,c=symbols(k)
        return 10+2*theta-np.linalg.eigvalsh(theta*a+(1-theta)*c)[-1]
    z=1e-3
    curvature=loss(np.array([z,0,0]))/z**2
    assert abs(curvature-(1+theta/3))<2e-6
    print("Peso de A",theta,"curvatura cuadrática %.7g"%curvature)
    for L in [8,12,16]:
        g=np.arange(-L//2,L//2)*(2*np.pi/L)
        k=np.stack(np.meshgrid(g,g,g,indexing='ij'),axis=-1)
        c=np.cos(k/2)
        m=4*c[...,None,:]*c[...,:,None]
        for i in range(3):
            diag=2*np.cos(k[...,i])
            m[...,i,i]=theta*(2*np.cos(k).sum(-1)-diag)+(1-theta)*diag
        eig,U=np.linalg.eigh(m)
        de=10+2*theta-eig
        assert np.count_nonzero(de<1e-10)==1 and de.min()>-1e-10
        weight=abs(U.sum(axis=-2))**2/(3*L**3)
        assert abs(weight.sum()-1)<1e-12
        de=np.maximum(de,0)
        for t in [0,1,2,8,64,1024,65536]:
            w=np.exp(-t*de)
            F=(weight*w).sum()
            F2=(weight*w*w).sum()
            assert F-1e-10<=F*F/F2<=1+1e-10
            assert F*(1+t)**1.5>1e-4
print("105 integraciones discretas de la banda principal, sin restos de órdenes altos")

# Prueba del fallo del solapamiento por supresión del borde, modelo gamma.
for p in [3.5,5,15]:
    n=60
    t=2.**n
    ratio=((1+2*t)/(1+t)**2)**p
    relative=ratio*(n+1)*t**12
    print("p =",p,"cociente relativo a P+ en n=60",relative)
    assert (relative<1)==(p>12)
print("Los controles numéricos no verifican convergencia analítica ni el ajuste físico.")

# Dos paredes, potencias positivas incluyendo cocientes térmicos mayores que uno.
for m in range(1,41):
    X=np.exp(rng.uniform(-.4,.1,10))
    weights=rng.uniform(.1,1.,10)
    def J(k):
        return (weights*X**k).sum()
    lhs=np.log(J(0)*J(4*m)/J(2*m)**2)
    rhs=0.
    for l in range(1,2*m):
        c=J(2*l)/J(2*l-2)
        residual=(weights*(X**(l+1)-c*X**(l-1))**2).sum()
        rhs+=min(l,2*m-l)*np.log1p(J(2*l-2)*residual/J(2*l)**2)
    assert abs(lhs-rhs)<1e-10
print("40 sumas triangulares de señales positivas, incluida vuelta térmica")

# Cota (16) en un conjunto finito de entornos y leyes de un enlace de SU(2).
# Cuadratura radial de Haar tras elegir un eje común para los entornos.
x=np.cos(np.pi*np.arange(1,257)/257)
haar=2/257*(1-x*x)
for b,D in [(0.3,4),(1.2,9),(2.,14)]:
    eps=math.exp(2*b)*b**(D+1)/math.factorial(D+1)
    assert eps<1
    R=rng.uniform(-1,1,32)
    V=b*np.outer(R,x)
    law=np.exp(V)
    Z=law@haar
    approx=np.ones_like(V)
    for j in range(D,0,-1):
        approx=1+approx*V/j
    assert abs(approx/law-1).max()<=eps
    law/=Z[:,None]
    approx/=Z[:,None]
    for test in range(50):
        h=rng.normal(size=32)
        h-=h.mean()
        N=h@law/32
        ND=h@approx/32
        p=law.mean(0)
        pd=approx.mean(0)
        residual=math.sqrt(haar@((N-ND)**2/p))
        assert residual<=eps*np.linalg.norm(h)/math.sqrt(32)+1e-14
        assert math.sqrt(haar@(N**2/p))<=math.sqrt((1+eps)*(haar@(ND**2/pd)))+residual+1e-13
print("150 pruebas de truncación local ponderada con medida radial SU(2)")
