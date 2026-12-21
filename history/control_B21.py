"""Controles finitos e independientes. Python 3 + NumPy. No estiman el espectro físico."""
from fractions import Fraction
from itertools import product,combinations
from math import log
import numpy as np
rng=np.random.default_rng(15421)

def unit(shape):
    x=rng.normal(size=shape+(4,))
    return x/np.linalg.norm(x,axis=-1,keepdims=True)
def mul(a,b):
    s=a[...,0]*b[...,0]-(a[...,1:]*b[...,1:]).sum(axis=-1)
    v=a[...,0,None]*b[...,1:]+b[...,0,None]*a[...,1:]+np.cross(a[...,1:],b[...,1:])
    return np.concatenate([s[...,None],v],axis=-1)
def adj(a):return a*np.array([1.,-1.,-1.,-1.])
def face(U,i,j):
    a=mul(U[i],np.roll(U[j],-1,axis=i))
    b=mul(U[j],np.roll(U[i],-1,axis=j))
    return mul(a,adj(b))
def action(U):return sum(np.sum(1-face(U,i,j)[...,0]) for i,j in combinations(range(4),2))

for L in (3,4,6):
    sh=(L,)*4
    G=unit((4,))
    U=np.zeros((4,)+sh+(4,))
    U[...,0]=1.
    for i in range(4):
        sel=[slice(None)]*4
        sel[i]=-1
        U[i][tuple(sel)]=G[i]
    W=sum(np.sum((mul(G[i],G[j])-mul(G[j],G[i]))**2) for i,j in combinations(range(4),2))
    assert abs(action(U)-L**2*W/2)<1e-9
    # Simetría del centro, sin seleccionar sector.
    U=unit((4,)+sh)
    V=action(U)
    def loop(U):
        q=np.array([1.,0.,0.,0.])
        for u in U[1,0,:,0,0]:q=mul(q,u)
        return q[0]
    p=loop(U)
    U[1,:,0,:,:]*=-1
    assert abs(loop(U)+p)<1e-13 and abs(action(U)-V)<1e-9
    # Cambios de marcos locales y acción.
    h=unit(sh)
    U2=np.stack([mul(mul(h,U[i]),adj(np.roll(h,-1,axis=i))) for i in range(4)])
    assert abs(action(U2)-V)<1e-9 and abs(loop(U2)-loop(U))<1e-12
    print('L',L,'acción de referencia, centro y calibre correctos')

# La hoja de signos de (B4) está cerrada y tiene emparejamiento impar con cada plano 12.
for L in (3,4,5):
    def sign(x,i,j):return -1 if {i,j}=={1,2} and x[1]==x[2]==0 else 1
    for x in product(range(L), repeat=4):
        for dirs in combinations(range(4),3):
            prod=1
            for i in dirs:
                j,k=sorted(set(dirs)-{i})
                y=list(x)
                y[i]=(y[i]+1)%L
                prod*=sign(x,j,k)*sign(y,j,k)
            assert prod==1
    for u,v in product(range(L),repeat=2):
        assert np.prod([sign((u,i,j,v),1,2) for i,j in product(range(L),repeat=2)])==-1
    # Verificación del conteo de índices mediante contracción de deltas de Haar.
    corners=[(i,j,k) for i,j in product(range(L),repeat=2) for k in range(4)]
    labels={v:v for v in corners}
    def join(v,w):
        a,b=labels[v],labels[w]
        for u in corners:
            if labels[u]==a: labels[u]=b
    for i,j in product(range(L),repeat=2):
        x,y=(i+1)%L,(j+1)%L
        join((i,j,1),(x,j,0)); join((i,j,2),(x,j,3))
        join((i,j,3),(i,y,0)); join((i,j,2),(i,y,1))
    assert len(set(labels.values()))==L*L
    plane=Fraction(2**len(set(labels.values())),2**(3*L*L))
    print('L',L,'coeficiente de la derivada torcida',-2*L**4*plane)

# Identidad variacional para 100 pares de respuestas a fronteras.
for _ in range(100):
    p=rng.dirichlet(np.ones(10))
    q=np.array([rng.dirichlet(np.ones(21)) for i in range(10)])
    F,G=rng.normal(size=(2,10,21))
    u,v=(q*F).sum(1),(q*G).sum(1)
    A,B,C=p@u**2,p@v**2,p@(u*v)
    R=C*C/(A*B)
    ext=(p[:,None]*p[None,:]*(np.outer(u,v)-np.outer(v,u))**2).sum()
    assert abs(ext/(2*A*B)-(1-R))<2e-14
    D=G-C/A*F
    ctrl=(q*D).sum(1)[:,None]-D
    assert np.max(np.abs((ctrl*q).sum(1)))<2e-14
    assert abs((p[:,None]*q*(D+ctrl)**2).sum()/B-(1-R))<2e-14
print('100 controles de frontera y réplica correctos')

# Modelo de umbral exacto, masa trasladada eliminada antes de evaluar.
for k in (0,3,4,6):
    power=3+2*k
    def r(j):
        h=lambda n:power*np.logaddexp(0,n*log(2))
        return 2*h(j)-h(j+1)
    def cost(n):
        j=np.arange(1,n+1)
        return (np.maximum(r(j)-10*j*log(2)-np.log(j+1),0)/(j+2)).sum()
    c=cost(100000)/100000
    assert abs(c-max(power-10,0)*log(2))<.012
    print('orden',k,'coste/n a 100000 escalas, q=10',round(c,6))
