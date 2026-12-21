"""Auditoría local de BLOQUES y ESCALAS. No simula el continuo de Wilson."""
import numpy as np
from itertools import combinations, product
from fractions import Fraction as Q
if not __debug__:
    raise RuntimeError("Se necesitan las aserciones.")
rng=np.random.default_rng(20261220)
def norm(x):
    return np.linalg.norm(x,axis=-1,keepdims=True)
def mul(x,y):
    a,b=x[...,0:1],x[...,1:]
    c,d=y[...,0:1],y[...,1:]
    return np.concatenate([a*c-np.sum(b*d,axis=-1,keepdims=True),a*d+c*b+np.cross(b,d)],axis=-1)
def inv(q):
    return q*np.array([1.,-1.,-1.,-1.])
def identity():
    return np.array([1.,0.,0.,0.])

# Derivada de traza en SU(2) con marcos que varían, caras recorridas en ambos sentidos.
def frame(U,x):
    g=identity()
    y=[0]*4
    for j in range(4):
        for _ in range(x[j]):
            g=mul(g,U[tuple(y)+(j,)])
            y[j]+=1
    return g
def plaquette(U,x,i,j):
    x1=list(x);x1[i]+=1
    x2=list(x);x2[j]+=1
    links=(x+(i,),tuple(x1)+(j,),tuple(x2)+(i,),x+(j,))
    a,b,c,d=[U[l] for l in links]
    return mul(mul(a,b),inv(mul(d,c))),links
def transported(U,x,i,j):
    p,links=plaquette(U,x,i,j)
    g=frame(U,x)
    return mul(mul(g,p),inv(g)),links
basis=np.array([0.,0.,1.,0.])
def variation(U,e,theta):
    V=U.copy()
    q=frame(U,e[:-1])
    u=mul(mul(inv(q),basis),q)
    V[e]=mul(identity()*np.cos(theta)+u*np.sin(theta),U[e])
    return V
def checks(t):
    U=identity()+t*noise
    U/=norm(U)
    x=(1,1,1,1)
    a=[];b=[];c=[]
    for i,j in combinations(range(4),2):
        g,links=transported(U,x,i,j)
        for e,sign in zip(links,[1,1,-1,-1]):
            def value(s):
                return transported(variation(U,e,s),x,i,j)[0]
            step=1e-5
            slope=(value(step)-value(-step))/(2*step)
            a.append(abs(slope[0]+sign*g[2]))
            b.append(np.linalg.norm(slope[1:]-sign*basis[1:]))
    for i,j,k in combinations(range(4),3):
        curl=np.zeros(3)
        for d,l,m,sign in ((i,j,k,1),(j,i,k,-1),(k,i,j,1)):
            y=list(x);y[d]+=1
            curl+=sign*(transported(U,tuple(y),l,m)[0]-transported(U,x,l,m)[0])[1:]
        c.append(np.linalg.norm(curl))
    return np.array([max(a),max(b),max(c)])
noise=rng.normal(size=(3,3,3,3,4,4))
noise[...,0]=0
e1,e2=checks(.001),checks(.0005)
ratio=e1/e2
np.testing.assert_allclose(ratio,[4,2,4],rtol=.03)
print("SU(2), al dividir por dos la amplitud, razones de error en traza, variable y Bianchi:",ratio)

# Hodge en Fourier con las seis orientaciones de cara y todos los signos.
def wedge(p,k):
    old=list(combinations(range(4),k))
    new=list(combinations(range(4),k+1))
    out=np.zeros((len(new),len(old)),complex)
    for j,I in enumerate(new):
        for s,i in enumerate(I):
            out[j,old.index(I[:s]+I[s+1:])]=(-1)**s*p[i]
    return out
for _ in range(300):
    z=np.exp(1j*rng.uniform(-np.pi,np.pi,size=4))-1
    d0,d1,d2=[wedge(z,k) for k in range(3)]
    L=np.vdot(z,z).real
    P=d1@d1.conj().T/L
    assert np.linalg.norm(d2@d1)+np.linalg.norm(d1@d0)<1e-12
    assert np.linalg.norm(P@P-P)<1e-12
    assert np.linalg.norm(P+d2.conj().T@d2/L-np.eye(6))<1e-12
    assert abs(P[3,3]-(abs(z[1])**2+abs(z[2])**2)/L)<1e-12
print("300 frecuencias, d²=0, descomposición y orientación 12 verificadas.")

# Comprobación del recuento de cruces. Un eje, multiplicidad n^3, por nivel.
for n in (4,8,32,128):
    costs=[1 << ((i^(i+1)).bit_length()) for i in range(n-1)]
    assert sum(costs)==n*(n.bit_length()-1)
    assert sum(costs)*4*n**3==4*n**4*(n.bit_length()-1)
print("Conteo de aristas internas en cuatro cubos diádicos.")

# Rectángulos de Wilson en una teoría binaria de 2D sobre toro 4x5.
# Expansión en caracteres: las dos superficies aportan potencias del área y su complemento.
t=Q(3,7)
def wr(r,s):
    return (t**(r*s)+t**(20-r*s))/(1+t**20)
for r,s in product(range(1,4),range(1,5)):
    assert wr(r,s)>=wr(1,s)**r>=wr(1,1)**(r*s)
print("12 desigualdades rectangulares exactas en Z2 auxiliar.")

# Núcleo de Maxwell, soporte angular integrado para un perfil radial espacial.
# v(r)=exp(-1/(1-(r/.4)^2)) y u(t)=exp(-1/(1-(t/.4)^2)).
# Se omite la misma constante positiva en las potencias y se fija V=1 y K(2)=.1
# para probar el mecanismo del cociente. Esta escala no mide ninguna masa de Wilson.
def gaussian_profile(N):
    x,w=np.polynomial.legendre.leggauss(N)
    t=.4*x
    r=.2*(x+1)
    q=32*(x+1)
    uw=.4*w*np.exp(-1/(1-x*x))
    vw=.2*w*r*r*np.exp(-1/(1-(r/.4)**2))
    out=[]
    for j in (2,4,8,16,32,64,128,256,512):
        # p=q/j. Integración reescalada para conservar precisión.
        p=q/j
        time=np.exp(np.outer(p,t))@uw
        space=np.sinc(np.outer(p,r)/np.pi)@vw
        weights=32*w*q**9*np.exp(-q)*time**2*space**2/j**10
        if j==2:
            scale=.1/weights.sum()
        def cov(l):
            K=scale*(weights@np.exp(-l*p))
            return np.expm1(-1.5*np.log1p(-K*K/4))/8
        Y0=cov(0)-2*cov(1)+cov(2)
        Y1=cov(1)-2*cov(2)+cov(3)
        assert 0<Y1<Y0
        out.append((Y1/Y0,Y0*j**22))
    return np.array(out)
low=gaussian_profile(100)
high=gaussian_profile(180)
np.testing.assert_allclose(low,high,rtol=1e-7)
assert (np.diff(high[:,0])>0).all()
assert high[-1,0]>.95 and 1<high[-1,1]/high[-2,1]<1.1
print("Maxwell reescalado, razones Y(j+1)/Y(j) para j=2,4,...,512:")
print(high[:,0])
print("Controles auxiliares superados. No acreditan una tasa física común.")
