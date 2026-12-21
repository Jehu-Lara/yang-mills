"""Ensayos reproducibles. No se generan campos de Wilson ni se estima su brecha."""
from math import log, exp, pi, factorial
import numpy as np

c=log(4/3)
b=log(27/16)/2
x,w=np.polynomial.legendre.leggauss(100)
def integ(f,l,r):
    return (r-l)*float(w @ f((r+l)/2+x*(r-l)/2))/2

def F(g,T,R,j=1):
    return integ(lambda u:(g(np.exp(u)/2)+g(1.5*np.exp(u))-2*g(np.exp(u)))*np.exp((1-j)*u),log(T),log(R))

def J(g,T):
    return .5*integ(lambda s:g(s)/s**2,T/2,T)-1.5*integ(lambda s:g(s)/s**2,T,1.5*T)
def B(g,T):
    return -integ(lambda s:g(s)/s,T/2,T)+integ(lambda s:g(s)/s,T,1.5*T)
def beta(g,t):
    return g(t)-2*g(t/2)
rng=np.random.default_rng(210012)
err=0
for i in range(80):
    E=np.sort(rng.uniform(.02,2,11))
    p=rng.dirichlet(np.ones(11))
    def g(t):
        return -E[0]*t+np.log(np.exp(-np.asarray(t)[...,None]*(E-E[0])) @ p)
    T,R=1.,31.
    err=max(err,abs(F(g,T,R,2)-J(g,T)+J(g,R)),abs(F(g,T,R)-B(g,R)+B(g,T)))
    for t in (1.,5.,30.):
        assert beta(g,t)-1e-12<=B(g,t)/c<=2*g(1.5*t)-3*g(t)+1e-12
        assert B(g,t)/c<=beta(g,3*t)+1e-12
        assert F(g,t,3*t)>=-1e-12
        tail=sum(2**(-j)*beta(g,t*2**j) for j in range(1,37))
        assert abs(-g(t)-t*E[0]-tail)<1e-8
assert err<2e-10
print('80 mezclas, dos identidades de ventanas, error máximo',err)
print('240 pruebas de cuerdas y telescopio diádico correctas')
for q in (7,10,14):
    a=1e-6
    r=q+2
    g=lambda t:np.logaddexp(r*log(a),-r*np.log1p(t))
    R=a**(-2)
    f=sum(F(g,R**(j/20),R**((j+1)/20)) for j in range(20))/(c*log(R))
    assert f < q and f<=log(1+a**(-r))/log(R)+1e-10
    print('q',q,'promedio final/c aprox.',round(f,4),'límite tardío/c tras retirar a',r)
for a in (1e-2,1e-4,1e-6,1e-8):
    g=lambda t:np.logaddexp(-t,log(a)-a*t)
    print('a',a,'cola a R=2 dividida por b', round(J(g,2)/b-a,7))
assert abs(J(g,2)/b-a-1)<1e-5
rad=integ(lambda x:np.sin(x)**2*np.cos(x)**3,0,pi/2)
assert abs(rad-2/15)<1e-13
print('Integral radial',rad)
# Caminata de salida en una bola 4D. Paso 1/n. Interiores en una caja con halo.
def salida(n):
    side=2*n+3
    shape=(side,)*4
    z=np.ogrid[tuple(slice(-n-1,n+2) for _ in range(4))]
    r2=sum(v*v for v in z)
    mask=r2<n*n
    m=np.zeros(shape)
    m[(n+1,)*4]=1.
    occ=np.zeros(shape)
    out=np.zeros(shape)
    for j in range(4000):
        occ+=m
        u=sum(np.roll(m,l,axis=d) for d in range(4) for l in (-1,1))/8
        m=u*mask
        out+=u-m
        if m.sum()<1e-14:
            break
    assert abs(out.sum()-1)<1e-12
    assert abs((out*r2).sum()-occ.sum())<1e-9
    assert n*n-1e-8<=occ.sum()<=(n+1)**2+1e-8
    for p in (0.,.6,1.):
        E=1.
        f=np.exp(-E*z[0]/n)*np.cos(p*z[1]/n)
        lam=(np.cosh(E/n)-1-(1-np.cos(p/n)))/4
        assert abs((out*f).sum()-1-lam*(occ*f).sum())<1e-11
        if p==.6:
            s=sum(((E*E-p*p)/4)**i/(factorial(i)*factorial(i+1)) for i in range(1,18))
            print('Paso 1/'+str(n),'multiplicador',round((out*f).sum()-1,8),'continuo',round(s,8))
    E=n*np.arccosh(2-np.cos(.7/n))
    f=np.exp(-E*z[0]/n)*np.cos(.7*z[1]/n)
    assert abs((out*f).sum()-1)<1e-11
for n in (2,4,6):
    salida(n)
print('Cancelación armónica discreta y masa de ocupación correctas')
