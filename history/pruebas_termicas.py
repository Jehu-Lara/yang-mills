"""Pruebas adversariales de los lemas abstractos. Requiere NumPy. No usa datos de Yang-Mills."""
import numpy as np

if not __debug__:
    raise RuntimeError('Ejecutar sin -O.')

rng = np.random.default_rng(20261220)

def dc(c, r):
    return np.log1p(r)-np.log1p(r**c)/c

def defect(c,x):
    return np.log1p(x.sum())-np.log1p((x**c).sum())/c

def radius(c,d):
    a,b=0.,1.
    for _ in range(64):
        mid=(a+b)/2
        if dc(c,mid) < d:
            a=mid
        else:
            b=mid
    return b

def le(x,y):
    assert x <= y*(1+5e-11)+1e-14, (x,y)

for c, kmax, k0, K in [(2,32,38,19/16),(3,20,26,17/16)]:
    for j in range(1200):
        # Un modo, multiplicidades y distribuciones asimetricas.
        count = [1,2,4,17,64][j%5]
        x = rng.dirichlet(np.full(count,[0.1,1.,10.][j%3])) * rng.uniform(.0001,1/k0)
        d=defect(c,x)
        r=radius(c,d)
        le(x.sum(),r)
        q=1+rng.uniform(0,1/128)
        assert r*np.exp(K*(q-1)) < 1/kmax
        le(defect(c,x**q), dc(c,r**q))
        q2=rng.uniform(1,4)
        le(defect(c,x**q2), dc(c,r**q2))
        transverse=q*np.log1p(x.sum())-np.log1p((x**(c*q)).sum())/c
        le(transverse,dc(c,r*np.exp(K*(q-1))))
print("2400 espectros: radio, tiempo y alargamiento transversal verificados.")

def matrix_tests(E, A, p):
    L, t, w, margin = 32., .7, 1., .2
    B=2*w+t
    assert L > p*(B+margin)
    def P(s):
        return np.diag(np.exp(-s*E))
    def Z(s):
        return np.exp(-s*E).sum()
    prob=np.exp(-L*E)/Z(L)
    V=Z(L+1)*Z(L-1)/Z(L)**2-1
    mean=prob@E
    le(prob@((E-mean)**2),V)
    # Orientacion: fila i inicial, columna j final.
    def weights(A):
        W=np.exp(-(L-B)*E[:,None]-t*E[None,:])*abs(A.T)**2/Z(L)
        D=A.conj().T@P(t)@A
        Y=np.exp(B*E)*np.diag(D).real
        np.testing.assert_allclose(W.sum(1),prob*Y,rtol=1e-11,atol=1e-15)
        heat=P(margin/2)
        K=heat@D@heat
        M=np.trace(P(L-p*(B+margin))@np.linalg.matrix_power(K,p)).real/Z(L)
        le(prob@(Y**p),M)
        return W,M
    W,M=weights(A)
    R,M2=weights(A.conj().T)
    gap=E[None,:]-E[:,None]
    np.testing.assert_allclose(W,R.T*np.exp((L-B-t)*gap),rtol=1e-11,atol=1e-15)
    v=1.5
    C=np.trace(P(L-B-v)@A.conj().T@P(t+v)@A)/Z(L)
    np.testing.assert_allclose((W*np.exp(-v*gap)).sum(),C,rtol=1e-11,atol=1e-15)
    eps,m=.025,.085
    le(W[(gap>=eps)&(gap<m)].sum(),
       (M**(1/p)+np.exp(L*m)*M2**(1/p))*(4*max(V,0)/eps**2)**(1-1/p))

for i in range(400):
    E=np.r_[0.,rng.uniform(.005,.25,5)]
    if i%2==0:
        E[1]=0.
    A=rng.normal(size=(6,6))+1j*rng.normal(size=(6,6))
    matrix_tests(E,A,2+i%8)
print("400 matrices complejas: orientacion, Jensen, dispersion y cota termica verificadas.")

# Falso: brecha del vacio implica positividad en el toro a todo tiempo finito.
# E=0,1,1.1. A solo conecta 1 con 1.1. Se toma h=1 y m=.5.
E=np.array([0.,1.,1.1])
L=20
x=np.exp(-.1)
assert np.exp(-L)*(1-x)*(np.exp(-.5)-x)<0
# Incluso con A autoadjunta a L suficientemente grande, la transicion inversa no lo compensa.
g=lambda z:(1-z)*(np.exp(-.5)-z)
assert np.exp(-L)*g(x) + np.exp(-1.1*L)*g(1/x)<0

# Un nucleo doble, una energia 1. Se evalua V algebraicamente sin restar numeros cercanos.
for L in (20,50,100,200):
    a=np.exp(-L)
    V=4*a*(np.cosh(1)-1)/(2+a)**2
    assert .5*a < V < .6*a
    assert 2*np.log(2+a)-np.log(2+a*a) > .69

# Producto de modos binarios independientes con energias 1/j, 1 <= j <= L.
# Una observacion sobre cada conjunto finito de modos sobrevive al limite.
for L in (20,50,100,200,400,800,1600):
    E=1/np.arange(1,L+1)
    a=np.exp(-L*E)
    V=np.expm1(np.log1p(4*a*np.sinh(E/2)**2/(1+a)**2).sum())
    assert .04 < L*V < 2
print("Ejemplos superados: transiciones entre excitados, vacio doble y acumulacion en cero.")
print("Pruebas numericas reproducibles. No constituyen una demostracion universal.")
