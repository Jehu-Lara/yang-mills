"""Controles de FRONTERAS y COCIENTE. Python 3.12 + NumPy. Sin Monte Carlo."""
from fractions import Fraction as Q
from collections import Counter
from itertools import product, combinations
from math import factorial, log, exp, acosh, cosh, log1p
import numpy as np

if not __debug__:
    raise RuntimeError("Ejecutar sin -O.")

# Incidencia real de las caras de un toro 4^4, con tiempos medios en medias unidades.
edges = {i: set() for i in range(4)}
def shift(x,i):
    return tuple((a+(j==i))%4 for j,a in enumerate(x))
for x in product(range(4), repeat=4):
    for i,j in combinations(range(4),2):
        pl = {(x,i),(x,j),(shift(x,i),j),(shift(x,j),i)}
        for v in range(4):
            edge=((0,0,0,0),v)
            if edge in pl:
                edges[v].update(pl-{edge})
for v,ns in edges.items():
    counts=Counter((j==0, (2*x[0]+(j==0)-(v==0)+4)%8-4) for x,j in ns)
    expected = ({(True,0):6,(False,1):6,(False,-1):6} if v==0 else
                {(True,1):2,(True,-1):2,(False,0):12,(False,2):1,(False,-2):1})
    assert counts==expected and len(ns)==18

for p in [Q(1,20), Q(1,100), Q(1,19), Q(999,18000)]:
    z=(1-18*p+48*p*p)/(2*p+12*p*p)
    assert z>1 and (1-6*p)*(1-p*(12+2*z))==48*p*p*(1+z)/2
    if p==Q(1,20):
        x=Q('1.1176')
        # cosh(x) es menor que la suma parcial mas el resto geometrico.
        upper=sum(x**(2*i)/factorial(2*i) for i in range(12))
        upper+=x**24/factorial(24)/(1-x*x/(25*26))
        assert upper<z==Q(22,13)
        print(f"Wilson 4D: 18 vecinos por enlace. arcosh(22/13)={acosh(z):.10f} > 1.1176.")

# Comprobacion algebraica de la identidad condicional en una red auxiliar 2D Z2.
# Cada entrada de T integra exactamente los enlaces temporales (suma finita).
# Peso 3 para +1 y 1 para -1, beta=log(3)/2. Se cancelan constantes comunes.
states=np.array(list(product([-1,1],repeat=4)),dtype=object)
T=np.zeros((16,16),dtype=object)
for temporal in states:
    T+=3**((4+(states*temporal*np.roll(temporal,-1))@states.T)//2)
assert np.all(T==T.T) and T.min()>0
def P(n):
    return np.linalg.matrix_power(T,n)
W=np.diag(np.prod(states,axis=1))
H,h=12,2
Z=np.trace(P(2*H))
def C(n):
    return Q(np.trace(P(2*H-n)@W@P(n)@W),Z)
def Y(n):
    return C(n)-2*C(n+h)+C(n+2*h)
for r in range(1,H-h):
    # La marginal de los extremos es proporcional a P(H)[i,j]^2.
    numerator=P(r)@W@P(H-r)-P(r+h)@W@P(H-r-h)
    conditional=np.vectorize(Q,otypes=[object])(numerator,P(H))
    X=(P(H)**2*conditional**2).sum()/Z
    assert X==Y(2*r)>0 and isinstance(X,Q)
print("Z2 2D auxiliar: 9 identidades de frontera por suma de enlaces temporales.")

# Cocientes en mezclas de frecuencias positivas, nulas y negativas.
rng=np.random.default_rng(106)
for trial in range(500):
    omega=np.r_[0., rng.uniform(-1,1,23)]
    weights=rng.random(len(omega))*np.exp(18*np.minimum(omega,0))
    y=np.exp(-np.outer(np.arange(17),omega))@(weights*np.expm1(-.4*omega)**2)
    assert np.min(y)>0
    assert np.min(np.diff(y[1:]/y[:-1])) >= -1e-12
print("500 espectros de diferencias: cocientes no decrecientes.")

# Una brecha uniforme no basta para controlar las dos pruebas globales.
for d in [16,64,256,1024,4096]:
    E=d*log1p(2/(d-1))
    assert 2<E<2+1/d**2
    L=8
    r=exp(-L*E)
    logV=(L*d)**3*log1p(2*r*(cosh(E)-1)/(1+r)**2)
    D3=(3*d)**3*(3*log1p(exp(-E))-log1p(exp(-3*E)))
    assert logV/d**3>0.00030 and D3/d**3>10
    print(f"Anillos: d={d}, E={E:.8f}, log(1+V)={logV:.5g}, D3(d)={D3:.5g}")
print("Pruebas superadas. No se comprueba la hipotesis de acoplamiento debil.")
