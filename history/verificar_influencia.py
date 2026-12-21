"""Experimento local SU(2) para INFLUENCIA.md. No estima la brecha."""
import numpy as np
from math import sqrt, atan, pi
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError('Ejecutar sin -O.')

# 1/9 < 1/sqrt(72) < 1/8. Cota elemental pi < 22/7.
assert Q(2)*Q(7,22)*(Q(1,9)-Q(1,8)**3/3)>Q(1,18)
t=1/sqrt(72)
p3=2/pi*(atan(t)+t/(1+t*t))
print(f"p1={2*atan(t)/pi:.9f}, p3={p3:.9f}, 18 p3={18*p3:.9f}")
rng=np.random.default_rng(20261220)

# Simulacion de dos remuestreos de f en entorno plano, e y los otros enlaces identidad.
# La plaqueta comun se orienta de forma que P=producto escalar de e y f.
# En S3 con densidad exp(k*x0), y=k(1-x0) tiene densidad proporcional a
# y^(1/2) exp(-y) sqrt(1-y/(2k)), 0<y<2k. Rechazo con Gamma(3/2).
def draw(k):
    n=len(k)
    y=np.zeros(n)
    todo=np.arange(n)
    while todo.size:
        u=rng.gamma(1.5,size=todo.size)
        accept=rng.random(todo.size)**2<1-u/(2*k[todo])
        y[todo[accept]]=u[accept]
        todo=todo[~accept]
    u=rng.normal(size=(n,3))
    u/=np.linalg.norm(u,axis=1)[:,None]
    q=y/k
    return np.column_stack([1-q,u*np.sqrt(q*(2-q))[:,None]])

def norm(x):
    return np.linalg.norm(x,axis=1)

def log_part(k,count):
    # log Z(k) salvo constante independiente de k. z^2=k(1-x0).
    # Se trunca la integral a z<=8. Todos los k de esta prueba superan 32.
    assert k.min()>32
    x,w=np.polynomial.legendre.leggauss(count)
    z=4*(x+1)
    wt=4*w*z*z*np.exp(-z*z)
    out=np.empty_like(k)
    for i in range(0,len(k),4096):
        s=slice(i,i+4096)
        out[s]=np.log(np.sqrt(1-z[None,:]**2/(2*k[s,None]))@wt)
    return k-1.5*np.log(k)+out

n=100000
identity=np.array([1.,0.,0.,0.])
for beta in (10.,100.,1000.):
    h=beta*(5*identity+draw(np.full(n,6*beta)))
    hp=beta*(5*identity+draw(np.full(n,6*beta)))
    k,kp=norm(h),norm(hp)
    # Reflexion ortogonal que lleva la primera direccion al polo h/k.
    axis=h/k[:,None]+identity
    axis/=norm(axis)[:,None]
    x=draw(k)
    x=2*np.sum(x*axis,axis=1)[:,None]*axis-x
    np.testing.assert_allclose(norm(x),1.,rtol=1e-12)
    z=log_part(k,48)
    np.testing.assert_allclose(z[:256],log_part(k[:256],80),rtol=0,atol=2e-10)
    log_ratio=np.sum(x*(hp-h),axis=1)+z-log_part(kp,48)
    # Bajo la primera ley, E (1-dP'/dP)_+ = TV(P,P').
    obs=-np.expm1(np.minimum(log_ratio,0))
    se=obs.std(ddof=1)/sqrt(n)
    print(f"Entorno plano SU(2), beta={beta:g}, TV media={obs.mean():.7f}, error estandar={se:.7f}")
    assert obs.mean()>1/18
assert abs(obs.mean()-p3)<6*se
print("Simulacion local de control. Exterior fijo, sin muestreo del toro completo.")
