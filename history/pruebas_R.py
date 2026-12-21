"""Experimentos de falsación sobre los modelos de comparación, sin extrapolar Wilson."""
import numpy as np
import math

# Modelos de los dos sentidos de transferencia y de las masas acumuladas.
for ell in [10,100,1000]:
    x=0.82
    R=((x**2+x**-2)/2)**2-1
    assert R>0
    print("par térmico",ell,"l²R",round(ell**2*R,4))
for j in range(2,8):
    s=2.**np.arange(1,j+5)
    m=np.exp(-s)
    u=2.**j
    t=3*u/(math.exp(-u)-math.exp(-2*u))
    y=t*m
    logp=-3*s-y
    p=np.exp(logp-logp.max())
    p/=p.sum()
    var=p@((y-p@y)**2)
    print("dos umbrales",j,"probabilidad del par",round(p[j-1:j+1].sum(),7),"varianza",round(var,5))
    assert var>.24*(3*u)**2

# Integración de la distribución de movimiento sobre una malla logarítmica de masas.
v=np.linspace(1e-6,60,30001)
vals=[]
for x in np.r_[0.,np.geomspace(1e-6,1e6,121)]:
    wt=np.exp(-v)*v**2.5*(v+2*x)**2.5*(v+x)**2
    wt/=wt.sum()
    mean=wt@v
    var=wt@((v-mean)**2)
    vals.append((x,x+mean,var))
    assert var<=8+1e-9
x,y,var=np.array(vals).T
assert np.all(np.diff(y)>=-1e-10) and np.all(np.diff(y)<=np.diff(x)+1e-10)
print("122 leyes condicionales, varianzas mínima y máxima",var.min(),var.max())
print("Las comprobaciones numéricas no establecen la cota de masa en Wilson.")

# Control de los dos polinomios de la ley de masa.
rng=np.random.default_rng(317)
for i in range(1000):
    m=rng.gamma(1.5,scale=2.,size=12)
    weights=rng.dirichlet(np.full(12,0.8))
    U,U2,U3,U4=[weights@(m**(2*j)) for j in range(1,5)]
    v=weights@((m-weights@m)**2)
    b2=U*(1-U**2/U2)
    b4=U/8*(-19+35*U2/U**2-21*U3/U**3+5*U4/U**4)
    assert min(b2,b4)+1e-10*U>=v
print("1000 medidas positivas con B2 y B4")
for a in [.5,1.,2.,3.5,5.]:
    t=1e4
    def m(j):
        return math.fsum(math.comb(j,k)*math.prod(a+i for i in range(k))/t**k for k in range(j+1))
    u=m(2)
    c2=t*t*u*(1-u*u/m(4))
    c4=t*t*u/8*(-19+35*m(4)/u**2-21*m(6)/u**3+5*m(8)/u**4)
    print("borde más gamma",a,"t²B2",round(c2,5),"t²B4",round(c4,5))
    assert abs(c4-a)<0.001 and abs(c2-4*a)<0.01
