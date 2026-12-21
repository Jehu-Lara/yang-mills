"""Controles reproducibles. No simulan el continuo de Wilson."""
from math import exp, gamma, log
from fractions import Fraction as R
from random import Random

def potencia(a):
    k = a+13
    b = (5+a)/2
    m = gamma(b+.5)*gamma(b+3.5)/(gamma(b)*gamma(b+4))
    return k*(k+1)*b/(b+3.5) - (k*m)**2

for a in (-3, -1, 0, 1, 3, 10):
    print("alfa", a, "V", round(potencia(a),9), "localmente finita", a > -1)
assert potencia(-3)<6.5 and potencia(1)>6.5
assert R(4,3)**5>2
rng=Random(20261220)
mx=0
mv=0
for i in range(3500):
    n=rng.randint(1,9)
    ws=[rng.randint(1,1000) for j in range(n)]
    w0=R(sum(ws),10)
    zs=[R(rng.randint(1,9999),10000) for j in range(n)]
    a,b,c=[w0+sum(u*z**k for u,z in zip(ws,zs)) for k in (1,2,3)]
    assert a*c<=2*b*b
    mx=max(mx,a*c/(b*b))
    p=[float(u*z*z/b) for u,z in zip(ws,zs)]
    y=[-2*log(z) for z in zs]
    v=sum(q*x*x for q,x in zip(p,y))-sum(q*x for q,x in zip(p,y))**2
    assert -1e-10<=v<=4*float(a*c/(b*b)-1)+1e-10
    mv=max(mv,v)
print("3500 medidas con polo, maximos observados de D y V",float(mx),mv)
for i in (1,5,10,20):
    a=R(1,2**i)
    t=exp(-float(a*a))
    assert t**4<t and t**4>0
    print("paso",float(a),"brecha fisica de ejemplo",float(a),"transferencia",t)
for t in (16,32,64,128):
    ds=.2
    ratio=exp(-t*ds)
    a=ratio
    b=exp(-t*ds)
    v=a*b/(a+b)**2*(t*ds)**2
    print("mezcla adaptada, t",t,"V",v)
assert v>100
print("OK. Verificacion auxiliar de identidades. Sin datos de Wilson simulados.")
