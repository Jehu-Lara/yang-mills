"""Verificación de signos y constantes de DIAGONAL.md. No prueba positividad diagonal."""
import numpy as np
if not __debug__:
    raise RuntimeError("Se necesitan las aserciones.")
p=np.linspace(0,np.pi,1001)[1:]
g=2*np.arcsinh(np.sin(p/2))
def alpha(E):
    z=np.exp(-E+1j*p)
    return np.angle((1+np.sqrt(z))/(1-np.sqrt(z)))
assert np.max(abs(alpha(g)-np.pi/4))<1e-12
assert np.all(alpha(.9*g)>np.pi/4)
assert np.all(alpha(1.1*g)<np.pi/4)
s=25.
assert np.all(np.sinh(s*alpha(.9*g))**2>np.cosh(np.pi*s/2))
print("1000 momentos: borde libre y detección de energías un 10% inferiores.")
for L in (4,6,8,16,32):
    for x in range(L):
        y=(L//2-x)%L
        assert ((-y)%L,(-x)%L)==((x+L//2)%L,(y+L//2)%L)
        assert ((-y)%L,(-x)%L)!=(x,y)
print("La segunda pared se desplaza en los cinco toros pares.")
