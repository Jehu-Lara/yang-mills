"""Y22. Constantes del teorema de promedios (PRUEBA.md, seccion 3).
1) mu(beta)^(1/N) >= v(rho) * (e^b/c(b)) * exp(-10 b rho^2), con v el volumen de Haar de |u-1|<=rho y c(b)=2 I1(b)/b.
   Se optimiza rho y se comprueba -log <= 6 para todo b >= 1.
2) media de la distancia al cuadrado entre dos rectas paralelas, <= 0.375 n^2.
3) la cota final frente a 5/(n b) cuando b >= 18 n^4."""
import numpy as np
from scipy.special import ive
def c0(b):
    r=np.linspace(1e-3,1.9,20001)/np.sqrt(b); r=r[r<2]; th=2*np.arcsin(r/2)
    v=(th-.5*np.sin(2*th))/np.pi
    v=np.where(th<.02,2*th**3/(3*np.pi)*(1-th**2/5),v)
    return -np.max(np.log(v)-np.log(2*ive(1,b)/b)-10*b*r*r)
B=np.concatenate([np.linspace(1,20,200),np.geomspace(20,1e7,200)])
C=np.array([c0(b) for b in B]); print('max de -log mu / N para beta>=1: %.4f (en beta=%.3g); limite %.4f'%(C.max(),B[C.argmax()],C[-1])); assert C.max()<=6
q=0
for n in range(1,41):
    d=np.minimum(np.arange(n),n-np.arange(n)); D=((d[:,None]+d[None,:])**2).mean()/n**2; q=max(q,D)
    if n<=6: print('lado',n,'E d^2/n^2 = %.4f'%D)
print('maximo hasta lado 40: %.4f'%q); assert q<=.375+1e-12
m=0
for n in range(1,41):
    for b in 18*n**4*np.geomspace(1,1e6,60):
        c=np.expm1(n*np.log1p(4/b))/(8*n*n)/(.25-2.25*n**4/b); m=max(m,c*n*b)
print('n*beta*cota <= %.4f (debe ser <= 5)'%m); assert m<=5
print('FIN_Y22')
