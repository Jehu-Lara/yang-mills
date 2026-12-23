"""Q15 · Las propiedades generales de un campo no acotan K.
Campo libre generalizado phi = sqrt(w) phi_m + sqrt(1-w) phi_L, operador :phi^2:. y(t) = [w f(mt) + (1-w) f(Lt)]^2, f(x) = x K1(x).
Cumple los axiomas, tiene brecha 2m fija y y(0+)=1, y K crece hacia 1/w^2 al separar las masas.
Segundo ejemplo: masas repartidas uniformemente en [1,2]; hay brecha y K = infinito."""
import numpy as np
from comparada import k1
f = lambda x: x*k1(x)
if __name__ == '__main__':
    ts = np.exp(np.arange(np.log(1e-4), np.log(30), 0.05))
    print('una masa: max y(2t)/y(t)^2 = %.6f (debe ser <= 1)' % max((f(2*t)/f(t)**2)**2 for t in ts))
    for w in (.5, .2):
        for L in (10., 1e2, 1e4, 1e6):
            y = lambda t: (w*f(t)+(1-w)*f(L*t))**2
            t2 = np.exp(np.arange(np.log(1e-2/L), np.log(30), 0.05)); print('  w=%.1f  L/m=%.0e  K=%.4f   limite 1/w^2=%.2f' % (w, L, max(y(2*t)/y(t)**2 for t in t2), 1/w**2))
    m = np.linspace(1, 2, 2001); W = np.ones(2001); W[0] = W[-1] = .5; W /= W.sum()
    y = lambda t: ((W*f(m*t)).sum())**2
    print('masas uniformes en [1,2]: y(2t)/y(t)^2 en t=5,10,20,40,80: ' + ' '.join('%.3f' % (y(2*t)/y(t)**2) for t in (5., 10., 20., 40., 80.)))
