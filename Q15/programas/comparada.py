"""Q15 · La version comparada: y(t)=G(t)/G0(t), G0 = limite libre sin masa. Se busca K = sup y(2t)/y(t)^2 y el t0 donde K y(t0)<1.
Funciones de dos puntos a separacion t, sin filtro ni prueba. Peso espectral rho(m) m K1(mt)/t (particula de masa m en 4D).
Modelos: a) dos bosones libres de masa mu (operador phi^2 y tensor de espin 0 y 2);
b) gluebola + continuo: Z d(m-1) + c m^5 th(m-m1); es un juguete para ver ordenes de magnitud, no Yang-Mills."""
import numpy as np
from math import log
def k1(x):  # K1 por la integral int_0^oo exp(-x cosh u) cosh u du, trapecios (convergencia exponencial)
    u = np.linspace(0, 12, 301); x = np.asarray(x, float)[..., None]
    with np.errstate(over='ignore', under='ignore'): f = np.exp(-x*np.cosh(u))*np.cosh(u)
    f[..., 0] /= 2; r = f.sum(-1)*(u[1]-u[0]); z = x[..., 0]
    with np.errstate(divide='ignore', invalid='ignore', over='ignore'): s = (1+z*z/2*(np.log(z/2)+np.euler_gamma-.5))/z  # serie para argumento pequeno: la integral se corta en u=12
    return np.where(z < 5e-3, s, r)
def informe(nombre, y, ts):
    a = np.array([y(t) for t in ts]); b = np.array([y(2*t) for t in ts]); R = b/a**2; K = R.max(); i = R.argmax()
    ok = np.nonzero(K*a < 1)[0]; t0 = ts[ok[0]] if len(ok) else float('nan')
    # mejor cota de masa: max log(1/(K y))/t
    M = np.max(np.where(K*a < 1, -np.log(np.maximum(K*a, 1e-300))/ts, 0))
    print(f'  {nombre:34s} K={K:8.4f} (en t={ts[i]:.3f})  primer t0 con K y<1: {t0:.3f}   cota de masa {M:.3f}')
if __name__ == '__main__':
    print('control k1(1)=%.10f (tabla 0.6019072302); empalme de serie e integral en 5e-3: %.1e'%(k1(1.), k1(4.999999e-3)*4.999999e-3-k1(5.000001e-3)*5.000001e-3))
    ts = np.exp(np.arange(log(0.02), log(45), 0.08))
    print('a) campo libre de masa 1 (umbral 2), t en unidades de 1/masa')
    informe('phi^2: (tK1)^2', lambda t: (t*k1(t))**2, ts)
    m = np.exp(np.arange(log(2), log(6000), 0.02)); dm = m*0.02; dm[0] /= 2
    for nom, pot in (('peso de espin 0, orden 1/2', 1), ('peso de espin 2, orden 5/2', 5)):
        w = m**5*(1-4/m**2)**(pot/2)*dm
        G = lambda t, w=w: (w*m*k1(m*t)/t).sum()
        G0 = lambda t: 384/t**8*1.0   # int_0^oo m^6 K1(mt)/t dm = 2^5 Gamma(4) Gamma(3)/t^8 = 384/t^8
        informe(nom, lambda t, G=G: G(t)/G0(t), ts[ts > .05])
    print('b) juguete: particula de masa 1 con residuo Z y continuo desde m1')
    for m1 in (1.5, 2.):
        mm = np.exp(np.arange(log(m1), log(8000), 0.02)); d = mm*0.02; d[0] /= 2; w = mm**5*d
        for f in (.3, 1., 3.):
            Z = f*m1**6/6      # f=1: la particula lleva el peso que le falta al continuo por debajo de m1
            G = lambda t: (w*mm*k1(mm*t)/t).sum()+Z*k1(t)/t
            informe(f'm1={m1}, residuo {f} x dualidad', lambda t: G(t)/(384/t**8), ts[ts > .05])
