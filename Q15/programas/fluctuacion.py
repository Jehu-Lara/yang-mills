"""Q15 · Criterio de media contra varianza. g(t)=t*E(t), C(t)=t^2*Var_t(E), energias pesadas con e^{-tE}dnu.
Si g(t0) > sup_{u>=t0} C(u), la brecha es al menos (g(t0)-sup C)/t0. NO es una cota para Yang-Mills: usa el modelo de su3.py.
Controles exactos: Maxwell da g=C=8; una masa escalar libre; mezcla de dos masas (C crece como log(1/w)^2/4)."""
import numpy as np, su3
p, dp = su3.p, su3.dp
def mom(m, t):
    m = np.atleast_1d(m)[:, None]; E = np.sqrt(m*m+p*p)
    b = 4*np.pi*p**2*dp/((2*np.pi)**3*2*E)*(1+2*p**2/(3*m*m)+p**4/(5*m**4))*np.exp(-E*t)
    return np.array([b.sum(1), (b*E).sum(1), (b*E*E).sum(1)])
def gC(M, t): e = M[1]/M[0]; return t*e, t*t*(M[2]/M[0]-e*e)
def modelo(t, m1, pert, exc=0, s=11.6, tt=7.1):
    m = m1*np.exp(np.arange(0, np.log(400/m1/min(t, 1)), 0.03)); w = 2*m*m*0.03*m**4; w[0] /= 2
    if pert: w = w*(1-20/9*3/(22*np.log(m/.6)))
    M = su3.kappa*(mom(m, t)*w).sum(1)+s*s/9*mom(3.958, t)[:, 0]+4/3*tt*tt*mom(5.878, t)[:, 0]
    if exc: M = M+exc*((9.75**2*2*6.84)/9*mom(6.84, t)[:, 0]+4/3*11.04**2*2*8.19*mom(8.19, t)[:, 0])
    return gC(M, t)
if __name__ == '__main__':
    m = np.exp(np.arange(np.log(1e-2), np.log(300.), .03)); M = (mom(m, 1.)*(2*m*m*.03*m**4)).sum(1)
    print('Maxwell: g=%.5f C=%.5f (exacto 8 y 8)' % gC(M, 1.))
    for w in (1e-2, 1e-4, 1e-8):
        ts = np.linspace(.01, 60, 60000); a = w*np.exp(-ts); b = np.exp(-2*ts); q = a/(a+b); C = ts**2*q*(1-q)
        print('dos niveles, peso %.0e: sup C=%.2f; log(1/w)^2/4=%.2f' % (w, C.max(), np.log(w)**2/4))
    ts = np.exp(np.arange(np.log(.03), np.log(6.), .06))
    print('  m1  pert  exc | sup C  en t | t0 minimo  | mejor cota con t<=0.5, 1 y 2 (masa real 3.96) | C(6)')
    for m1, pe, ex in ((5.57, False, 0), (5.57, True, 0), (6.5, True, 0), (7.916, False, 0), (7.916, True, 0), (10., True, 0), (9., True, .25), (10., True, .5), (12., True, 1)):
        g, C = np.array([modelo(t, m1, pe, ex) for t in ts]).T; S = np.maximum.accumulate(C[::-1])[::-1]
        L = np.where(g > S, (g-S)/ts, 0); j = np.nonzero(L > 0)[0]
        print('%5.2f %5s %4.2f | %5.2f %5.2f | %6.2f     |  %.2f  %.2f  %.2f | %.2f' % (m1, pe, ex, C.max(), ts[C.argmax()], ts[j[0]] if len(j) else np.nan, L[ts <= .5].max(), L[ts <= 1].max(), L[ts <= 2].max(), C[-1]))
