"""Q15 · Estimacion de K = sup y(2t)/y(t)^2 y de t0 en Yang-Mills SU(3), con datos de red publicados. NO es una cota.
Q(t) = <T11(0) T11(t e0)>, unidades r0 (~0.5 fm). Datos: H. B. Meyer, arXiv:0808.3151:
 M_S=3.958(47), M_T=5.878(77), <0|theta|S>=s=11.6(1.1), <0|(theta11-theta22)/2|T>=t=7.1(1.4), Lambda_MSbar=0.60(5).
Particula de masa m: |<0|T11|p>|^2 sumado en polarizaciones = Z (1+p1^2/m^2)^2, con Z_S=s^2/9 (conservacion: f(p_mu p_nu-g m^2)) y Z_T=(4/3)t^2.
Continuo: espin 2 libre, rho(m^2)=kappa m^4 dm^2 desde un umbral m1, con factor perturbativo opcional 1-(20/9)u(m) (Schroder y otros, arXiv:1109.6548).
Es un modelo de tres piezas: faltan estados excitados y la forma real del continuo."""
import numpy as np, itertools
DA = 8
def wick():
    """coeficiente de <T11(0)T11(x)> x^8 en Maxwell, por Wick, x en el eje 0"""
    x = np.array([1., 0, 0, 0]); d = np.eye(4)
    # <F_mn(x) F_rs(0)> = -(d_m d_r D) g_ns + ... con D = 1/(4 pi^2 x^2)
    H = (8*np.outer(x, x)-2*d)/(4*np.pi**2)      # segunda derivada de 1/(4 pi^2 x^2) en |x|=1
    G = np.zeros((4,)*4)
    for m, n, r, s in itertools.product(range(4), repeat=4):
        G[m, n, r, s] = -(H[m, r]*d[n, s]-H[n, r]*d[m, s]-H[m, s]*d[n, r]+H[n, s]*d[m, r])
    # T11 = F_1a F_1a - (1/4) F_ab F_ab = sum c[mn,rs]; Wick: 2 A_{mn,rs} A_{pq,kl} G G
    A = np.zeros((4,)*4)
    for a in range(4): A[1, a, 1, a] += 1
    for a, b in itertools.product(range(4), repeat=2): A[a, b, a, b] -= .25
    return 2*np.einsum('mnrs,pqkl,mnpq,rskl->', A, A, G, G)
def malla(paso): u = np.arange(np.log(1e-3), np.log(400.), paso); return np.exp(u), np.exp(u)*paso
p, dp = malla(0.03)
def J(m, t):
    """int d^3p/((2pi)^3 2E) (1+p1^2/m^2)^2 e^{-Et}, m vector"""
    m = np.atleast_1d(m)[:, None]; E = np.sqrt(m*m+p*p)
    return (4*np.pi*p**2*dp/((2*np.pi)**3*2*E)*(1+2*p**2/(3*m*m)+p**4/(5*m**4))*np.exp(-E*t)).sum(1)
def senal(t, m1, s=11.6, tt=7.1, MS=3.958, MT=5.878, pert=False, lam=.60, exc=0):
    m = m1*np.exp(np.arange(0, np.log(400/m1/min(t, 1)), 0.03)); w = 2*m*m*0.03*m**4; w[0] /= 2   # dm^2 m^4
    if pert: w = w*(1-20/9*3/(22*np.log(m/lam)))
    ex = exc*((9.75**2*2*6.84)/9*J(6.84, t)[0]+4/3*11.04**2*2*8.19*J(8.19, t)[0]) if exc else 0   # Meyer, tabla 2, beta=6.408; el autor avisa de que pueden mezclar varios estados
    return kappa*(w*J(m, t)).sum()+ex+s*s/9*J(MS, t)[0]+4/3*tt*tt*J(MT, t)[0]
C0 = wick()*DA
_m = np.exp(np.arange(np.log(1e-2), np.log(300.), 0.03)); kappa = C0/((2*_m**2*0.03*_m**4*J(_m, 1.)).sum())
if __name__ == '__main__':
    print('Wick: <T11 T11> t^8 = %.8f por foton; 3/pi^4 (C_T=4/pi^4) = %.8f' % (C0/DA, 3/np.pi**4))
    print('control libre con umbral 0.05: y(0.3)=%.6f' % ((senal(.3, .05, 0, 0))*.3**8/C0))
    mdual = ((4/3*7.1**2)*3/kappa)**(1/6)      # kappa int_0^{m1^2} x^2 dx = Z_T
    print('kappa=%.5f  umbral por dualidad del tensor: m1=%.2f/r0;  2 M_S=%.2f/r0' % (kappa, mdual, 2*3.958))
    ts = np.exp(np.arange(np.log(.05), np.log(8.), .06))
    print('  m1     s     t   pert exc |   K     en t | t0 con K y=1   y(t0) | mejor cota de masa con t<=1, y con t<=0.5 | y(0.5) y(1)')
    casos = [(mdual, 11.6, 7.1, False, 0), (mdual, 11.6, 7.1, True, 0), (7.916, 11.6, 7.1, False, 0), (7.916, 11.6, 7.1, True, 0), (7.916, 12.7, 8.5, True, 0),
             (7.916, 10.5, 5.7, True, 0), (6.5, 11.6, 7.1, True, 0), (10., 11.6, 7.1, True, 0), (9., 11.6, 7.1, True, .25), (10., 11.6, 7.1, True, .5), (12., 11.6, 7.1, True, 1)]
    for m1, s, tt, pe, ex in casos:
        y = lambda t: senal(t, m1, s, tt, pert=pe, exc=ex)*t**8/C0
        a = np.array([y(t) for t in ts]); b = np.array([y(2*t) for t in ts]); R = b/a**2; i = R.argmax(); K = R[i]
        j = np.nonzero(K*a < 1)[0]; j = j[0] if len(j) else None; M = np.where(K*a < 1, -np.log(K*a)/ts, 0)
        fin = ' ninguno' if j is None else '%6.2f       %.3f' % (ts[j], a[j])
        print('%5.2f  %5.1f  %4.1f  %5s %4.2f | %5.2f  %5.2f | %s |   %.2f   %.2f  (real %.2f) | %.3f  %.3f' % (m1, s, tt, pe, ex, K, ts[i], fin, M[ts <= 1].max(), M[ts <= .5].max(), 3.958, y(.5), y(1.)))
