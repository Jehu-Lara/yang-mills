"""Q15 · La constante de (15) y la escala.
Canal T11 con filtro de esfera (A21): peso m dm B(m)^2 (m^2+p1^2)^2/(2E) d^3p, con B(m)=2 I1(m)/m-1 y pruebas de tamano 1.
a) Maxwell libre (dos fotones, sigma(dm)=m dm): exponente efectivo de Q.
b) Escalar libre de masa mu, con todo reescalado por s: equivale a masa s*mu. C(s) = menor constante de (15) con S=T=1.
Cuadratura en malla logaritmica; sin cotas de error rigurosas."""
import numpy as np
L2 = np.log(2)
def B(m):
    x = m*m/4; s = np.zeros_like(m); t = np.ones_like(m)
    for n in range(1, 60): t = t*x/(n*(n+1)); s = s+t
    return s
def tabla(mu, J, paso=0.04, kappa=0, umbral=5):
    """log Q(1), log Q(1+2^j), j=0..J+1. mu=0: Maxwell. umbral: potencia del factor (1-4mu^2/m^2)^(umbral/2)"""
    lo = np.log(1e-3)-(J+2)*L2; hi = np.log(40.)
    u = np.arange(lo, hi, paso); p = np.exp(u)
    k = np.exp(u)                       # exceso de masa sobre el umbral
    m = 2*mu+k; w = B(m)**2*m*k         # sigma(dm)=m dm, dm=k du
    if mu > 0: w = w*(k*(4*mu+k)/m**2)**(umbral/2)
    M, P = np.meshgrid(m, p, indexing='ij'); E = np.sqrt(M*M+P*P)
    lw = np.log(w)[:, None]+3*u[None, :]-P*P+np.log((M**4+2*M*M*P*P/3+P**4/5)/(2*E))-2.5*E
    if kappa: lw = lw+2*kappa*np.log1p(-np.exp(-E))
    def lQ(t):
        z = lw-t*(E-2*mu); a = z.max(); return a+np.log(np.exp(z-a).sum())-t*2*mu+2*np.log(paso)
    return np.array([lQ(1.)]+[lQ(1.+2.**j) for j in range(J+2)])
def costes(T): return np.array([T[0]+T[j+2]-2*T[j+1] for j in range(len(T)-2)])   # r_0..r_J
def constante(r, q):
    s = 0; c = 0
    for j in range(1, len(r)):
        s += max(r[j]-q*j*L2-np.log(j+1), 0)/(j+2); c = max(c, s/np.log(j+2))
    return c, s
if __name__ == '__main__':
    print('a) Maxwell libre. (r_{j+1}-r_j)/log 2 debe tender al exponente p; (15) admite q')
    for kappa, q in ((0, 10), (1, 12), (2, 14)):
        r = costes(tabla(0., 24, kappa=kappa)); d = np.diff(r)/L2
        print(f'   diferencias por mitad {kappa}: q={q}  pendientes j=5,10,20: {d[5]:.4f} {d[10]:.4f} {d[20]:.4f}   suma de (15) hasta n=10, 20, 24: '+' '.join('%.2f'%constante(r[:n+1], q)[1] for n in (10, 20, 24)))
    print('   r_24 con paso 0.64, 0.32, 0.16, 0.08: '+' '.join('%.10f'%costes(tabla(0., 24, paso=h))[24] for h in (.64, .32, .16, .08)))
    print('b) Escalar libre con masa s (umbral 2s). C(s) = menor constante de (15), q=10')
    print('    s        C(s)    max exceso   suma   n donde deja de crecer')
    for e in (0, 2, 4, 8, 12, 16, 24, 32):
        s = 2.**-e; r = costes(tabla(s, e+14)); ex = np.array([max(r[j]-10*j*L2-np.log(j+1), 0) for j in range(len(r))]); ex[0] = 0
        c, tot = constante(r, 10); last = np.nonzero(ex)[0]
        print(f'  2^-{e:<3d} {c:9.4f} {ex.max():10.3f} {tot:9.3f}   {last.max() if len(last) else 0}')
