"""Y22: control numerico independiente de Lean, con el grupo SU(2) de verdad.
Red de Wilson 4D, peso exp(beta * suma de (1/2) tr U_p), caja espacial n^3 y tiempo nt. Bano termico (Creutz).
Mide, para el lazo recto h = (1/2) tr(Omega) de lado n:
  E[h]    debe ser 0 (simetria de centro)
  E[h^2]  el teorema `lazo_grande` dice >= 1/4 si n es par
  C = E[(h_t - h_{t+1})^2] / (2 E[h^2]),  cota superior de 1 - r por Dirichlet (con nt grande)
Uso: python montecarlo_su2.py n nt barridos semilla beta1 beta2 ...
"""
import sys, numpy as np
n, nt, bar, sem = map(int, sys.argv[1:5]); betas = list(map(float, sys.argv[5:]))
rng = np.random.default_rng(sem)
L = (nt, n, n, n)
def mul(a, b):  # cuaterniones, ultimo eje 4
    a0, a1, a2, a3 = np.moveaxis(a, -1, 0); b0, b1, b2, b3 = np.moveaxis(b, -1, 0)
    return np.stack([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0], -1)
C = np.array([1, -1, -1, -1.]); inv = lambda a: a*C
sh = lambda a, m, k=1: np.roll(a, -k, axis=m)
idx = np.indices(L)
def grapas(U, m):
    S = 0
    for k in range(4):
        if k == m: continue
        S = S + mul(mul(sh(U[k], m), inv(sh(U[m], k))), inv(U[k]))
        d = sh(U[k], k, -1)
        S = S + mul(mul(inv(sh(sh(U[k], m), k, -1)), inv(sh(U[m], k, -1))), d)
    return S
def bano(k, beta):  # a0 con densidad sqrt(1-a0^2) exp(beta k a0)
    x = beta*k; a0 = np.empty_like(x); falta = np.ones(x.shape, bool)
    while falta.any():
        xf = x[falta]; u = rng.random(xf.shape)
        a = 1 + np.log(u + (1-u)*np.exp(-2*xf))/xf
        ok = rng.random(xf.shape)**2 < 1 - a*a
        ii = np.flatnonzero(falta); a0.flat[ii[ok]] = a[ok]; falta.flat[ii[ok]] = False
    v = rng.normal(size=x.shape+(3,)); v /= np.linalg.norm(v, axis=-1, keepdims=True)
    return np.concatenate([a0[..., None], np.sqrt(np.maximum(0, 1-a0*a0))[..., None]*v], -1)
# con lado impar el tablero de dos colores choca en el borde: se usan clases por coordenadas
def clases():
    c = np.zeros(L, int)
    for ax, l in enumerate(L):
        e = idx[ax] % 2
        if l % 2: e = np.where(idx[ax] == l-1, 2, e)
        c = c*3 + e
    par = all(l % 2 == 0 for l in L)
    return (idx.sum(0) % 2) if par else c
cl = clases(); cols = [cl == v for v in np.unique(cl)]
def barrido(U, beta):
    for m in range(4):
        for M in cols:
            S = grapas(U, m)[M]; k = np.linalg.norm(S, axis=-1)
            U[m][M] = mul(bano(k, beta), inv(S/k[:, None]))
def lazo(U, m):
    P = U[m]
    for k in range(1, n): P = mul(P, sh(U[m], m, k))
    return np.take(P[..., 0], 0, axis=m)  # (nt, n, n)
def plaq(U):  # control positivo: en 4D, SU(2), el valor publicado a beta=2.3 es 0.602 y a 2.5 es 0.652
    return np.mean([mul(mul(U[a], sh(U[b], a)), inv(mul(U[b], sh(U[a], b))))[..., 0].mean() for a in range(4) for b in range(a)])
print(f"n={n} nt={nt} barridos={bar} semilla={sem}")
for beta in betas:
    U = np.zeros((4,)+L+(4,)); U[..., 0] = 1
    A = []; B = []; D = []; Q = []
    for b in range(bar):
        barrido(U, beta)
        if b % 5 == 0:  # simetria de centro, para que las copias se mezclen a beta grande
            for m in range(4):
                if rng.random() < .5: U[m][tuple(slice(None) if a != m else 0 for a in range(4))] *= -1
        if b >= bar//5:
            Q.append(plaq(U))
            for m in (1, 2, 3):
                h = lazo(U, m); A.append(h.mean()); B.append((h*h).mean()); D.append(((h-np.roll(h, -1, 0))**2).mean())
    B = np.array(B); q = B[:len(B)//30*30].reshape(30, -1).mean(1); e = q.std(ddof=1)/30**.5
    print(f"beta={beta:6.2f}  plaqueta={np.mean(Q):.4f}  E[h]={np.mean(A):+.3f}  E[h^2]={B.mean():.4f} +- {e:.4f}  ({(B.mean()-.25)/e:+.1f} sigmas sobre 1/4)  cota de 1-r: {np.mean(D)/2/B.mean():.4f}", flush=True)
