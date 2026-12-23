"""Control externo de la barrera de 4.5. La accion de tunel S_L = raiz(L) * int_0^pi raiz(2 dE_L(t)) dt, con dE_L la diferencia
E(F)-E(I) de PRUEBA.md cuando una sola holonomia vale exp(i t sigma3), debe tender a 12.4637/2 (van Baal y Koller 1987, con g^2 = 4/beta).
El valor con mas cifras es de SYLforge, electric.tex, Teorema 2: 12.46372455483056."""
import numpy as np
REF = 12.46372455483056 / 2
x, w = np.polynomial.legendre.leggauss(80)
# t = pi/2 (1 - cos u) quita la raiz en los extremos
u = np.pi/2*(x+1); wu = np.pi/2*w; t = np.pi/2*(1-np.cos(u)); dt = np.pi/2*np.sin(u)
def q(s): return np.arcsinh(np.sqrt(np.maximum(s, 0))/2)
def S(L):
    c = 4*np.sin(np.pi*np.arange(L)/L)**2
    B = (c[:, None]+c[None, :]).ravel()
    k = 2*np.pi*np.arange(L)/L
    b0 = q(c[:, None]+B[None, :]).sum()
    e = np.array([4*(q(4*np.sin((k+2*a/L)/2)[:, None]**2+B[None, :]).sum()-b0) for a in t])
    return np.sqrt(L)*(wu*dt*np.sqrt(2*np.maximum(e, 0))).sum()
v = {}
for L in (1, 2, 3, 4, 6, 8, 12, 16, 24, 32):
    v[L] = S(L); print(f"L={L:3d}  S_L={v[L]:.6f}  S_L-ref={v[L]-REF:+.6f}  L^2*(S_L-ref)={L*L*(v[L]-REF):.4f}")
ex = (4*v[32]-v[16])/3
print(f"extrapolado con 1/L^2: {ex:.6f}   referencia: {REF:.6f}   diferencia {abs(ex-REF):.1e}")
assert abs(ex-REF) < 2e-3 and all(v[a] > v[b] for a, b in zip(list(v)[1:], list(v)[2:]))
# comparacion con el Monte Carlo de tunel_n1.txt, n=1
mc = {4: .0845, 8: 1.92e-3, 16: 5.4e-6}
print("pendiente de -ln(energia de prueba) contra raiz(beta), n=1:", [round(-(np.log(mc[b])-np.log(mc[a]))/(b**.5-a**.5), 2) for a, b in ((4, 8), (8, 16))], "; accion S_1 =", round(v[1], 3))
print("FIN_Y22")
