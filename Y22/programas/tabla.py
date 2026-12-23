"""Y22: desde que beta las cotas de Lean excluyen un hueco de razon r en la caja de lado n (aritmetica de doble precision)."""
from math import log, sqrt
eps = lambda b: (25 + 24*log(2*sqrt(7*b) + 3))/b
par = lambda n, r, b: 1 - r > 4*n*n*eps(b)                      # contradice cota_par
gen = lambda n, r, b: (1 - r)*(1 - n**4*eps(b)) > 6*n*n*eps(b)  # contradice cota_explicita
def b0(f, n, r):
    a, c = 1., 1e30
    for _ in range(300):
        m = sqrt(a*c); a, c = (a, m) if f(n, r, m) else (m, c)
    return c
print("r = 0.885 (la razon de F21)"); print("  n   beta0 lado par   beta0 general   formula cruda (caja_fija)")
for n in (2, 4, 8, 16, 32): print(f"{n:3d}   {b0(par,n,.885):.3e}        {b0(gen,n,.885):.3e}       {(400*(6*n*n+n**4)/.115)**2:.2e}")
print("\nlado minimo que pide cota_par con r = 0.885"); 
for b in (1e3, 1e4, 1e5, 1e6, 1e8, 1e10): print(f"beta={b:.0e}  n >= {sqrt(.115/4/eps(b)):.2f}")
