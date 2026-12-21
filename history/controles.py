"""Controles de la nota. Python 3, sin red ni dependencias. Ejecutar sin -O."""
from fractions import Fraction as F
from math import exp, log

if not __debug__:
    raise RuntimeError("Los controles necesitan assert. Ejecuta sin -O.")

# z = exp(-hE/4), x = z**4, u = j*h/4, q = exp(-mh) = 1/2.
q, eps = F(1, 2), F(1, 10**12)
heavy, light = F(1, 2), F(15, 16)
assert heavy**4 < q < light**4 < 1

def matrix(spectrum):
    def entry(i, j):
        return sum(weight * z**(i+j) * (1-z**4) * (q-z**4)
                   for z, weight in spectrum)
    return [[entry(i, j) for j in (1, 3)] for i in (1, 3)]

def form(M, c):
    return sum(c[i]*M[i][j]*c[j] for i in range(2) for j in range(2))

def det(M):
    return M[0][0]*M[1][1] - M[0][1]*M[1][0]

ok = matrix([(heavy, 1), (F(3, 4), 1)])
assert ok[0][0] > 0 and det(ok) > 0
bad = [(heavy, 1-eps), (light, eps)]
M = matrix(bad)
assert M == matrix(bad + [(F(1), 10**9)])
assert M[0][0] > 0 and M[1][1] > 0 and det(M) < 0
# La combinación z^3 - heavy^2*z elimina exactamente el modo pesado.
v = (-heavy**2, 1)
assert form(M, v) == eps*light**2*(light**2-heavy**2)**2*(1-light**4)*(q-light**4) < 0
print("Dos diagonales positivas, determinante negativo. Forma exacta =", form(M,v))

# Mezcla finita de fases con pesos positivos. La componente ligera no se oculta.
assert matrix([(F(1), 1)]) == [[0, 0], [0, 0]]
assert form(matrix([(light, 1)]), v) < 0
assert form(matrix([(heavy, 1)]), v) == 0

# Contraejemplo a la inferencia desde (10.34)-(10.35), no al mapa de Wilson.
for power in (2, 4, 8, 16, 32):
    g = F(1, 10**power)
    K, beta, c3 = 2*g**2, F(1), F(1)
    R = c3*g*K
    assert R <= g**5 + c3*g*K + c3*K**2
    assert g - beta*g**3 + R > g
    assert 0 <= F(1, 2)*K + g**2  # K' = 0
print("El resto permitido puede invertir el signo del paso cúbico.")

# D.40 sin margen estricto. Cada transferencia diag(1,1-delta) tiene brecha.
initial = F(1, 2)
for k in range(40):
    delta = initial/2**k
    defect = delta/2
    assert initial/2**(k+1) == delta-defect
# D.49 con tau=1. log(1+u) >= u/(1+u) para u>0, por integración.
x, defect = F(1, 2), F(1, 10)
u = defect/x
assert u/(1+u) > defect
assert -log(float(x+defect)) < -log(float(x))-float(defect)
print("D.49 falla. Masa final %.8f, mínimo alegado %.8f" %
      (-log(float(x+defect)), -log(float(x))-float(defect)))

# Controles numéricos del expediente.
t = log(float((1-eps)/eps))/0.99
assert abs(t-27.91)<0.005
assert abs((1-float(eps))*exp(-t)/(float(eps)*exp(-0.01*t))-1)<1e-12
print("Cruce de los dos exponentes a t = %.8f" % t)
print("Controles algebraicos y numéricos superados. Sin simulación de Yang–Mills.")
