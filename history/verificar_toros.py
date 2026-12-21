"""Cotas racionales para TOROS.md. Python 3 sin paquetes adicionales."""
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError('Ejecutar sin -O.')

def exp_bounds(x):
    """Suma positiva de Taylor y resto dominado por serie geometrica."""
    assert 0 <= x < 40
    n = 64
    lo = sum(x**j/factorial(j) for j in range(n+1))
    hi = lo + (x**(n+1)/factorial(n+1))/(1-x/Q(n+2))
    return lo, hi

def ratio(c, r):
    return (1+r)**c / (1+r**c)

for c, inv_rstar, ustar_upper, K, C, k, floor_D, k2, rise in [
    (2, 32, Q(7,2), Q(19,16), Q('3.60'), 38, Q('0.05'), 76, Q('0.013')),
    (3, 20, Q(3), Q(17,16), Q('3.22'), 26, Q('0.11'), 50, Q('0.029')),
]:
    rstar = Q(1,inv_rstar)
    assert exp_bounds(ustar_upper)[0] > inv_rstar
    assert exp_bounds(Q(1,c-1))[1] < inv_rstar
    Kupper = (1 + rstar**(c-1)*ustar_upper)/(1/(1+rstar)-rstar**(c-1))
    assert Kupper < K
    assert 3*K*Q(129,128) < C
    assert exp_bounds(C+Q('0.03'))[1] < k
    assert exp_bounds(C-3*K/128)[0] > inv_rstar
    assert ratio(c,Q(1,k)) > exp_bounds(floor_D)[1]
    # La semilla de la trayectoria a acoplamiento variable.
    r = Q(1,k2)
    assert exp_bounds(C+Q('0.69'))[1] < k2
    r_doubled_upper = exp_bounds(C)[1]*r*r
    assert ratio(c,r) > ratio(c,r_doubled_upper)*exp_bounds(rise)[1]
    # Ejemplo incondicional: Wilson, beta <= 1/20.
    s = 1024
    R = s//2 - 4
    bound = 48*c**4*s**4*Q(1,20)*Q(9,10)**R*10
    assert 2*bound < Q(1,10**7)
    assert exp_bounds(2*bound)[1] < ratio(c, r)
    print(f'c={c} K<{float(K):.6f}, C={float(C):.2f}, D admisible={float(floor_D):.3f}')
    print(f'  subida admisible={float(rise):.3f}, cota Dobrushin={float(bound):.8g}')
# En la franja del primer cruce, x entre exp(-0.69/128)/50 y 1/50.
z = Q(1,50)
gamma = Q('0.69')
minimum = z*(1-gamma/128)
loss = 3*gamma*minimum*(1/(1+z)-z**2)
assert loss > Q('0.039')
assert Q('0.039')/486 == Q(13,162000)
print(f"Constante del cruce: {float(loss):.9f} > 0.039")
print("Todas las comparaciones anteriores son racionales. No prueban la hipotesis a beta grande.")
