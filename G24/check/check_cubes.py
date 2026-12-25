"""Finite checks for the monotonicity used in the proof of Theorem 4 (D = 3).

Random models with one positive definite weight on all bonds, q = 2, on boxes
up to 3 x 3 x 4, by the transfer matrix. Also the last example.
Not a proof and not a test of the limit. Needs numpy.
"""
import itertools
from collections import Counter
from math import comb
import numpy as np

rng = np.random.default_rng(7)


def spectrum(w, a, b):
    sites = list(itertools.product(range(a), range(b)))
    ix = {s: i for i, s in enumerate(sites)}
    x = np.array(list(itertools.product((0, 1), repeat=a * b)))
    v = np.ones(len(x))
    for i, j in sites:
        for r in (((i + 1) % a, j), (i, (j + 1) % b)):
            v = v * w[x[:, ix[i, j]], x[:, ix[r]]]
    k = np.array([[1.0]])
    for _ in sites:
        k = np.kron(k, w)
    s = np.sqrt(v)
    return np.linalg.eigvalsh(s[:, None] * k * s)[::-1]


sym = ratio = slab = control = cases = 0
for _ in range(12):
    c = rng.uniform(0.1, 0.8)
    h = np.exp(rng.normal(0, 0.4))
    w = np.array([[1, c * np.sqrt(h)], [c * np.sqrt(h), h]])
    lam = {(a, b): spectrum(w, a, b) for a in (1, 2, 3) for b in (1, 2, 3)}
    lz = lambda t, a, b: np.log(np.sum(lam[a, b] ** t))
    for a, b in lam:
        for t in (1, 2, 3):
            cases += 1
            # the same box read in another direction
            sym += abs(lz(t, a, b) - lz(a, t, b)) > 1e-9
            # log Z(x)/x_i is nonincreasing, hence psi(x)/x_i and E(A)/a_i are
            ratio += lz(t + 1, a, b) / (t + 1) > lz(t, a, b) / t + 1e-12
            top = np.log(lam[a, b][0])
            # psi - x_i E(A) is nonincreasing
            slab += lz(t + 1, a, b) - (t + 1) * top > lz(t, a, b) - t * top + 1e-12
            # control: with half of the slope the statement is false
            control += lz(t + 1, a, b) - (t + 1) * top / 2 > lz(t, a, b) - t * top / 2 + 1e-12
print("symmetry of Z, violations", sym, "of", cases)
print("log Z / x_i nonincreasing, violations", ratio, "of", cases)
print("psi - x_i E nonincreasing, violations", slab, "of", cases)
print("altered version (half slope) fails in", control, "of", cases)
# Last example: exact spectrum of the symmetric array, integers only
bad = arrays = 0
for Q in (2, 3):
    for L in range(1, 9):
        for b in range(1, 9):
            c = Counter()
            for k in range(b + 1):
                c[Q**k] += comb(b, k) * Q ** (L * (b - k))
            for k in range(L + 1):
                c[Q**k] += comb(L, k) * Q ** (b * (L - k))
            c[Q**L + Q**b] += 1
            c[Q**L] -= 1
            c[Q**b] -= 1
            c[1] -= Q ** (L * b)
            ev = sorted((x for x, mult in c.items() if mult), reverse=True)
            good = min(c.values()) >= 0 and c[ev[0]] == 1 and ev[0] >= Q * ev[1]
            for t in range(1, 7):
                z = ((Q**t + Q**L) ** b + (Q**t + Q**b) ** L + (Q**L + Q**b) ** t
                     - Q ** (t * L) - Q ** (t * b) - Q ** (L * b))
                good = good and sum(mult * x**t for x, mult in c.items()) == z
            arrays += 1
            bad += not good
print("array of the last example: positivity, gap and traces, violations", bad, "of", arrays)


def layers(ok1, ok2, n, L, b):
    """Allowed configurations of an L x b layer (periodic)."""
    out, cur = [], []

    def rec(k):
        if k == L * b:
            out.append(tuple(cur))
            return
        x, y = divmod(k, b)
        for a in range(n):
            cur.append(a)
            if ((x == 0 or ok1[cur[k - b]][a]) and (y == 0 or ok2[cur[k - 1]][a])
                    and (x < L - 1 or ok1[a][cur[y]]) and (y < b - 1 or ok2[a][cur[x * b]])):
                rec(k + 1)
            cur.pop()
    rec(0)
    return np.array(out)


wrong = boxes = 0
for Q, box in ((2, (1, 2, 3)), (2, (2, 2, 2)), (2, (3, 2, 2)), (2, (2, 2, 3)),
               (2, (3, 2, 3)), (2, (4, 2, 3)), (2, (3, 3, 3)), (3, (2, 2, 2)), (3, (3, 2, 2))):
    t, L, b = box
    st = [(j, c) for j in range(3) for c in range(Q)]
    W = [np.array([[(r[0] != i and s[0] != i) or r == s for r in st] for s in st]) for i in range(3)]
    lay = layers(W[1], W[2], len(st), L, b)
    T = np.ones((len(lay), len(lay)), dtype=bool)
    for k in range(L * b):
        T &= W[0][lay[:, k][:, None], lay[:, k][None, :]]
    count = np.trace(np.linalg.matrix_power(T.astype(np.int64), t))
    z = ((Q**t + Q**L) ** b + (Q**t + Q**b) ** L + (Q**L + Q**b) ** t
         - Q ** (t * L) - Q ** (t * b) - Q ** (L * b))
    boxes += 1
    wrong += int(count) != z
print("lattice model of the last example, counted configurations, violations", wrong, "of", boxes)
ok = sym == ratio == slab == bad == wrong == 0 and control > 0
print("ALL CHECKS PASSED" if ok else "SOME CHECK FAILED")
raise SystemExit(0 if ok else 1)
