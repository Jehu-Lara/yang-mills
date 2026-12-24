"""Finite checks for "A uniform transfer-matrix gap and the finite-size excess".

Exact diagonalization in double precision on small rings, for random strictly
positive and positive definite bond matrices w, k. This tests finite identities
and inequalities only. It does not test any limit, nor Theorems 3 and 4, and it
is not a proof. Needs Python 3 and numpy. Run: python check.py
"""
import itertools
import numpy as np

rng = np.random.default_rng(24122026)
TOL = 1e-9
results = []


def report(name, bad, cases, control=False):
    ok = (bad > 0) if control else (bad == 0)
    results.append(ok)
    what = "altered version fails in" if control else "violations"
    print(f"[{'ok' if ok else 'PROBLEM'}] {name}: {what} {bad} of {cases}")


def kron(ms):
    out = np.array([[1.0]])
    for m in ms:
        out = np.kron(out, m)
    return out


def power(a, p):
    e, u = np.linalg.eigh(a)
    return (u * e**p) @ u.T


def weight(q):
    """Random symmetric matrix, positive entries, positive definite."""
    while True:
        a = np.exp(rng.normal(0, rng.uniform(0.2, 1.2), (q, q)))
        a = (a + a.T) / 2 + np.eye(q) * rng.uniform(0, 1.5) * a.max()
        if np.linalg.eigvalsh(a)[0] > 0.03 * a.max():
            return a / a.max() * rng.uniform(0.5, 2)


def configs(q, L):
    return np.array(list(itertools.product(range(q), repeat=L)))


def vdiag(w, q, L):
    x = configs(q, L)
    v = np.ones(len(x))
    for i in range(L):
        v = v * w[x[:, i], x[:, (i + 1) % L]]
    return v


def transfer(w, k, q, L):
    r = kron([power(k, 0.5)] * L)
    return (r * vdiag(w, q, L)) @ r


def top(w, k, q, L):
    e, u = np.linalg.eigh(transfer(w, k, q, L))
    return e[::-1], u[:, -1]


def sigma(w, k, q, L, n):
    """Cut matrix for n rows, from the definition (bond L--1 opened)."""
    e, om = top(w, k, q, L)
    x = configs(q, L)
    v = vdiag(w, q, L)
    wh = power(w, 0.5)
    r = kron([power(k, 0.5)] * L)
    ops = {}
    for a in range(q):
        for b in range(q):
            f = wh[x[:, -1], a] * wh[b, x[:, 0]] / w[x[:, -1], x[:, 0]]
            ops[a, b] = (r * (v * f)) @ r / e[0]
    # value of the insertion |a><b| is Tr(sigma |a><b|) = sigma[b, a]
    vec = {((), ()): om}
    for _ in range(n):
        vec = {(A + (a,), B + (b,)): ops[a, b].T @ z
               for (A, B), z in vec.items() for a in range(q) for b in range(q)}
    ix = {c: i for i, c in enumerate(itertools.product(range(q), repeat=n))}
    s = np.zeros((q**n, q**n))
    for (A, B), z in vec.items():
        s[ix[B], ix[A]] = z @ om
    return s


def column(w, k, q, n):
    x = configs(q, n)
    d = np.ones(len(x))
    for i in range(n - 1):
        d = d * k[x[:, i], x[:, i + 1]]
    r = kron([power(w, 0.5)] * n)
    return (r * d) @ r


def cut_checks():
    cases = [(2, L, n) for L in (3, 4) for n in (1, 2, 3) for _ in range(8)]
    cases += [(3, 3, n) for n in (1, 2) for _ in range(6)]
    pos = pur = gap = rem = var = nogap = small = 0
    nvar = 0
    for q, L, n in cases:
        w, k = weight(q), weight(q)
        s = sigma(w, k, q, L, n)
        ev = np.linalg.eigvalsh((s + s.T) / 2)
        pos += abs(np.trace(s) - 1) > TOL or np.abs(s - s.T).max() > TOL or ev[0] < -TOL
        l1, om = top(w, k, q, L)
        l2, om2 = top(w, k, q, 2 * L)
        prod = np.kron(om, om)
        t = transfer(w, k, q, 2 * L)
        z = prod
        for _ in range(n):
            z = t @ z / l1[0] ** 2
        p = np.sum(s * s.T)
        pur += abs(prod @ z - p) > TOL * max(1, p)
        # purity <= e^{-n(2E(L)-E(2L))} (o^2 + e^{-mn}), with the true gap of 2L
        pref = (l2[0] / l1[0] ** 2) ** n
        o2 = (prod @ om2) ** 2
        gap += p > pref * (o2 + (l2[1] / l2[0]) ** n) + TOL
        nogap += p > pref * o2 + TOL
        # Lemma on Tr sigma S^{-1}
        S = column(w, k, q, n)
        C = q * k.max() ** 2 * w.max() ** 2 / w.min()
        lhs = np.trace(s @ np.linalg.inv(S))
        ratio = (top(w, k, q, L - 1)[0][0] / l1[0]) ** (n + 1) if L > 3 else None
        if ratio is None:
            # ring of two sites: both bonds join the same pair of sites
            ratio = (top(w, k, q, 2)[0][0] / l1[0]) ** (n + 1)
        rem += lhs > C * ratio * (1 + TOL)
        small += lhs > ratio
        # variational inequality before the limit B -> infinity, B = 1
        es, us = np.linalg.eigh(S)
        ent = -np.sum(ev[ev > 1e-15] * np.log(ev[ev > 1e-15]))
        mean = np.sum((us.T @ s @ us).diagonal() * np.log(es))
        for ell in (1, 2, 5):
            nvar += 1
            var += ent + ell * mean > np.log(np.sum(es**ell)) + TOL
    N = len(cases)
    report("cut matrix is a density matrix", pos, N)
    report("identity for the purity of one cut", pur, N)
    report("purity bound with the gap term", gap, N)
    report("purity bound without the gap term", nogap, N, control=True)
    report("removing one column, constant C", rem, N)
    report("removing one column, C replaced by 1", small, N, control=True)
    report("Gibbs variational inequality", var, nvar)


def sum_rule():
    bad = close = ineq = n = 0
    for _ in range(12):
        L, q = 6, 2
        w, k = weight(q), weight(q)
        e, om = top(w, k, q, L)
        T = transfer(w, k, q, L) / e[0]
        Ti = np.linalg.inv(T)
        m = np.log(e[0] / e[1])
        for sign in (1, -1):
            c = rng.normal(size=(2, 2))
            c = c + sign * c.T
            at = lambda i: np.kron(np.kron(np.eye(2**i), c), np.eye(2 ** (L - 1 - i)))
            b, far, near = at(0), at(3), at(1)
            M = Ti - T
            size = np.linalg.norm(b @ om) * np.linalg.norm(M @ far @ om)
            n += 1
            bad += abs((b @ om) @ M @ (far @ om)) > 1e-7 * size
            close += abs((b @ om) @ M @ (near @ om)) > 1e-7 * size
            tot = (b + far) @ om
            tot = tot - (tot @ om) * om
            rhs = 2 * np.linalg.norm(c, 2) * np.linalg.norm(Ti @ b @ T, 2)
            ineq += tot @ tot > rhs / (2 * np.sinh(m)) * (1 + TOL)
    report("sum rule: cross terms vanish for separated supports", bad, n)
    report("sum rule: cross terms for neighbouring sites", close, n, control=True)
    report("sum rule: final inequality", ineq, n)


def brute(weights, states, box):
    """Partition function of a periodic box by enumeration, two directions."""
    a, b = box
    total = 0.0
    row = list(itertools.product(range(states), repeat=b))
    V = np.array([np.prod([weights[1][r[i], r[(i + 1) % b]] for i in range(b)]) for r in row])
    H = np.array([[np.prod([weights[0][r[i], s[i]] for i in range(b)]) for s in row] for r in row])
    total = np.trace(np.linalg.matrix_power(V[:, None] * H, a))
    return total


def examples():
    # Example 1: type and colour, weights 0 and 1
    st = list(itertools.product((0, 1), (0, 1)))
    W = [np.array([[float(s[0] == r[0] and (s[0] == i or s[1] == r[1])) for r in st] for s in st])
         for i in (0, 1)]
    bad = sum(abs(brute(W, 4, (a, b)) - (2**a + 2**b)) > 1e-6 for a in (2, 3, 4) for b in (2, 3, 4))
    report("example with zero weights: Z = 2^t + 2^L", bad, 9)
    # Example 2: product of chains
    bad = n = 0
    for Q, x in ((1, 0.5), (2, 0.3)):
        d = Q + 1
        u = np.full((d, d), 1 / d) + x * (np.eye(d) - 1 / d)
        J = np.ones((d, d))
        for a in (2, 3):
            for b in (2, 3):
                n += 1
                z = brute([np.kron(J, u), np.kron(u, J)], d * d, (a, b))
                f = (1 + Q * x**b) ** a * (1 + Q * x**a) ** b
                bad += abs(z / f - 1) > 1e-9
    report("example with product chains", bad, n)
    # Example 3: D = 3, Q = 2. For fixed types the count is Q^(number of
    # classes of sites joined by equal-colour bonds), one factor per colour.
    bad = n = 0
    for box in itertools.product((2, 3), repeat=3):
        sites = list(itertools.product(*map(range, box)))
        z = 0
        for j in range(3):
            tot = 1
            for p in range(3):
                if p == j:
                    continue
                par = {s: s for s in sites}

                def root(s):
                    while par[s] != s:
                        s = par[s]
                    return s
                for s in sites:
                    for i in range(3):
                        if i in (j, p):
                            continue
                        r = tuple((c + (d == i)) % box[d] for d, c in enumerate(s))
                        par[root(s)] = root(r)
                tot *= 2 ** len({root(s) for s in sites})
            z += tot
        n += 1
        bad += z != sum(2 ** (box[j] * (sum(box) - box[j])) for j in range(3))
    report("example in dimension 3", bad, n)


if __name__ == "__main__":
    cut_checks()
    sum_rule()
    examples()
    print("ALL CHECKS PASSED" if all(results) else "SOME CHECK FAILED")
    raise SystemExit(0 if all(results) else 1)
