"""Appendix A on examples, in exact arithmetic. For a five-polytope Q and a triangulation of its
boundary without new vertices, every vertex gives a fan of dimension four. We compute the degree
form of each of these fans by localization and test Lemmas A.1, A.2 and A.3."""
import random
from polytopes import *


def det_inv(m):
    n = len(m)
    a = [[Fraction(x) for x in r] + [Fraction(int(i == j)) for j in range(n)] for i, r in enumerate(m)]
    d = Fraction(1)
    for c in range(n):
        p = next(i for i in range(c, n) if a[i][c])
        if p != c:
            a[c], a[p] = a[p], a[c]; d = -d
        d *= a[c][c]
        t = a[c][c]
        a[c] = [x / t for x in a[c]]
        for i in range(n):
            if i != c and a[i][c]:
                t = a[i][c]
                a[i] = [x - t * y for x, y in zip(a[i], a[c])]
    return abs(d), [r[n:] for r in a]


def inertia(G):
    """(positive, negative) index of a symmetric rational matrix"""
    G = [r[:] for r in G]
    pos = neg = 0
    while G:
        n = len(G)
        i = next((i for i in range(n) if G[i][i]), None)
        if i is None:
            ij = next(((i, j) for i in range(n) for j in range(i) if G[i][j]), None)
            if ij is None:
                break
            i, j = ij
            G[i] = [x + y for x, y in zip(G[i], G[j])]
            for r in G:
                r[i] += r[j]
        p = G[i][i]
        pos, neg = pos + (p > 0), neg + (p < 0)
        row = G[i]
        G = [[x - r[i] * y / p for k, (x, y) in enumerate(zip(r, row)) if k != i] if r[i]
             else [x for k, x in enumerate(r) if k != i] for m, r in enumerate(G) if m != i]
    return pos, neg


def kernel(rows, n):
    a, piv, r = [r[:] for r in rows], [], 0
    for c in range(n):
        p = next((i for i in range(r, len(a)) if a[i][c]), None)
        if p is None:
            continue
        a[r], a[p] = a[p], a[r]
        t = a[r][c]
        a[r] = [x / t for x in a[r]]
        for i in range(len(a)):
            if i != r and a[i][c]:
                t = a[i][c]
                a[i] = [x - t * y if y else x for x, y in zip(a[i], a[r])]
        piv.append(c); r += 1
    out = []
    for f in (c for c in range(n) if c not in piv):
        v = [Fraction(0)] * n
        v[f] = Fraction(1)
        for i, c in enumerate(piv):
            v[c] = -a[i][f]
        out.append(v)
    return out, r


def test(P, seed):
    r = random.Random(seed)
    n = P.n
    mid = [Fraction(sum(p[k] for p in P.pts), n) for k in range(5)]
    v = [[x - y for x, y in zip(p, mid)] for p in P.pts]
    # small generic change of the support numbers of the polar polytope
    e = [1 + Fraction(r.randint(1, 10 ** 6), 10 ** 9) for _ in v]
    w = [tuple(x * y for x in p) for p, y in zip(v, e)]
    q, fac = hull(w)
    ix = [w.index(p) for p in q]
    tri = [frozenset(ix[i] for i in f) for f in fac]
    assert len(q) == n and all(len(t) == 5 and any(t <= G for G in P.F) for t in tri)
    dim = {}
    for k in range(4, -1, -1):
        for X in P.levels[k]:
            dim[X] = k
    seen = [0, 0]
    for i in range(n):
        star = [sorted(t - {i}) for t in tri if i in t]
        nb = sorted(set().union(*star))
        c = next(k for k in range(5) if v[i][k])
        t = {j: v[j][c] / v[i][c] for j in nb}
        a = {j: [v[j][k] - t[j] * v[i][k] for k in range(5) if k != c] for j in nb}
        h = {j: 1 - t[j] for j in nb}
        car = {j: dim[frozenset.intersection(*[G for G in P.F if i in G and j in G])] for j in nb}
        vis = [j for j in nb if car[j] <= 2]
        inv = [j for j in nb if car[j] > 2]
        seen[0] += sum(car[j] == 3 for j in nb); seen[1] += sum(car[j] == 4 for j in nb)
        mono = sorted({(x, y) for s in star for x in s for y in s if x <= y})
        at = {m: k for k, m in enumerate(mono)}

        def forms(z):
            G = [[Fraction(0)] * len(mono) for _ in mono]
            M = {(x, y): Fraction(0) for x in nb for y in nb}
            H = [[Fraction(0)] * len(mono) for _ in nb]
            for s in star:
                d, m = det_inv([a[j] for j in s])
                x = {j: sum(z[k] * m[k][l] for k in range(4)) for l, j in enumerate(s)}
                den = d
                for j in s:
                    den *= x[j]
                hz = sum(h[j] * x[j] for j in s)
                ms = [(at[(j, k)], x[j] * x[k]) for j in s for k in s if j <= k]
                for e, y in ms:
                    for f, u in ms:
                        G[e][f] += y * u / den
                for j in s:
                    for k in s:
                        M[j, k] += hz * hz * x[j] * x[k] / den
                    for e, y in ms:
                        H[nb.index(j)][e] += hz * x[j] * y / den
            return G, M, H

        G, M, H = forms([r.randint(-10 ** 4, 10 ** 4) for _ in range(4)])
        assert (G, M, H) == forms([r.randint(-10 ** 4, 10 ** 4) for _ in range(4)])   # degree is a constant
        s = len(vis)
        assert inertia(G)[1] == len(nb) - 5                                            # Lemma A.1 (c)
        assert all(M[j, k] == 0 for j in inv for k in nb)
        assert all(M[j, k] >= 0 for j in nb for k in nb if j != k)
        assert inertia([[M[j, k] for k in nb] for j in nb]) == (1, s - 5)              # Lemma A.2
        N, _ = kernel(H + [G[at[m]] for m in mono if m[0] in inv or m[1] in inv], len(mono))
        GN = [[sum(x * y for x, y in zip(g, u) if x and y) for g in G] for u in N]
        R = [[sum(x * y for x, y in zip(g, u) if x and y) for u in N] for g in GN]
        assert inertia(R) == (kernel(GN, len(mono))[1], 0)                             # Lemma A.3
    print("%-40s vertices %2d  link rays with carrier of dimension three %3d, four %3d"
          % (P.name, n, seen[0], seen[1]))


def cone(points, name):
    p = [tuple(x) + (0,) for x in points]
    return of_points(p + [(0,) * (len(p[0]) - 1) + (1,)], name)


S1 = simplex(1)
cube3 = product(product(S1, S1), S1, "cube3")
cross4 = [tuple(s * int(i == j) for j in range(4)) for i in range(4) for s in (1, -1)]
for k, P in enumerate([simplex(5), cyclic(7, 5), join(polygon(4), polygon(5)), join(cube3, S1),
                       cone(cross4, "pyramid over cross4"), cone(product(cube3, S1).pts, "pyramid over cube4"),
                       cone(product(polygon(4), polygon(5)).pts, "pyramid over 4-gon x 5-gon"),
                       product(of_points(cross4, "cross4"), S1),
                       product(cyclic(6, 4), S1), product(join(polygon(4), S1), S1),
                       randompoly(5, 10, 1, 3), randompoly(5, 12, 1, 5)]):
    test(P, k)
print("positivity: all passed")
