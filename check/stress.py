"""Lemma 9: the linear map that takes the forms c_ij to the left sides of the equations there is
onto. We test the equivalent statement that its transpose has full column rank, on five-polytopes
with a triangulation of every polygon from one vertex. A full rank modulo a prime implies the same
over the rationals. Also f_2(U) <= 4 f_1(U) on random selections."""
import random
from polytopes import *
q = (1 << 61) - 1


def rank(rows, n):
    r, rows = 0, [dict((c, v % q) for c, v in x.items() if v % q) for x in rows]
    piv = {}
    for x in rows:
        while x:
            c = min(x)
            if c not in piv:
                t = pow(x[c], q - 2, q)
                piv[c] = {k: v * t % q for k, v in x.items()}
                r += 1
                break
            t = x[c]
            for k, v in piv[c].items():
                w = (x.get(k, 0) - t * v) % q
                if w:
                    x[k] = w
                else:
                    x.pop(k, None)
    return r


def cycle(T, edges):
    nb = {v: [] for v in T}
    for e in edges:
        if e <= T:
            a, b = e
            nb[a].append(b); nb[b].append(a)
    assert all(len(x) == 2 for x in nb.values())
    c = [min(T)]
    c.append(nb[c[0]][0])
    while len(c) < len(T):
        c.append(next(x for x in nb[c[-1]] if x != c[-2]))
    return c


def det(m):
    m = [[Fraction(x) for x in r] for r in m]
    s = Fraction(1)
    for c in range(len(m)):
        p = next((i for i in range(c, len(m)) if m[i][c]), None)
        if p is None:
            return 0
        if p != c:
            m[c], m[p] = m[p], m[c]; s = -s
        s *= m[c][c]
        for i in range(c + 1, len(m)):
            t = m[i][c] / m[c][c]
            m[i] = [x - t * y for x, y in zip(m[i], m[c])]
    return s


def quotient(u, v):
    """four integer linear forms on Q^6 with common kernel span(u,v)"""
    for a, b in itertools.combinations(range(6), 2):
        D = u[a] * v[b] - u[b] * v[a]
        if D:
            break
    out = []
    for c in range(6):
        if c not in (a, b):
            g = [0] * 6
            g[a], g[b], g[c] = u[b] * v[c] - u[c] * v[b], u[c] * v[a] - u[a] * v[c], D
            assert sum(x * y for x, y in zip(g, u)) == 0 == sum(x * y for x, y in zip(g, v))
            out.append(g)
    return out


def test(P):
    assert P.d == 5
    u = [tuple(int(x) for x in p) + (1,) for p in P.pts]
    E, Tg = P.levels[1], P.levels[2]
    tri = []
    for T in Tg:
        c = cycle(T, E)
        tri += [frozenset((c[0], c[i], c[i + 1])) for i in range(1, len(c) - 1)]
    assert len(set(tri)) == len(tri)
    at = {}
    for i, t in enumerate(tri):
        for a, b in itertools.combinations(sorted(t), 2):
            at.setdefault((a, b), []).append((i, next(iter(t - {a, b}))))
    rows = []
    for (a, b), l in at.items():
        for g in quotient(u[a], u[b]):
            rows.append({i: sum(x * y for x, y in zip(g, u[k])) for i, k in l})
    rk = rank(rows, len(tri))
    r = random.Random(1)
    worst = Fraction(0)
    for U in ([], [Tg[0]], Tg):
        edges = {e for e in E if any(e < T for T in U)}
        assert len(U) <= 4 * len(edges)
    for _ in range(200):
        U = r.sample(Tg, r.randint(1, len(Tg)))
        worst = max(worst, Fraction(len(U), sum(1 for e in E if any(e < T for T in U))))
    print("%-45s polygons %4d edges %4d triangles %4d rank %4d  largest selected ratio %.3f"
          % (P.name, len(Tg), len(E), len(tri), rk, float(worst)))
    assert rk == len(tri) and worst <= 4 and len(Tg) <= 4 * len(E)


S1 = simplex(1)
cube3 = product(product(S1, S1), S1, "cube3")
for P in [simplex(5), cyclic(8, 5), cyclic(10, 5), product(cube3, product(S1, S1), "cube5"),
          product(polygon(5), cube3), join(polygon(6), polygon(5)), join(polygon(7), polygon(7)),
          product(polygon(4), cyclic(6, 3)), join(cube3, S1), product(cyclic(7, 4), S1),
          product(polygon(6), simplex(3)),
          randompoly(5, 10, 1, 3), randompoly(5, 11, 2, 4), randompoly(5, 11, 2, 5), randompoly(5, 10, 30, 6)]:
    test(P)
print("stress: all passed")
