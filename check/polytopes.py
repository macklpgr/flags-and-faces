"""Exact face lattices of small polytopes. Python 3.8 or later, no packages."""
import itertools, random
from fractions import Fraction


def nullvector(rows, n):
    """A vector spanning the kernel of the rows, or None if the kernel is not a line."""
    a = [[Fraction(x) for x in r] for r in rows]
    piv, r = [], 0
    for c in range(n):
        p = next((i for i in range(r, len(a)) if a[i][c] != 0), None)
        if p is None:
            continue
        a[r], a[p] = a[p], a[r]
        q = a[r][c]
        a[r] = [x / q for x in a[r]]
        for i in range(len(a)):
            if i != r and a[i][c] != 0:
                t = a[i][c]
                a[i] = [x - t * y for x, y in zip(a[i], a[r])]
        piv.append(c)
        r += 1
    if r != n - 1:
        return None
    free = next(c for c in range(n) if c not in piv)
    v = [Fraction(0)] * n
    v[free] = Fraction(1)
    for i, c in enumerate(piv):
        v[c] = -a[i][free]
    return v


def hull(points):
    """(points that are vertices, facets as sets of their indices)."""
    pts = sorted(set(map(tuple, points)))
    d = len(pts[0])
    hom = [p + (1,) for p in pts]
    facets, seen = set(), set()
    for c in itertools.combinations(range(len(pts)), d):
        if any(set(c) <= f for f in facets):
            continue
        v = nullvector([hom[i] for i in c], d + 1)
        if v is None:
            continue
        val = [sum(x * y for x, y in zip(v, h)) for h in hom]
        if min(val) >= 0 or max(val) <= 0:
            facets.add(frozenset(i for i, x in enumerate(val) if x == 0))
    ver = [i for i in range(len(pts))
           if len(frozenset.intersection(*[f for f in facets if i in f] or [frozenset(range(len(pts)))])) == 1
           and any(i in f for f in facets)]
    new = {v: i for i, v in enumerate(ver)}
    return [pts[i] for i in ver], [frozenset(new[i] for i in f if i in new) for f in facets]


class Poly:
    """dim, facets as vertex sets, optional coordinates."""

    def __init__(self, dim, facets, nv, name, pts=None):
        self.d, self.F, self.n, self.name, self.pts = dim, facets, nv, name, pts
        self.levels = [None] * (dim + 1)
        self.levels[dim] = [frozenset(range(nv))]
        self.levels[dim - 1] = list(facets)
        self.sub = {}
        for k in range(dim - 1, 0, -1):
            low = set()
            for X in self.levels[k]:
                c = {X & G for G in facets if not X <= G}
                m = [Y for Y in c if not any(Y < Z for Z in c)]
                low.update(m)
            self.levels[k - 1] = list(low)
        assert len(self.levels[0]) == nv and all(len(v) == 1 for v in self.levels[0])
        e = sum((-1) ** i * len(self.levels[i]) for i in range(dim))
        assert e == 1 - (-1) ** dim, "Euler"

    def f(self, *dims):
        """number of chains of faces of the given dimensions"""
        cnt = {X: 1 for X in self.levels[dims[0]]}
        for k in dims[1:]:
            cnt = {Y: sum(c for X, c in cnt.items() if X < Y) for Y in self.levels[k]}
        return sum(cnt.values())

    def dual(self):
        fac = [frozenset(i for i, G in enumerate(self.F) if v in G) for v in range(self.n)]
        return Poly(self.d, fac, len(self.F), "dual " + self.name)


def of_points(points, name):
    p, f = hull(points)
    return Poly(len(p[0]), f, len(p), name, p)


def product(P, Q, name=None):
    ix = lambda i, j: i * Q.n + j
    fac = [frozenset(ix(i, j) for i in G for j in range(Q.n)) for G in P.F]
    fac += [frozenset(ix(i, j) for i in range(P.n) for j in G) for G in Q.F]
    pts = [p + q for p in P.pts for q in Q.pts] if P.pts and Q.pts else None
    return Poly(P.d + Q.d, fac, P.n * Q.n, name or P.name + " x " + Q.name, pts)


def join(P, Q, name=None):
    a, b = frozenset(range(P.n)), frozenset(range(P.n, P.n + Q.n))
    fac = [G | b for G in P.F] + [a | frozenset(P.n + i for i in G) for G in Q.F]
    pts = None
    if P.pts and Q.pts:
        pts = [p + (0,) * Q.d + (0,) for p in P.pts] + [(0,) * P.d + q + (1,) for q in Q.pts]
    return Poly(P.d + Q.d + 1, fac, P.n + Q.n, name or P.name + " * " + Q.name, pts)


def cyclic(n, d):
    return of_points([tuple(t ** i for i in range(1, d + 1)) for t in range(n)], "C(%d,%d)" % (n, d))


def polygon(n):
    return of_points([(t, t * t) for t in range(n)], "%d-gon" % n)


def simplex(d):
    return of_points([tuple(int(i == j) for j in range(d)) for i in range(d + 1)], "simplex%d" % d)


def randompoly(d, n, size, seed):
    r = random.Random(seed)
    return of_points([tuple(r.randint(0, size) for _ in range(d)) for _ in range(n)],
                     "random(d=%d,%d points in 0..%d,seed %d)" % (d, n, size, seed))
