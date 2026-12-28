"""The identities and inequalities of the paper on polytopes of dimension five, six and seven."""
import random
from polytopes import *
S1 = simplex(1)
sq = polygon(4)
cube3 = product(product(S1, S1), S1, "cube3")


def five(P):
    F, N, f = P.f(0, 1, 2, 3, 4), 1 + sum(map(len, P.levels[:5])), [len(x) for x in P.levels[:5]]
    assert F == 8 * P.f(1, 3)
    assert F <= 408 * f[2] - 24 * (f[0] + f[4] - 2) and F < 204 * N and F <= 432 * f[2]
    p = {T: sum(e < T for e in P.levels[1]) for T in P.levels[2]}
    q = {T: sum(T < R for R in P.levels[3]) for T in P.levels[2]}
    E, A, B, M = P.f(1, 3), sum(p.values()), sum(q.values()), sum(min(p[T], q[T]) for T in p)
    assert 2 * E == sum(p[T] * q[T] for T in p) and E <= 3 * M + A + B
    print("five  %-42s F=%6d N=%5d F/N=%.2f F/f2=%.2f" % (P.name, F, N, F / N, F / f[2]))


def six(P):
    L = P.levels
    f = [len(x) for x in L[:6]]
    N = 1 + sum(f)
    up = lambda X, k: [Y for Y in L[k] if X < Y]
    TR = {T: up(T, 3) for T in L[2]}
    p = {T: sum(e < T for e in L[1]) for T in L[2]}
    d = {T: len(TR[T]) for T in L[2]}
    q = {R: len(up(R, 4)) for R in L[3]}
    dR = {R: sum(T < R for T in L[2]) for R in L[3]}
    assert all(q[R] == len(up(R, 5)) for R in L[3])
    I = sum(d.values())
    A = sum(p[T] * d[T] for T in p)
    B = sum(q[R] * dR[R] for R in q)
    S = sum(p[T] * q[R] for T in p for R in TR[T])
    X = sum((p[T] - 3) * (q[R] - 3) for T in p for R in TR[T])
    F = P.f(0, 1, 2, 3, 4, 5)
    ff = {(i, j): P.f(i, j) for i in range(6) for j in range(i + 1, 6)}
    W = ff[0, 5]
    assert F == 4 * S and F <= 144 * I and 36 * I <= F
    assert S == 3 * A + 3 * B - 9 * I + X
    assert 2 * ff[0, 3] == A - 2 * I + 4 * f[3]
    assert ff[0, 4] == 2 * f[1] - 2 * f[0] - ff[0, 2] + ff[0, 3] + W
    assert ff[1, 4] == ff[0, 4] + ff[2, 4] - ff[3, 4] and 2 * ff[2, 4] == B
    # polygons D/e
    l = sum(1 for D in L[4] for e in L[1] if e < D for T in L[2] if e < T < D)
    ex = l - 3 * ff[1, 4]
    assert 2 * l == S
    assert 2 * (ex + 3 * W) == 6 * (ff[0, 2] + ff[3, 5]) - 3 * I + X - 12 * (f[1] - f[0] + f[3])
    # vertices of all cells H/e
    assert 2 * P.f(1, 2, 5) == 4 * ff[0, 2] - 2 * A + S
    # inequality (5), its dual, and the planar count (6)
    assert ff[0, 3] <= 4 * ff[0, 2] and ff[2, 5] <= 4 * ff[3, 5]
    r = random.Random(2)
    for _ in range(3):
        U = set(r.sample(L[2], r.randint(1, len(L[2]))))
        s = 0
        for R in L[3]:
            m = [T for T in L[2] if T < R and T in U]
            for v in R:
                s += max(0, sum(v in T for T in m) - 1)
        assert s <= 6 * sum(d[T] for T in U)
    K = sum(p[T] * d[T] for T in p if p[T] > 3 and d[T] > 4)
    assert K <= 60 * f[2] + 140400 * f[3]
    print("six   %-42s F=%6d N=%5d F/N=%.2f" % (P.name, F, N, F / N))


def seven(P):
    F, N = P.f(0, 1, 2, 3, 4, 5, 6), 1 + sum(map(len, P.levels[:7]))
    a, b, c = P.f(1, 4), P.f(1, 3), P.f(2, 3)
    assert c <= F <= 864 * a and a <= 4 * b and b <= 3 * c
    print("seven %-42s F=%6d N=%5d F/f23=%.2f" % (P.name, F, N, F / c))


for P in [simplex(5), cyclic(9, 5), product(cube3, sq), join(polygon(6), polygon(6)), product(polygon(5), cyclic(6, 3)),
          randompoly(5, 11, 2, 4), randompoly(5, 10, 9, 8)]:
    five(P); five(P.dual())
for P in [simplex(6), cyclic(9, 6), product(cube3, cube3, "cube6"), product(product(polygon(5), polygon(4)), polygon(3)),
          join(polygon(5), cube3), product(cyclic(6, 3), cyclic(6, 3).dual()), product(polygon(5), cyclic(6, 4)),
          join(cyclic(6, 4), simplex(1)),
          product(join(polygon(4), polygon(4)), S1), randompoly(6, 10, 1, 1), randompoly(6, 10, 2, 7), randompoly(6, 10, 2, 9)]:
    six(P); six(P.dual())
for P in [simplex(7), join(cube3, cube3), join(polygon(4), join(polygon(4), simplex(1))), randompoly(7, 11, 1, 2)]:
    seven(P); seven(P.dual())
print("counts: all passed")
