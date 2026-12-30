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
    # the inequality f_03 <= 4 f_02, its dual, and the planar count of Lemma 11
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
    # Lemma 12 with the intermediate steps, and the inequalities of Lemma 13 with their exact errors
    v3 = {R: sum(len(X) == 1 and X < R for X in L[0]) for R in L[3]}
    for R in L[3]:
        assert sum(max(0, p[T] - 6) for T in L[2] if T < R) <= v3[R]
    G = sum(v3[R] for R in L[3] if q[R] > 3)
    D0 = sum(d[T] for T in p if p[T] > 3)
    g = sum((p[T] - 3) * (d[T] - 4) for T in p)
    U = sum(p[T] for T in p if p[T] > 3 and d[T] == 4)
    waste = sum(p[T] * (d[T] - 4) for T in p if p[T] > 3)
    assert 20 * ff[0, 2] - 120 * f[2] <= 5 * ff[0, 3] - G and sum(dR[R] for R in q if q[R] > 3) <= 2 * G <= 240 * f[2]
    assert D0 <= 240 * f[3] and waste <= 6 * D0 + 12 * f[2] and g <= waste
    assert A + 12 * f[2] == 3 * I + 4 * ff[0, 2] + g and 0 <= X <= 3 * g
    assert I - 12 * f[2] <= 4 * ff[0, 2] <= I + g + 36 * f[2] + 4 * f[3]
    assert 4 * ff[0, 2] - 4 * U <= 4 * waste + 12 * f[2] and 6 * ff[1, 4] <= S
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
# An edge of the join of an interval, an n-gon and another interval
# has a four-dimensional figure. Verify the cutoff on both sides.
def degrees(P):
    L = P.levels
    return (max(sum(e < t for t in L[2]) for e in L[1]),
            max(sum(r < d for r in L[3]) for d in L[4]))

for n in (11, 12):
    P = join(join(S1, polygon(n)), S1)
    assert P.d == 6
    lo, hi = degrees(P)
    assert lo == n + 2 and degrees(P.dual()) == (hi, lo)
    assert (max(lo, hi) <= 13) == (n == 11)
    assert P.f(0, 3) <= 4 * P.f(0, 2) and P.f(2, 5) <= 4 * P.f(3, 5)
print("counts: all passed")
