"""The finite combinatorics at the end of the proof in dimension six, and the constant."""
import itertools
from fractions import Fraction as Q

# 1. exact cells: a tetrahedron 0123 with vertices stacked on a set of facets, matching {01,23} etc.
for m in ([{0, 1}, {2, 3}], [{0, 2}, {1, 3}], [{0, 3}, {1, 2}]):
    for r in range(5):
        for J in itertools.combinations(itertools.combinations(range(4), 3), r):
            tri = [set(t) for t in itertools.combinations(range(4), 3) if t not in J]
            for i, t in enumerate(J):
                new = [set(e) | {4 + i} for e in itertools.combinations(t, 2)]
                assert sum(any(e <= x for e in m) for x in new) == 1
                tri += new
            n, k = 4 + r, r
            assert len(tri) == 2 * n - 4 == n + k and 4 * (3 * n - 6) <= 72
            # every triangle has a stacked vertex or a matching edge, and at most one of each
            for x in tri:
                al, be = len(x - {0, 1, 2, 3}), sum(e <= x for e in m)
                assert al <= 1 and be <= 1 and al + be >= 1
            # dual statement: each of the four old vertices is on exactly one matching edge
            assert all(sum(i in e for e in m) == 1 for i in range(4))

# 2. polygon test: length L = 3+t, side 0 marked, two disjoint sets of t new sides
for t in range(0, 6):
    L = 3 + t
    ok = [set(c) for c in itertools.combinations(range(1, L), t)
          if all((i + 1) % L not in c for i in c)]
    pairs = [(a, b) for a in ok for b in ok if not a & b]
    print("polygon of length", L, "possible pairs of new sides", len(pairs))
    assert (t <= 2) or not pairs
    # both corners at the marked side cut means that both neighbours of side 0 are new
    assert not [a for a, b in pairs if 1 in a and L - 1 in a]

# 3. a facet has corners 0..3 and marked edges 01, 23
good = [c for r in range(5) for c in itertools.combinations(range(4), r)
        if not {0, 1} <= set(c) and not {2, 3} <= set(c)
        and all(set(c) & set(f) for f in itertools.combinations(range(4), 3))]
assert all(len({0, 1} & set(c)) == 1 and len({2, 3} & set(c)) == 1 for c in good) and len(good) == 4

# 4. constants, as multiples of M = f_2 + f_3
KK = 60 + 140400
assert 5 * 520 == 2600 and 4 * (59 + 520) + 24 == 2340 and 5 * 12 == 60 and 5 * 6 * 2 * 2340 == 140400
E = 48 + (Q(27, 20) + Q(3, 2)) * KK
s = 8 * E
u = Q(27, 5) * KK + 198
yz = 90 + 5 * KK + Q(2, 3) * E + 2 * s + 216
b = s + 72 + u + yz
print("excess", E, " sides", s, " unmatched", u, " remaining", yz, " total", b)
assert E == 400359 and b <= 12 * 10 ** 6
total = 2 * 480 * 12 * 10 ** 6 * sum(144 ** j for j in range(6))
print("constant", total, "%.3e" % total)
assert total < 10 ** 21
print("cells: all passed")
