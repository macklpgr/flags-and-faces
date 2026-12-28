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

# 3. The contradiction. Three facets 0, 1, 2 at a marked edge T_0. In facet z the corners are the
# ends 'a', 'b' of T_0 and, for each other facet w, the third corner of the polygon common to z and w.
found = 0
for a, b in itertools.product(range(3), repeat=2):            # the facet in which each end is cut off
    if a == b:
        continue                                              # excluded by the polygon test
    for third in itertools.product((0, 1), repeat=6):
        c = dict(zip(itertools.permutations(range(3), 2), third))
        cut = lambda z: (a == z) + (b == z)
        # the common polygon has the same number of sides in both descriptions, and at most five
        if all(cut(z) + c[z, w] == cut(w) + c[w, z] <= 2 for z, w in itertools.combinations(range(3), 2)):
            z = 3 - a - b
            assert all(c[z, w] for w in range(3) if w != z)   # both ends of the opposite edge are cut off
            found += 1
print("assignments at a marked edge", found)

# 4. constants, as multiples of N
B1, B2 = 120, 240                                             # G, and the sum of d_T over p_T > 3
waste = 6 * B2 + 12
L4 = waste + 52                                               # 4 f_02 <= I + L4
U4 = 12 + 4 * waste + 12                                      # 4 U >= I - U4
A = L4 + waste                                                # A <= 4 I + A
X = 3 * waste
S = 6 * A + X                                                 # S <= 15 I + S
print("waste", waste, " 4f_02", L4, " 4U", U4, " A", A, " X", X, " S", S)
assert (waste, L4, A, X, S) == (1452, 1504, 2956, 4356, 22092) and U4 <= 5840 and S // 3 == 7364
E = Q(3, 4) * 2 * L4 + Q(X, 2)
assert E == 4434
s, a, g = 8 * 4440, 36, 72
n = Q(L4, 2) + 2 * A + Q(X, 2)
u = n + 4 * 5840 + 2 * g
yz = S // 3 + 5 * 5840 + 2 * g + s + 6 * a
total = s + a + g + u + yz
print("excess", E, " sides", s, " vertices", n, " unmatched", u, " remaining", yz, " total", total)
assert n == 8842 and total == 140418 <= 150000
# a cell with b >= 1 defects has at most 12 + 8b <= 20b vertices and 24 flags of P per vertex
C = 2 * 24 * 20 * 150000 * sum(144 ** j for j in range(5))
print("constant", C)
assert C == 62350352784000000 < 10 ** 17
print("cells: all passed")
