"""Exact rational certificate for a four-direction signed seven-reading seed."""
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from sympy import Matrix, eye, ones, zeros

from check_bridge import FRAMES, LINES, PAIRS, POINTS, bit, dual


def incident(i):
    return [j for j in POINTS if not bit(i, j)]


def join(spaces, labels):
    return Matrix.hstack(*(spaces[p] for p in labels))


def kernel(matrix):
    return Matrix.hstack(*matrix.nullspace())


def construct():
    # Seven rows of a six-dimensional simplex. Each line contributes
    # the annihilator of its three rows to a nine-row local problem.
    simplex = eye(6).col_join(ones(1, 6))
    local = {u: kernel(simplex.extract([p-1 for p in incident(u)], range(6))).T
             for u in POINTS}
    relations = zeros(21, 28)
    for p in POINTS:
        lines = incident(p)
        stack = Matrix.vstack(*(local[u] for u in lines))
        assert stack.rank() == 5
        block = kernel(stack.T)
        assert block.shape == (9, 4)
        for j, u in enumerate(lines):
            relations[3*u-3:3*u, 4*p-4:4*p] = block[3*j:3*j+3, :]
    assert relations.rank() == 15
    assert Matrix.vstack(*local.values()).T * relations == zeros(6, 28)
    quotient = kernel(relations).T
    assert quotient.shape == (13, 28)
    assert quotient * relations.T == zeros(13, 21)
    positive = {p: quotient[:, 4*p-4:4*p] for p in POINTS}
    negative = {u: kernel(join(positive, incident(u)).T) for u in POINTS}
    return positive, negative


def check_signed(positive, negative):
    determinants = Counter()
    for p, u in product(POINTS, repeat=2):
        pair = negative[u].T * positive[p]
        assert pair.shape == (4, 4)
        if bit(p, u):
            assert abs(pair.det()) == 1
        else:
            assert pair == zeros(4)
        determinants[int(pair.det())] += 1
    print("determinants of the 49 pairings", sorted(determinants.items()))
    for label, spaces in (("positive", positive), ("negative", negative)):
        assert all(space.rank() == 4 for space in spaces.values())
        assert all(join(spaces, line).rank() == 9 for line in LINES)
        assert all(join(spaces, f).rank() == 12 for f in FRAMES)
        ranks = {t: join(spaces, t).rank() for n in range(4, 7)
                 for t in combinations(POINTS, n)}
        costs = Counter(Fraction(2*(ranks[tuple(sorted(set(a+b)))]-12), 4)
                        for a, b in PAIRS)
        print(label, "line rank 9, frame rank 12, frame-pair costs", dict(costs))
        assert max(costs) == Fraction(1, 2)
    for p, u in product(POINTS, repeat=2):
        if not bit(p, u):
            continue
        plane = join(positive, incident(u))
        assert plane.rank() == 9 and negative[u].T * plane == zeros(4, 12)
        assert plane.row_join(positive[p]).rank() == 13
        plane_duals = join(negative, incident(p))
        assert plane_duals.rank() == 9
        assert positive[p].T * plane_duals == zeros(4, 12)
        assert plane_duals.row_join(negative[u]).rank() == 13
    print("28 complementary splittings, both polarities")
    for f in FRAMES:
        g = dual(f)
        cols = join(positive, f)
        rows = join(negative, g).T
        basis = cols.row_join(kernel(rows))
        assert basis.shape == (13, 13) and basis.det() != 0
        for p, u in zip(f, g):
            complement = join(positive, [i for i in f if i != p]).row_join(basis[:, 12])
            assert complement.rank() == 9 and negative[u].T * complement == zeros(4, 9)
    print("28 simultaneous frame splittings with one unused dimension")


def certificate(positive, negative):
    def rows(spaces):
        return [[[int(x) for x in row] for row in spaces[i].tolist()] for i in POINTS]

    return {"positive": rows(positive), "negative": rows(negative)}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    a, b = construct()
    assert all(x.is_Integer for cols in [*a.values(), *b.values()] for x in cols)
    check_signed(a, b)
    print(json.dumps(certificate(a, b), separators=(",", ":")))
