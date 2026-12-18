"""Exact one-line score optimization on the four-direction seed."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

from sympy import Matrix, eye, kronecker_product


def pieces():
    # In each two-space ordered as (p,q), the right basis is (r=p+q,q).
    shear = Matrix([[1, 0], [1, 1]])
    for degrees in product(range(3), repeat=3):
        n = degrees.count(1)
        full = degrees.count(2)
        change = kronecker_product(*([shear]*n)) if n else eye(1)
        dim = 2**n
        joint = eye(dim).row_join(change)
        for p, q, r in product((0, 1), repeat=3):
            # Number of selected p (or r) and q directions in each basis monomial.
            labels = [(full+n-i.bit_count()+axis, full+i.bit_count()+q)
                      for axis in (p, r) for i in range(dim)]
            yield joint, labels


def greedy(joint, weights):
    """Return maximum column basis weight and compare to a separate threshold sum."""
    n = joint.rows
    order = sorted(range(2*n), key=weights.__getitem__, reverse=True)
    chosen = joint[:, order].rref()[1]
    cost = 2*sum(weights[order[i]] for i in chosen) - sum(weights)
    direct = F(0)
    levels = sorted(set(weights))
    for lo, hi in zip(levels, levels[1:]):
        mask = [i for i, x in enumerate(weights) if x >= hi]
        direct += (hi-lo)*(2*joint[:, mask].rank()-len(mask))
    assert cost == direct
    return cost


def levels(b):
    # Mean absolute singleton score is (a+4*b)/8. Normalize it to one.
    a = 8-4*b
    return (-a, -b, F(0), b, a)


def crossings():
    # Between crossings of two column weights the objective is affine.
    limit = F(8, 5)
    ends = {F(0), limit}
    for i, j, k, l in product(range(5), repeat=4):
        diffs = [w[i]+w[j]-w[k]-w[l] for w in (levels(F(0)), levels(F(1)))]
        a, b = diffs
        if a != b and 0 < a/(a-b) < limit:
            ends.add(a/(a-b))
    return sorted(ends)


def replay():
    if not __debug__:
        raise RuntimeError("Run without -O")
    blocks = list(pieces())
    assert sum(m.rows for m, _ in blocks) == 512
    print("dimensions of the 216 pieces", sorted(Counter(m.rows for m, _ in blocks).items()))
    results = {}
    for b in crossings():
        w = levels(b)
        total = sum(greedy(m, [w[i]+w[j] for i, j in labels]) for m, labels in blocks)
        results[b] = total/512
        print(f"a={w[-1]}, b={b}, absolute cost={results[b]}")
    assert results == {F(0): F(13, 8), F(8, 7): F(45, 56), F(4, 3): F(2, 3), F(8, 5): F(29, 40)}
    print("minimum", min(results.values()))


if __name__ == "__main__":
    replay()
