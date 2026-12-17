"""Exact fingerprints of lifted 42-point configurations, without a chosen projection."""
from collections import defaultdict
from fractions import Fraction
from functools import reduce
from itertools import combinations_with_replacement, permutations, product
from math import lcm


def templates():
    pairs = list(combinations_with_replacement(range(4), 2))
    for faces in combinations_with_replacement(pairs, 3):
        def recolor(p, faces=faces):
            return tuple(sorted(tuple(sorted((p[i], p[j]))) for i, j in faces))
        if faces == min(recolor((0,) + perm) for perm in permutations((1, 2, 3))):
            yield faces


def sites(faces):
    tri = ((0, 0), (1, 0), (0, 1))
    pts = [(1, x, y, z, 2*a, 2*b)
           for x, y, z in product((-1, 1), repeat=3) for a, b in tri]
    for i, pair in enumerate(faces):
        for sign, mode in zip((-1, 1), pair):
            corner = [0, 0, 0]
            corner[i] = sign
            for a, b in tri:
                if mode:
                    u, v = tri[mode-1]
                    h = (2*a + 3*u - 1, 2*b + 3*v - 1)
                else:
                    h = (2-4*a, 2-4*b)
                pts.append((1, *corner, *h))
    assert len(set(pts)) == len(pts) == 42
    return pts


def dot(a, b):
    return sum(i*j for i, j in zip(a, b, strict=True))


def inv(g):
    n = len(g)
    rows = [[Fraction(x) for x in row] + [Fraction(i == j) for j in range(n)]
            for i, row in enumerate(g)]
    for i in range(n):
        pivot = rows[i][i]
        assert pivot > 0
        rows[i] = [x/pivot for x in rows[i]]
        for j in range(n):
            if i != j:
                factor = rows[j][i]
                rows[j] = [x-factor*y for x, y in zip(rows[j], rows[i])]
    return [a[n:] for a in rows]


def fingerprint(pts):
    columns = tuple(zip(*pts))
    gram = [[dot(x, y) for y in columns] for x in columns]
    inverse = inv(gram)
    denom = reduce(lcm, (x.denominator for row in inverse for x in row))
    mat = [[int(x*denom) for x in row] for row in inverse]
    for i, row in enumerate(mat):
        for j, g in enumerate(gram):
            assert dot(row, g) == denom*int(i == j)
    dual = [[dot(x, row) for row in mat] for x in pts]
    diag = [dot(u, x) for u, x in zip(dual, pts)]
    assert sum(diag) == 6*denom
    return tuple(sorted(Fraction(x, denom) for x in diag))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    classes = defaultdict(list)
    for template in templates():
        classes[fingerprint(sites(template))].append(template)
    total = sum(map(len, classes.values()))
    print(f"{total} candidate templates, {len(classes)} distinct diagonal multisets")
    assert len(classes) == total == 54
    print("Every inverse passed exact multiplication. Every projector had trace six.")

