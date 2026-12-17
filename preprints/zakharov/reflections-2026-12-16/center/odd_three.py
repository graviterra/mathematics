"""Check the two four-dimensional ternary twenty-point forms with three odd coordinates."""

from collections import Counter
from itertools import product

SIGNS = (-1, 1)
CORNERS = list(product(SIGNS, repeat=3))
PAIRS = {-1: (-1, 0), 0: (-1, 1), 1: (0, 1)}


def diagonal_sums(heights, i, sign):
    face = [h for p, h in zip(CORNERS, heights, strict=True) if p[i] == sign]
    a, b, c, d = face
    return a + d, b + c


def configuration(heights):
    points = [(*p, h) for p, h in zip(CORNERS, heights, strict=True)]
    for i, sign in product(range(3), SIGNS):
        a, b = diagonal_sums(heights, i, sign)
        if a != b or a not in PAIRS:
            return None
        axis = tuple(sign if j == i else 0 for j in range(3))
        points.extend((*axis, h) for h in PAIRS[a])
    return points


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    patterns = Counter()
    for heights in product((-1, 0, 1), repeat=8):
        points = configuration(heights)
        if points is None:
            continue
        assert len(set(points)) == 20
        for column in zip(*points, strict=True):
            assert tuple(column.count(y) for y in (-1, 0, 1)) == (6, 8, 6)
        d = [heights[1 << (2-i)] - heights[0] for i in range(3)]
        assert all(2*h == sum(t*x for t, x in zip(d, p, strict=True))
                   for p, h in zip(CORNERS, heights, strict=True))
        patterns[tuple(sorted(map(abs, d)))] += 1
    assert patterns == {(0, 0, 0): 1, (0, 1, 1): 12}
    print("6561 corner assignments, 13 survivors, two symmetry types")
    print("All four coordinate count triples are (6, 8, 6)")


if __name__ == "__main__":
    main()
