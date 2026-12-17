"""Exact covers for three triangles sharing a row and two circulation spaces."""

import json
from collections import Counter
from itertools import combinations
from pathlib import Path

import numpy as np

from bound import catalog, check_cover, make_capacity
from census import three
from covers import GRID, minors
from flow import G, matrix

X = np.array(GRID, dtype=np.int64)
STAR = np.all(abs(X[:, 1:4] - X[:, [0]]) <= 1, axis=1)


def normals():
    y = X[STAR]
    assert y.shape == (129, 5) and np.array_equal(y, -y[::-1])
    y = y[:64]
    s = set()
    for j, q in enumerate(y[:-3]):
        a, b, c = y[np.array(list(combinations(range(j + 1, len(y)), 3))).T]
        raw = np.stack([(-1) ** i * minors(q, a, b, c, i) for i in range(5)], axis=1)
        raw = raw[abs(raw).sum(axis=1) > 0]
        raw //= np.gcd.reduce(abs(raw), axis=1)[:, None]
        r = np.sort(abs(raw[:, 1:4]), axis=1)
        v = (abs(2 * raw[:, 0] + raw[:, 1:4].sum(axis=1)) - r.sum(axis=1)) // 2
        s.update(map(tuple, np.column_stack([v, r, abs(raw[:, 4])])))
    return sorted(s)


def mask(region):
    return sum(1 << int(j) for j in np.flatnonzero(region))


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    stars, flows = json.loads(Path(__file__).with_name("stars.json").read_text())
    assert len(stars) == 185 and [tuple(w) for w, _ in stars] == normals()
    _, small = three()
    counts = Counter()
    verify = make_capacity(small, catalog(), counts)

    def bound(data, region):
        v = check_cover(data, mask(region), 0, set(), verify, counts)
        assert v < 43
        return v

    peak = max((bound(data, STAR & (X @ w >= 0)), w) for w, data in stars)
    print(len(stars), "star regions, maximum", peak[0], "at", peak[1])
    assert len(flows) == len(G) == 2
    for g, data in zip(G, flows, strict=True):
        mat = np.array(matrix(g), dtype=np.int64)
        assert mat.shape == (11, 5) and np.max(abs(mat)) == 1
        inside = np.all(abs(X @ mat.T) <= 1, axis=1)
        print(int(inside.sum()), "circulation sites, bound", bound(data, inside))
    print(counts["covers"], "covers below 43")


if __name__ == "__main__":
    main()
