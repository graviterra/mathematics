"""Exclude 21 sites in all closed half-cubes by joining three layer masks."""

from collections import Counter
from itertools import product
from math import prod

import numpy as np
from diagonal import GRID, mask, sieve, slices
from half import normals


def candidates(normal, masks, sizes):
    # Put the coordinate with the largest coefficient FIRST in the joined cube.
    rows = {}
    for x in (-1, 0, 1):
        forbidden = mask(
            j for j, v in enumerate(GRID)
            if ((sum(v) + x) % 2 == 0 if normal is None else
                sum(a*b for a, b in zip(normal, (*v, x), strict=True)) < 0)
        )
        for k in range(3, 10):
            rows[x, k] = masks[((masks & forbidden) == 0) & (sizes == k)]
    for a, b in product(range(3, 10), repeat=2):
        c = 21 - a - b
        if not 3 <= c <= 9:
            continue
        if normal == (0, 1, 1, 1) and a > 4:
            continue
        if normal == (1, 1, 1, 1) and (a > 5 or (a == 5 and c != 9)):
            continue
        triple = rows[-1, a], rows[0, b], rows[1, c]
        if all(map(len, triple)):
            yield triple


def check(valid, triple):
    a, b, c = map(slices, triple)
    left = (a[:, :, None] | (b[:, None, :] << 9)).reshape(9, -1)
    right = c << 18
    batch = max(8, 300000 // len(triple[2]))
    remaining = 0
    for start in range(0, left.shape[1], batch):
        f = left[:, start:start+batch]
        i, j = np.nonzero(valid[f[8, :, None] | right[8]])
        for r in (5, 2, 7, 4, 1, 3, 6, 0):
            keep = valid[f[r, i] | right[r, j]]
            i, j = i[keep], j[keep]
        for u, v in zip(i, j, strict=True):
            m, n = divmod(start + int(u), len(triple[1]))
            assigned = triple[0][m], triple[1][n], triple[2][v]
            sums = Counter(
                x + sum(p) for x, row in zip((-1, 0, 1), assigned, strict=True)
                for k, p in enumerate(GRID) if (int(row) >> k) & 1
            )
            assert sum(sums.values()) == 21
            assert max(sums.values()) > 9, (assigned, sums)
            remaining += 1
    return remaining


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    valid = sieve()
    masks = np.flatnonzero(valid).astype(np.int32)
    sizes = np.array([int(x).bit_count() for x in masks])
    assert max(sizes) <= 9
    parity = 0
    for triple in candidates(None, masks, sizes):
        parity += prod(map(len, triple))
        survivors = check(valid, triple)
        assert survivors == 0
    assert parity == 46414188
    print("Odd parity layer triples", parity, "requiring the sum check 0")
    total = left = 0
    forms = sorted(normals(list(product((-1, 0, 1), repeat=4))))
    assert len(forms) == 12
    for normal in forms:
        if normal == (0, 0, 1, 1):
            print(normal, "fourfold cover, capacity 81")
            continue
        tested = passed = 0
        for triple in candidates(normal, masks, sizes):
            tested += prod(map(len, triple))
            passed += check(valid, triple)
        print(normal, "layer triples", tested, "requiring the sum check", passed)
        total += tested
        left += passed
    assert total == 980681142 and left == 4
    print(total, "tested,", left, "failed the final sum check, none remaining")


if __name__ == "__main__":
    main()
