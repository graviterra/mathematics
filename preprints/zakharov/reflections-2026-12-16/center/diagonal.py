"""Exclude 22 labels in the nonnegative half of the ternary four-cube."""

from itertools import combinations, product
from math import gcd

import numpy as np

GRID = list(product((-1, 0, 1), repeat=3))


def mask(indices):
    return sum(1 << i for i in indices)


def det(rows):
    if not rows:
        return 1
    return sum(
        (-1)**j * value * det([row[:j] + row[j+1:] for row in rows[1:]])
        for j, value in enumerate(rows[0])
    )


def circuits():
    """Every emitted relation is checked directly in all three coordinates."""
    for r in range(4):
        for chosen in combinations(range(27), r + 1):
            for axes in combinations(range(3), r):
                a = [[GRID[j][k] for j in chosen] for k in axes]
                v = [(-1)**i * det([row[:i] + row[i+1:] for row in a]) for i in range(r + 1)]
                if not any(v):
                    continue
                if max(v) < 0:
                    v = [-c for c in v]
                if min(v) > 0 and all(
                    sum(c * GRID[j][k] for c, j in zip(v, chosen)) == 0 for k in range(3)
                ):
                    yield mask(chosen), sum(v) // gcd(*v)
                break


def sieve():
    rows = list(circuits())
    lengths = sorted({length for _, length in rows})
    assert lengths[0] == 1 and len(lengths) < 16
    bad = 1 << len(lengths)
    flags = np.zeros(1 << 27, dtype=np.uint16)
    for s, length in rows:
        flags[s] |= 1 << lengths.index(length)
    for i, j in combinations(range(27), 2):
        total = [x+y for x, y in zip(GRID[i], GRID[j])]
        if all(t % 2 == 0 for t in total):
            k = GRID.index(tuple(t // 2 for t in total))
            flags[mask([i, j, k])] |= bad
    for axis, x in product(range(3), (-1, 0, 1)):
        layer = [i for i, v in enumerate(GRID) if v[axis] == x]
        for group in combinations(layer, 5):
            flags[mask(group)] |= bad
    for j in range(27):
        halves = flags.reshape(-1, 2, 1 << j)
        halves[:, 1] |= halves[:, 0]
    # Length one alone means just the origin among the available zero sums.
    valid = np.array([
        w < bad and (w == 1 or gcd(*(n for i, n in enumerate(lengths) if w >> i & 1)) != 1)
        for w in range(2 * bad)
    ])
    return valid[flags]


def slices(masks):
    """Nine parallel tests, with each slice packed in lexicographic order."""
    return np.array([
        sum(((masks >> i) & 1) << h for h, i in enumerate(
            j for j, v in enumerate(GRID) if v[axis] == x
        ))
        for axis, x in product(range(3), (-1, 0, 1))
    ])


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    valid = sieve()
    masks = np.flatnonzero(valid).astype(np.int32)
    size = np.array([int(m).bit_count() for m in masks])
    rows = []
    for x, n in zip((-1, 0, 1), (4, 9, 9)):
        forbidden = mask(i for i, v in enumerate(GRID) if sum(v) + x < 0)
        rows.append(slices(masks[((masks & forbidden) == 0) & (size == n)]))
    counts = [row.shape[1] for row in rows]
    assert counts == [168, 81, 364]
    print("Layer counts", counts)
    a, b, c = rows
    left = (a[:, :, None] | (b[:, None, :] << 9)).reshape(9, -1)
    right = c << 18
    tested = 0
    for offset in range(0, left.shape[1], 128):
        front = left[:, offset:offset+128]
        tested += front.shape[1] * right.shape[1]
        i, j = np.nonzero(valid[front[0, :, None] | right[0]])
        for r in (3, 6, 1, 2, 4, 7, 5, 8):
            keep = valid[front[r, i] | right[r, j]]
            i, j = i[keep], j[keep]
        assert len(i) == 0
    assert tested == 168 * 81 * 364
    print("Layer triples tested", tested, "remaining 0")


if __name__ == "__main__":
    main()
