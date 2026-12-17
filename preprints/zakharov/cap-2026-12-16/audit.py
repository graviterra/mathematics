"""Audit the affine-cap screen after a full projection run and survive.py.

Run python3 audit.py in the directory containing the generated files. Only
NumPy is required. The checks count frame orbits independently and examine
all reported frames. They do not rerun the screen on rejected frames or
prove the mathematical criterion used to generate valid.bin.
"""

from collections import Counter
from itertools import combinations, product
from math import factorial, prod

import numpy as np

HILL = (
    0, 8, 11, 15, 18, 26, 27, 35, 37, 41, 45, 50, 60, 66, 80, 81, 88,
    90, 95, 100, 102, 110, 120, 129, 137, 142, 147, 152, 153, 157, 170,
    178, 185, 189, 196, 200, 201, 212, 214, 218, 219, 229, 233, 237, 242,
)
ROOTS = [0, 90, 135, 225, 297, 333, 353]


def audit_forms(group, add, values):
    """Recover the linear parts, then lift each signed row action to the cap."""
    points = np.array(list(product(range(3), repeat=5)))
    cap = points[list(HILL)]
    digits = 3 ** np.arange(4, -1, -1)
    assert len(set(HILL)) == 45
    assert all((-(x + y) % 3) @ digits not in HILL for x, y in combinations(cap, 2))
    linear = points[add[:, 0]]
    assert np.all(points[add] == (points[None, :] + linear[:, None]) % 3)
    assert np.all(np.abs(values) <= 1)
    assert np.all((linear @ cap.T + values[:, 0, None]) % 3 == values % 3)
    forms = np.column_stack((linear, values[:, 0] % 3))
    assert np.all(linear.any(axis=1))
    assert len(set(map(tuple, np.vstack((forms, -forms % 3))))) == 726
    assert np.all(np.sort(group, axis=1) == np.arange(363))
    assert np.unique(group.min(axis=0)).tolist() == ROOTS
    assert np.all(np.diff(group.min(axis=0).astype(int)) >= 0)

    # The five unit forms determine a candidate affine map up to 32 signs.
    # It must permute all cap points and reproduce every form up to sign.
    unit = [np.flatnonzero((forms == x).all(1))[0] for x in np.eye(6, dtype=int)[:5]]
    signs = np.array(list(product((1, 2), repeat=5)))
    lookup = np.full(243, -1, dtype=int)
    lookup[list(HILL)] = np.arange(45)
    for g in group:
        image = values[g[unit]].T
        maps = lookup[((image[None, :, :] * signs[:, None, :]) % 3) @ digits]
        for h in maps[np.all(np.sort(maps, axis=1) == np.arange(45), axis=1)]:
            pull = values[:, h]
            if np.all((pull == values[g]).all(1) | (pull == -values[g]).all(1)):
                break
        else:
            raise ValueError("Row permutation has no affine lift on the cap")
    print("45-point cap, 363 signed forms, addition and 720 affine actions verified")


def cycles(g):
    seen = set()
    for i in range(len(g)):
        if i not in seen:
            orbit = []
            while i not in seen:
                seen.add(i)
                orbit.append(i)
                i = g[i]
            yield orbit


def extend(span, rows, add):
    for row in rows:
        if add[row, 0] in span:
            return None
        # There is only one full span. No later cycle can be added to it.
        if len(span) == 81:
            return tuple(range(243))
        shifted = tuple(add[row, list(span)])
        span = tuple(sorted(span + shifted + tuple(add[row, list(shifted)])))
    return span


def fixed_counts(g, add):
    # A fixed unordered frame is a union of permutation cycles. Count each
    # possible span after each cycle, processing dimensions in descending
    # order so the same cycle cannot enter twice.
    by_dim = [Counter() for _ in range(6)]
    by_dim[0][(0,)] = 1
    for orbit in sorted(cycles(g), key=len, reverse=True):
        size = len(orbit)
        for d in range(5 - size, -1, -1):
            for span, count in by_dim[d].items():
                larger = extend(span, orbit, add)
                if larger is not None:
                    by_dim[d + size][larger] += count
    return [sum(level.values()) for level in by_dim[1:]]


def burnside(group, add):
    lookup = {g.tobytes(): i for i, g in enumerate(group)}
    assert len(lookup) == 720
    identity = lookup[np.arange(363, dtype=group.dtype).tobytes()]
    # Every product must be another member. Compute each conjugacy class.
    mul = np.array([[lookup[h.tobytes()] for h in group[:, g]] for g in group])
    assert np.all((mul == identity).sum(axis=1) == 1)
    inverse = np.argmax(mul == identity, axis=1)
    visited = set()
    totals = [0] * 5
    for i, g in enumerate(group):
        if i in visited:
            continue
        conjugates = set(mul[mul[:, i], inverse])
        assert i in conjugates and conjugates.isdisjoint(visited)
        visited.update(conjugates)
        if i == identity:
            # Ordered independent linear parts, three translations per row,
            # then quotient by independent signs and permutations.
            counts = [prod(243 - 3**j for j in range(d)) * 3**d // (2**d * factorial(d))
                      for d in range(1, 6)]
        else:
            counts = fixed_counts(g, add)
        print("Class size", len(conjugates), "fixed frames", *counts)
        for d, n in enumerate(counts):
            totals[d] += len(conjugates) * n
    assert len(visited) == 720 and all(n % 720 == 0 for n in totals)
    return [n // 720 for n in totals]


def accepted(table, masks):
    return (table[masks >> 3] >> (masks & 7)) & 1


def audit_masks(table):
    assert table.size == 1 << 24
    nz = np.flatnonzero(table)
    masks = np.concatenate([8 * nz[(table[nz] >> k) & 1 != 0] + k for k in range(8)])
    assert len(masks) == 269269
    for i in range(27):
        assert accepted(table, masks & ~(1 << i)).all()
    # Two adjacent coordinate swaps and one reflection generate all signed
    # permutations. Inclusion of the image suffices since each map is bijective.
    grid = list(product(range(3), repeat=3))
    for p in [lambda x, y, z: (y, x, z), lambda x, y, z: (x, z, y),
              lambda x, y, z: (2 - x, y, z)]:
        image = sum(((masks >> i) & 1) << grid.index(p(*v)) for i, v in enumerate(grid))
        assert accepted(table, image).all()
    # A three-point failing mask can never occur in an affine cap slice.
    small = [c for k in range(4) for c in combinations(range(27), k)
             if not accepted(table, sum(1 << i for i in c))]
    assert len(small) == 49
    assert all(len(c) == 3 and all(sum(a) % 3 == 0 for a in zip(*(grid[i] for i in c)))
               for c in small)
    print("269269 masks verified for heredity, signed symmetry and small slices")


def audit_survivors(rows, group, add, values, table):
    assert np.all((rows[:, :5] >= 0) & (rows[:, :5] < 363))
    assert len(set(map(tuple, rows[:, :5]))) == len(rows)
    first, second = np.triu_indices(45, k=1)
    pairs = []
    for k, row in enumerate(rows):
        ids = row[:5]
        assert np.all(np.diff(ids) > 0) and extend((0,), ids, add) is not None
        images = np.sort(group[:, ids], axis=1)
        assert min(map(tuple, images)) == tuple(ids)
        x = values[ids] + 1
        good = np.ones(990, dtype=bool)
        invalid = 0
        for p, q in combinations(range(5), 2):
            a, b, c = [x[h] for h in range(5) if h != p and h != q]
            face = 3 * x[p] + x[q]
            weights = 1 << (9 * a + 3 * b + c)
            masks = np.zeros(9, dtype=np.int64)
            np.add.at(masks, face, weights)
            # Injectivity allows addition and subtraction, independently of
            # the original bitwise search. Heredity handles the other slices.
            for j in np.flatnonzero(1 - accepted(table, masks)):
                invalid += 1
                lost = weights * (face == j)
                retained = masks[j] - lost[first] - lost[second]
                good &= accepted(table, retained).astype(bool)
        assert row[5] == invalid and good.any()
        pairs.extend((k, j) for j in np.flatnonzero(good))
    assert np.array_equal(pairs, np.loadtxt("deletions", dtype=int))
    print(len(rows), "canonical frames,", len(pairs), "exact deletion pairs verified")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so all checks are enabled")
    group = np.fromfile("perm.dat", np.uint16).reshape(720, 363)
    add = np.fromfile("plus.dat", np.uint8).reshape(363, 243)
    values = np.fromfile("val.dat", np.uint8).reshape(363, 45).astype(np.int64) - 1
    table = np.fromfile("valid.bin", np.uint8)
    rows = np.loadtxt("candidates", dtype=int)
    progress = np.loadtxt("progress", dtype=np.int64)
    audit_forms(group, add, values)
    counts = burnside(group, add)
    print("Burnside orbits", *counts)
    assert np.unique(progress[:, 0]).tolist() == ROOTS
    assert np.all(np.diff(progress[:, 2:], axis=0) >= 0)
    assert counts == [len(ROOTS), len(progress), *progress[-1, 2:5]]
    assert rows.shape == (progress[-1, 5], 6)
    audit_masks(table)
    audit_survivors(rows, group, add, values, table)


if __name__ == "__main__":
    main()
