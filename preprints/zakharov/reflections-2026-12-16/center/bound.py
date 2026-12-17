"""Check weighted covers with arbitrary-precision integer costs and exact layer lists."""

import json
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import permutations
from pathlib import Path

import numpy as np

from census import BOX, bit_indices, orbit, orbit_maps, three
from covers import GRID, normals

HERE = Path(__file__).resolve().parent
FULL = (1 << 243) - 1
CAP = (1, 2, 4, 9, 20)


def catalog():
    rows = json.loads((HERE / "orbits.json").read_text())
    maps = list(orbit_maps(BOX, 4))
    masks = {
        int(n): set().union(*(orbit(int(x, 16), maps) for x in block))
        for n, block in rows.items()
    }
    assert {i: len(s) for i, s in masks.items()} == {19: 3536, 20: 68}
    assert all(m.bit_count() == k for k, s in masks.items() for m in s)
    return masks


def pivot_columns(ids):
    origin = GRID[ids[0]]
    rows = [[a - b for a, b in zip(GRID[j], origin)] for j in ids[1:]]
    columns = []
    for c in range(5):
        pivot = next((r for r in rows if r[c]), None)
        if pivot:
            columns.append(c)
            rows = [[pivot[c] * a - r[c] * b for a, b in zip(r, pivot)] for r in rows]
    return columns


def project(ids, columns, required):
    available = forced = 0
    for i in ids:
        index = 0
        for j in columns:
            index = 3 * index + GRID[i][j] + 1
        assert not (available >> index) & 1
        available |= 1 << index
        if required >> i & 1:
            forced |= 1 << index
    return available, forced


def make_capacity(small, large, counts):
    best = np.zeros(1 << 27, dtype=np.uint8)
    best[small] = np.array([int(x).bit_count() for x in small])
    for k in range(27):
        cube = best.reshape(-1, 2, 1 << k)
        np.maximum(cube[:, 1], cube[:, 0], out=cube[:, 1])
    by_size = {k: small[best[small] == k] for k in range(1, 10)}

    @cache
    def verify(mask, cost, fixed):
        ids = list(bit_indices(mask))
        columns = pivot_columns(ids)
        d = len(columns)
        assert d <= 4
        if CAP[d] <= cost:
            return
        if d <= 3:
            columns += [j for j in range(5) if j not in columns][: 3 - d]
            allowed, need = project(ids, columns, fixed)
            if best[allowed] <= cost:
                return
            counts["forced three-flat checks"] += 1
            for k in range(cost + 1, int(best[allowed]) + 1):
                candidates = by_size[k]
                assert not np.any(
                    ((candidates & allowed) == candidates)
                    & ((candidates & need) == need)
                ), (hex(mask), cost, hex(fixed))
        else:
            assert cost >= 18
            allowed, need = project(ids, columns, fixed)
            for n in range(cost + 1, 21):
                assert not any(
                    h & allowed == h and h & need == need for h in large[n]
                ), (hex(mask), cost)

    return verify


def permuted(m, g):
    return sum(1 << g[i] for i in bit_indices(m))


def layer_options(eligible, layer, large):
    assert not layer & ~eligible
    ids = list(bit_indices(layer))
    columns = pivot_columns(ids)
    assert len(columns) == 4
    available, _ = project(ids, columns, 0)
    lookup = [None] * 81
    for j in ids:
        lookup[BOX.index(tuple(GRID[j][k] for k in columns))] = j
    return {
        permuted(p, lookup)
        for block in large.values()
        for p in block
        if p & available == p
    }


def check_cover(records, free, fixed, conditional, verify, counts):
    if len(records) == 3 and type(records[0]) is int:
        j, left, right = records
        assert 0 <= j < len(GRID) and free >> j & 1
        counts["point splits"] += 1
        bit = 1 << j
        return max(
            check_cover(left, free ^ bit, fixed, conditional, verify, counts),
            check_cover(right, free ^ bit, fixed | bit, conditional, verify, counts),
        )
    cost = 0
    load = [0] * 243
    assert not fixed & free
    for raw, cap, weight in records:
        mask = int(raw, 16)
        assert 0 < mask <= FULL and not mask & ~(free | fixed)
        assert type(cap) is int and 1 <= cap <= 20
        assert type(weight) is int and weight > 0
        if cap != 18 or mask not in conditional:
            verify(mask, cap, fixed & mask)
        residual = cap - (mask & fixed).bit_count()
        assert residual >= 0
        cost += residual * weight
        for j in bit_indices(mask & free):
            load[j] += weight
    minimum = min(load[j] for j in bit_indices(free))
    assert minimum > 0
    numerator = cost + fixed.bit_count() * minimum
    assert numerator < 47 * minimum, (numerator, minimum, hex(fixed))
    counts["covers"] += 1
    return Fraction(numerator, minimum)


def check_case(w, main, splits, verify, large, counts):
    eligible = sum(
        1 << i for i, v in enumerate(GRID) if sum(a * b for a, b in zip(v, w)) >= 0
    )
    group = [
        [GRID.index(tuple(x[j] for j in p)) for x in GRID]
        for p in permutations(range(5))
        if [w[j] for j in p] == w
    ]
    low = set()
    values = []
    for raw, proofs in splits:
        layer = int(raw, 16)
        assert 0 < layer <= FULL
        expected = layer_options(eligible, layer, large)
        assert expected
        low.update(permuted(layer, g) for g in group)
        stable = [g for g in group if permuted(layer, g) == layer]
        checked = set()
        for code, cover in proofs:
            fixed = int(code, 16)
            assert fixed in expected
            checked.update(permuted(fixed, g) for g in stable)
            values.append(
                check_cover(cover, eligible ^ layer, fixed, set(), verify, counts)
            )
        assert checked == expected
        counts["layer splits"] += 1
        counts["high layers before symmetry"] += len(checked)
    values.append(check_cover(main, eligible, 0, low, verify, counts))
    return max(values)


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    data = json.loads((HERE / "bound.json").read_text())
    assert len(data) == 125 and [tuple(w) for w, _, _ in data] == normals()
    large = catalog()
    _, small = three()
    counts = Counter()
    verify = make_capacity(small, large, counts)
    peak = max(
        (check_case(w, main, splits, verify, large, counts), w)
        for w, main, splits in data
    )
    print(len(data), "halfspaces")
    for key in sorted(counts):
        print(counts[key], key)
    print("Largest cost", peak[0], "at", peak[1])
    print("Integer bound", int(peak[0]))


if __name__ == "__main__":
    main()
