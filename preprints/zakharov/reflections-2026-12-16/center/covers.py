"""Verify flat covers of five-dimensional ternary halfspaces by integer arithmetic."""

import json
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

import numpy as np
from cosets import disjoint_triples, sites

GRID = list(product((-1, 0, 1), repeat=5))
SCALE = 10_000_000
CAPS = (1, 2, 4, 9, 20)
SPLIT = ((0, 0, 1, 1, 1), (0, 1, 2, 3, 4))


def minors(first, a, b, c, omitted):
    """Signed determinant after deleting one column from four rows."""
    columns = [j for j in range(5) if j != omitted]
    total = np.zeros(len(a), dtype=np.int64)
    for position, j in enumerate(columns):
        if not first[j]:
            continue
        r, s, t = [k for k in columns if k != j]
        total += first[j] * (-1)**position * (
            a[:, r] * (b[:, s]*c[:, t] - b[:, t]*c[:, s])
            + a[:, s] * (b[:, t]*c[:, r] - b[:, r]*c[:, t])
            + a[:, t] * (b[:, r]*c[:, s] - b[:, s]*c[:, r])
        )
    return total


def normals():
    """Fix the first vector by signed permutations. Row signs are immaterial."""
    triples = np.array(list(combinations(range(121), 3)))
    a, b, c = np.array(GRID, dtype=np.int64)[triples.T]
    result = set()
    for n in range(1, 6):
        first = (0,)*(5-n) + (1,)*n
        raw = np.stack([minors(first, a, b, c, j) for j in range(5)], axis=1)
        forms = np.sort(np.abs(raw), axis=1)
        forms = forms[forms[:, 4] != 0]
        forms //= np.gcd.reduce(forms, axis=1)[:, None]
        result.update(tuple(map(int, v)) for v in np.unique(forms, axis=0))
    return sorted(result)


def supports(w):
    yield ()
    for size in range(2, 6):
        seen = set()
        for support in combinations(range(5), size):
            key = tuple(w[i] for i in support)
            if key not in seen:
                yield support
                seen.add(key)


def dimension(ids):
    origin = GRID[ids[0]]
    rows = [[x-y for x, y in zip(GRID[i], origin)] for i in ids[1:]]
    rank = 0
    for j in range(5):
        pivot = next((v for v in rows if v[j]), None)
        if pivot is not None:
            rank += 1
            rows = [[pivot[j]*x - v[j]*y for x, y in zip(v, pivot)] for v in rows]
    return rank


def flat(record):
    cap, code = record
    mask = int(code, 16)
    assert 0 < mask < 1 << len(GRID)
    ids = [i for i in range(len(GRID)) if mask >> i & 1]
    assert type(cap) is int and cap in CAPS and dimension(ids) <= CAPS.index(cap)
    return cap, ids


def verify(w, support, split, cover, flats):
    load = [0]*len(GRID)
    cost = SCALE if split == 1 else 0
    for j, weight in cover:
        assert type(j) is int and 0 <= j < len(flats)
        assert type(weight) is int and weight > 0
        cap, ids = flats[j]
        if split == 1 and 169 in ids:
            cap -= 1
        cost += weight * cap
        for i in ids:
            load[i] += weight
    for i, point in enumerate(GRID):
        if split is not None and i == 169:
            continue
        if sum(x*y for x, y in zip(w, point)) < 0:
            continue
        if sum(point[k] for k in support) % 2 == 0:
            assert load[i] >= SCALE, (w, support, split, i)
    assert cost < SCALE * (43 if support else 52)
    return cost // SCALE


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    data, rows = json.loads(Path(__file__).with_name("covers5.json").read_text())
    flats = list(map(flat, data))
    cases = {}
    for w, support, cover in rows:
        cases.setdefault((tuple(w), tuple(support)), []).append(cover)
    forms = normals()
    assert len(forms) == 125
    counts = Counter()
    maxima = Counter()
    for w in forms:
        for support in supports(w):
            key = (w, support)
            branches = (0, 1) if key == SPLIT else (None,)
            for split, cover in zip(branches, cases.pop(key), strict=True):
                cap = verify(w, support, split, cover, flats)
                size = len(support)
                counts[size] += 1
                maxima[size] = max(maxima[size], cap)
    assert not cases
    print(len(forms), "normals,", len(flats), "flat masks,", len(rows), "covers")
    for size in sorted(counts):
        print("Parity support", size, "covers", counts[size], "maximum floor", maxima[size])
    for w in combinations_with_replacement((1, 2), 5):
        points = sites(w, 5, 0)
        loss = disjoint_triples(points)
        assert len(points) - loss <= 42
        print("Modulus 5, target 0", w, len(points), "sites,", loss, "disjoint triples")


if __name__ == "__main__":
    main()
