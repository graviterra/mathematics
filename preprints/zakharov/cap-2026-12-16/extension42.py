"""A 43-point ternary unit set shares at most 36 sites with each layout.

No cap assumption is placed on the extensions. Run after generating valid.bin.
"""

import sys
from collections import defaultdict
from itertools import combinations, product
from math import comb
from pathlib import Path

import numpy as np

LIMIT = 5
CODES = 3 ** np.arange(4, -1, -1)
WEIGHTS = 1 << np.arange(27)


def flats():
    # Fix three independent coordinates. Each other coordinate is a constant
    # or a signed copy of an earlier independent coordinate. This avoids
    # duplicate descriptions using different independent coordinates.
    grid = np.array(list(product((-1, 0, 1), repeat=3)))
    for free in combinations(range(5), 3):
        a, b = sorted(set(range(5)) - set(free))
        choices = []
        for j in (a, b):
            options = [np.full(27, c) for c in (-1, 0, 1)]
            for k, i in enumerate(free):
                if i < j:
                    options.extend([grid[:, k], -grid[:, k]])
            choices.append(options)
        points = np.empty((27, 5), dtype=int)
        points[:, free] = grid
        for points[:, a], points[:, b] in product(*choices):
            yield (points + 1) @ CODES


def allowed(table, m):
    return ((table[m >> 3] >> (m & 7)) & 1).astype(bool)


def conflicts(base, planes, table):
    # Each conflict is a failing slice when just one outside site is added.
    position = np.full(243, -1, dtype=int)
    position[base] = np.arange(42)
    members = position[planes] >= 0
    masks = members @ WEIGHTS
    assert allowed(table, masks).all()
    bad = ~members & ~allowed(table, masks[:, None] | WEIGHTS)
    result = {int(p): [] for p in np.flatnonzero(position < 0)}
    for i, j in zip(*np.nonzero(bad)):
        p = int(planes[i, j])
        entries = [(1 << int(position[planes[i, h]]), 1 << int(h))
                   for h in np.flatnonzero(members[i])]
        result[p].append((int(masks[i] | WEIGHTS[j]), entries))
    return result


def repairs(slices, table):
    # If a slice still fails, some surviving original point in that slice
    # must go. Once it passes, further deletions preserve its validity.
    slices.sort(key=lambda pair: len(pair[1]))
    visited = set()

    def search(gone, start):
        if gone in visited:
            return
        visited.add(gone)
        for i in range(start, len(slices)):
            mask, entries = slices[i]
            left = mask - sum(w for bit, w in entries if bit & gone)
            if not (int(table[left >> 3]) >> (left & 7)) & 1:
                if gone.bit_count() < LIMIT:
                    for bit, _ in entries:
                        if not bit & gone:
                            yield from search(gone | bit, i)
                return
        yield gone

    return search(0, 0)


def eligible(base, planes, table):
    # For every deletion set record all individually admissible new sites.
    by_deletion = defaultdict(int)
    for p, slices in conflicts(base, planes, table).items():
        for gone in repairs(slices, table):
            remaining = [1 << a for a in range(42) if not gone >> a & 1]
            for extra in range(LIMIT + 1 - gone.bit_count()):
                for choice in combinations(remaining, extra):
                    by_deletion[gone | sum(choice)] |= 1 << p
    return by_deletion


def check(base, planes, table):
    joint = [0] * (LIMIT + 1)
    for gone, choices in eligible(base, planes, table).items():
        d = gone.bit_count()
        assert d >= 2  # Also excludes a single exchange at fixed size 42.
        if choices.bit_count() <= d:
            continue
        outside = [i for i in range(243) if choices >> i & 1]
        kept = [x for j, x in enumerate(base) if not gone >> j & 1]
        relevant = planes[np.isin(planes, outside).any(axis=1)]
        additions = np.array(list(combinations(outside, d + 1)))
        joint[d] += len(additions)
        occupied = np.zeros((len(additions), 243), dtype=bool)
        occupied[:, kept] = True
        occupied[np.arange(len(additions))[:, None], additions] = True
        assert np.all(occupied.sum(1) == 43)
        assert not allowed(table, occupied[:, relevant] @ WEIGHTS).all(1).any()
    return joint


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("layouts.txt")
    layouts = np.loadtxt(path, dtype=int).reshape(8, 42, 5)
    table = np.fromfile("valid.bin", np.uint8)
    assert len(table) == 1 << 24
    planes = np.array(list(flats()))
    assert planes.shape == (370, 27)
    assert len(set(map(tuple, np.sort(planes)))) == len(planes)
    totals = np.zeros(LIMIT + 1, dtype=int)
    for x in layouts:
        base = (x + 1) @ CODES
        assert len(set(base)) == 42 and np.abs(x).max() <= 1
        totals += check(base, planes, table)
    print("43-point choices by deletions", *(8*comb(42, d)*comb(201, d+1)
                                             for d in range(LIMIT + 1)))
    print("Requiring joint slice checks", *totals)
    print("No 43-point ternary extension retains 37 or more sites")


if __name__ == "__main__":
    main()
