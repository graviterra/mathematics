"""Separate the three lift families without their projection, by parallel chords."""

import json
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd
from pathlib import Path

from check_doubles import SITES


def direction(i, j):
    vector = tuple(y - x for x, y in zip(SITES[i], SITES[j], strict=True))
    first = next(t for t in vector if t)
    factor = gcd(*vector) * (1 if first > 0 else -1)
    return tuple(x // factor for x in vector), factor


def upper_a(heights):
    flat, tilted = Counter(), Counter()
    for i, j in combinations(range(40), 2):
        p, q = len(heights[i]), len(heights[j])
        if not p or not q:
            continue
        base, _ = direction(i, j)
        if p == q:
            flat[base] += p
        if p + q > 2:
            tilted[base] += 1
    assert (max(flat.values()), max(tilted.values())) == (15, 12)
    assert sum(len(hs) == 2 for hs in heights) == 15
    print("A: vertical 15, horizontal at most 15, other at most 12")


def counts(heights, moving):
    # Parameter x is the positive half-gap over site 33 in C.
    # A nonvertical chord has a primitive projected direction and
    # height difference per projected step equal to a + b*x.
    lines = defaultdict(Counter)
    labels = []
    for i, hs in enumerate(heights):
        if moving and i == 33:
            assert len(hs) == 2
            center = Fraction(int(hs[0]) + int(hs[1]), 2)
            labels.extend([(i, center, -1), (i, center, 1)])
        else:
            labels.extend((i, Fraction(h), 0) for h in hs)
    assert len(labels) == 42
    vertical = 0
    for (i, a, b), (j, c, d) in combinations(labels, 2):
        if i == j:
            vertical += 1
            continue
        base, factor = direction(i, j)
        lines[base][(Fraction(c - a, factor), Fraction(d - b, factor))] += 1
    assert vertical == 6
    special = set()
    for slopes in lines.values():
        for (a, b), (c, d) in combinations(slopes, 2):
            if b != d:
                x = (c - a) / (b - d)
                if x > 0:
                    special.add(x)
    generic = sum(count == 16 for slopes in lines.values() for count in slopes.values())
    for x in special:
        hits = 0
        for slopes in lines.values():
            at = Counter()
            for (a, b), n in slopes.items():
                at[a + b * x] += n
            hits += sum(n == 16 for n in at.values())
        assert hits == generic
    print(
        "C" if moving else "B",
        "positive crossings",
        len(special),
        "directions of size 16",
        generic,
    )
    return generic


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    a, b, c = json.loads(Path(__file__).with_name("witnesses.json").read_text())
    upper_a(a["values"])
    assert counts(b["values"], False) == 3
    assert counts(c["values"], True) == 2
