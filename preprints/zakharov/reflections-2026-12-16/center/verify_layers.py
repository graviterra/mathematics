"""Check sufficiency of every orbit representative by coordinate faces and center."""

import json
from itertools import product
from pathlib import Path

from census import BOX, bit_indices, orbit, orbit_maps, three
from half import normals
from transverse import templates

INDEX = {point: j for j, point in enumerate(BOX)}


def acceptable(mask, valid, forms):
    sites = [BOX[i] for i in bit_indices(mask)]
    # Any target on a coordinate face must use only points of the face.
    for i in range(4):
        for t in (-1, 1):
            sub = sum(
                1 << (9 * x + 3 * y + z + 13)
                for x, y, z in (p[:i] + p[i + 1 :] for p in sites if p[i] == t)
            )
            assert valid[sub]
    # The only remaining target is the origin.
    for v in product((0, 1), repeat=4):
        if all(sum(a * b for a, b in zip(p, v)) % 2 for p in sites):
            return "odd"
    for v in forms:
        h = [sum(a * b for a, b in zip(p, v)) for p in sites]
        if min(h) < 0:
            continue
        i = next(j for j, u in enumerate(v) if abs(u) == 1)
        face = [p[:i] + p[i + 1 :] for p, k in zip(sites, h) if k == 0]
        assert valid[sum(1 << (9 * x + 3 * y + z + 13) for x, y, z in face)]
        return "support"
    raise AssertionError(mask)


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    from collections import Counter
    from itertools import permutations

    valid, _ = three()
    groups = list(orbit_maps(BOX, 4))
    rows = json.loads(Path(__file__).with_name("orbits.json").read_text())
    types = normals(BOX)
    assert len(types) == 12 and all(1 in t for t in types)
    forms = sorted(
        {
            tuple(x * y for x, y in zip(p, s))
            for v in types
            for p in permutations(v)
            for s in product((-1, 1), repeat=4)
        }
    )
    for size, entries in rows.items():
        stats = Counter(acceptable(int(t, 16), valid, forms) for t in entries)
        print(size, "orbits checked", sorted(stats.items()))
    reps = {
        min(orbit(sum(1 << INDEX[tuple(p)] for p in layer), groups))
        for layer in templates()
    }
    assert reps == {int(t, 16) for t in rows["20"]}
    print("Twenty-point templates match exactly")


if __name__ == "__main__":
    main()
