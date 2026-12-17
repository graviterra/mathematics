"""Check a uniform pair and four-term obstruction over the ternary four-cube."""

import json
from collections import Counter
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path

GRID = tuple(product((-1, 0, 1), repeat=4))
BIT = {v: 1 << i for i, v in enumerate(GRID)}


def orbit(points):
    """All masks under signed coordinate permutations."""
    return {
        sum(BIT[tuple(a * v[j] for a, j in zip(sign, perm))] for v in points)
        for perm in permutations(range(4))
        for sign in product((-1, 1), repeat=4)
    }


def pair_sums(points):
    return {tuple(x + y for x, y in zip(a, b))
            for a, b in combinations_with_replacement(points, 2)}


def exceptions(points):
    """Indices of outside sites q with no u satisfying 2u in 2D, 5u-q in 4D."""
    two = pair_sums(points)
    four = pair_sums(two)
    centers = [u for u in GRID if tuple(2 * x for x in u) in two]
    return [i for i, q in enumerate(GRID)
            if q not in points and not any(
                tuple(5 * x - y for x, y in zip(u, q)) in four for u in centers)]


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    data = json.loads(Path(__file__).with_name("orbits.json").read_text(encoding="utf-8"))
    assert set(data) == {"19", "20"}
    for n, total, expected in ((19, 3536, {0: 10, 1: 10, 2: 4}), (20, 68, {0: 3})):
        counts = Counter()
        seen = set()
        print("Doubled sites", n)
        for record in data[str(n)]:
            mask = int(record, 16)
            points = {v for v in GRID if mask & BIT[v]}
            assert len(points) == n
            masks = orbit(points)
            assert mask == min(masks) and seen.isdisjoint(masks)
            seen.update(masks)
            outside = exceptions(points)
            print(record, "orbit size", len(masks), "remaining indices", outside)
            counts[len(outside)] += 1
        assert counts == expected and len(seen) == total
        bound = 2 * n + max(counts)
        assert bound == 40
        print(len(seen), "masks, (remaining sites, orbits)", sorted(counts.items()))
        print("Maximum allowed by the test", bound)


if __name__ == "__main__":
    main()
