"""Check missing-corner triangle projections for three layers with a middle eight.

Python 3.10+ standard library only. See MISSING_CORNERS.md for the hypotheses.
"""

from collections.abc import Iterator
from itertools import combinations_with_replacement, product

Site = tuple[int, int, int]
Layer = tuple[Site, ...]
Axes = range(3)


def tables(total: int, size: int) -> Iterator[Layer]:
    """Enumerate site multisets passing the line and coordinate-plane caps."""
    sites = [(i, j, total - i - j)
             for i in range(total + 1) for j in range(total - i + 1)]
    for layer in combinations_with_replacement(sites, size):
        if any(layer.count(site) > 2 for site in sites):
            continue
        if any(sum(site[i] == level for site in layer) > 4
               for i in Axes for level in range(total + 1)):
            continue
        if size == 9 and not divisible_sums(layer):
            continue
        yield layer


def divisible_sums(layer: Layer) -> bool:
    """The nine-point prism identity implies this for any integral readings."""
    return all(sum(site[i] for site in layer) % 3 == 0 for i in Axes)


def missing(layer: Layer) -> bool:
    """For a nonnegative layer of sum two, a coordinate equal to two marks a corner."""
    return any(all(site[i] != 2 for site in layer) for i in Axes)


def sides(layer: Layer) -> tuple[Layer, ...]:
    """Group the labels on the three side hyperplanes, retaining multiplicity."""
    return tuple(tuple(site for site in layer if site[i] == 0) for i in Axes)


def survives(a: tuple[Layer, ...], x: tuple[Layer, ...], b: tuple[Layer, ...]) -> bool:
    """Apply the three hyperplane caps and, at equality, the prism identity."""
    for left, middle, right in zip(a, x, b, strict=True):
        plane = left + middle + right
        if len(plane) > 9:
            return False
        if len(plane) == 9:
            if (len(middle) + 2 * len(right)) % 3:
                return False
            if not divisible_sums(plane):
                return False
    return True


def main() -> None:
    """Recheck tabulated counts and fail on any surviving triple of multisets."""
    centers = [sides(x) for x in tables(2, 8) if missing(x)]
    print("n   A    X     B   triples   survivors")
    for n, expected_a, expected_b in [(4, 6, 242), (5, 3, 3126), (6, 1, 3267)]:
        left = [sides(a) for a in tables(1, n)]
        right = [sides(b) for b in tables(3, 13 - n)]
        counts = len(left), len(centers), len(right)
        if counts != (expected_a, 15, expected_b):
            raise RuntimeError(f"Unexpected counts at n={n}: {counts}")
        tested = 0
        for a, x, b in product(left, centers, right):
            tested += 1
            if survives(a, x, b):
                raise RuntimeError(f"Surviving side tables at n={n}: {(a, x, b)!r}")
        print(f"{n} {len(left):3} {len(centers):4} {len(right):5} {tested:9} {0:11}")


if __name__ == "__main__":
    main()
