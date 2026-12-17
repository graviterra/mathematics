"""Exhaustive affine ternary tests on the 42-point cube templates. Python 3.11+."""

from collections import Counter
from itertools import permutations, product

Point = tuple[int, ...]
Coloring = tuple[int, ...]
T = ((0, 0), (1, 0), (0, 1))
SIGNS = (1, -1)
AXES = tuple(
    tuple(s if j == i else 0 for j in range(3)) for i in range(3) for s in SIGNS
)
CORNERS = tuple((2 * u, 2 * v, *q) for q in product(SIGNS, repeat=3) for u, v in T)
SPATIAL = {(0, 0, *(2 * x for x in q)) for q in AXES if 1 in q}
LABELS = "D123"


def heights(color: int) -> tuple[Point, ...]:
    """D is color 0. The other colors distinguish one triangle vertex."""
    if color == 0:
        return tuple((2 - 4 * u, 2 - 4 * v) for u, v in T)
    a, b = T[color - 1]
    return tuple((2 * u + 3 * a - 1, 2 * v + 3 * b - 1) for u, v in T)


def symmetry_group() -> list[tuple[Point, Coloring]]:
    """Signed spatial coordinate permutations and triangle permutations."""
    places = []
    for perm, signs in product(permutations(range(3)), product(SIGNS, repeat=3)):
        places.append(
            tuple(
                AXES.index(tuple(s * q[j] for j, s in zip(perm, signs, strict=True)))
                for q in AXES
            )
        )
    colors = [(0, *p) for p in permutations((1, 2, 3))]
    actions = list(product(places, colors))
    assert len(set(actions)) == len(actions) == 48 * 6
    return actions


def slopes() -> list[Point]:
    """Numerators of nonconstant affine rows, up to sign and translation.

    The corner differences include twice each coordinate vector. Hence the
    slopes are halves of integers. The width of a row on the 24 corner points
    is the triangle width plus the sum of the three absolute spatial numerators.
    """
    result = []
    for coeff in product(range(-2, 3), repeat=5):
        a, b, *spatial = coeff
        width = max(0, a, b) - min(0, a, b) + sum(map(abs, spatial))
        if width <= 2 and coeff > (0,) * 5:
            result.append(coeff)
    return result


def read(coeff: Point, points: tuple[Point, ...]) -> tuple[int, ...]:
    """Twice each value, with the constant term omitted."""
    return tuple(sum(a * x for a, x in zip(coeff, pt, strict=True)) for pt in points)


def readings() -> dict[Point, tuple[tuple[int, ...], ...]]:
    """Precompute values on the corners then the four choices at each axis."""
    tails = [tuple((*pair, *q) for pair in heights(c)) for q in AXES for c in range(4)]
    assert len(set(CORNERS).union(*tails)) == 24 + 6 * 4 * 3
    return {s: tuple(read(s, block) for block in [CORNERS, *tails]) for s in slopes()}


def profile(
    colors: Coloring, tables: dict[Point, tuple[tuple[int, ...], ...]]
) -> tuple[int, int]:
    """Return admissible slope directions and equivalence classes of labels."""
    rows = []
    spatial = set()
    for coeff, values in tables.items():
        # A common parity and doubled span <= 4 are necessary and sufficient.
        reference = values[0][0]
        blocks = [values[1 + 4 * i + c] for i, c in enumerate(colors)]
        if any((block[0] - reference) % 2 for block in blocks):
            continue
        row = values[0] + sum(blocks, ())
        low, high = min(row), max(row)
        if high - low > 4:
            continue
        assert all((x - low) % 2 == 0 for x in row)
        digits = tuple((x - low) // 2 for x in row)
        if (digits.count(0), digits.count(1), digits.count(2)) == (15, 12, 15):
            spatial.add(coeff)
        rows.append(digits)
    # Any affine equivalence must therefore permute the spatial readings,
    # up to complement.  This recovers the base cube without choosing axes.
    assert spatial == SPATIAL
    return len(rows), len(set(zip(*rows, strict=True)))


def predicted_classes(colors: Coloring) -> int:
    if len(set(colors)) == 1:
        return 42
    if colors.count(0) == 1:
        opposite = colors[colors.index(0) ^ 1]
        if colors.count(opposite) == 1:
            return 28
    return 14


def main() -> None:
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    actions = symmetry_group()
    tables = readings()
    assert len(tables) == 39
    print(
        f"{len(actions)} symmetry actions, {len(tables)} corner-compatible slopes up to sign"
    )
    print(
        "Order +x,-x,+y,-y,+z,-z. Rows exclude constants and identify opposite slopes."
    )
    print("Template  Orbit  Rows  Distinguished labels")
    seen = set()
    orbit_counts = Counter()
    raw_counts = Counter()
    for colors in product(range(4), repeat=6):
        if colors in seen:
            continue
        orbit = {tuple(rename[colors[i]] for i in order) for order, rename in actions}
        assert min(orbit) == colors and seen.isdisjoint(orbit)
        seen.update(orbit)
        # Test every member, without assuming invariance of the encoding.
        results = {profile(c, tables) for c in orbit}
        assert len(results) == 1
        rows, classes = results.pop()
        assert all(predicted_classes(c) == classes for c in orbit)
        orbit_counts[classes] += 1
        raw_counts[classes] += len(orbit)
        tag = "".join(LABELS[c] for c in colors)
        print(f"{tag}    {len(orbit):5} {rows:5} {classes:5}")
    assert len(seen) == 4**6
    assert raw_counts == {42: 4, 28: 288, 14: 3804}
    assert orbit_counts == {42: 2, 28: 4, 14: 48}
    for name, counts in (("Colorings", raw_counts), ("Orbits", orbit_counts)):
        print(
            f"{name}: {counts.total()} total, {counts[42]} injective, "
            f"{counts[28]} give 28 classes, {counts[14]} give 14 classes"
        )
    print("Only the three spatial slope directions have level counts (15, 12, 15).")


if __name__ == "__main__":
    main()
