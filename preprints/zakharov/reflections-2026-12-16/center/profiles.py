"""Classify affine ternary readings of the four-dimensional census representatives."""

import json
from collections import Counter
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path

Point = tuple[int, ...]
Layer = tuple[Point, ...]
Reading = tuple[Point, Point]  # primitive equation, values at the ordered sites
BOX = tuple(product((-1, 0, 1), repeat=4))
VALUES = tuple(v for v in product((-1, 0, 1), repeat=5) if v > (0,) * 5)


def det(rows: Layer) -> int:
    """Integer determinant of a small square matrix."""
    if not rows:
        return 1
    return sum(
        (-1) ** j * x * det(tuple(r[:j] + r[j + 1 :] for r in rows[1:]))
        for j, x in enumerate(rows[0])
        if x
    )


def decode(mask: str, size: int) -> Layer:
    """Use the lexicographic bit convention of census.py."""
    bits = int(mask, 16)
    assert 0 < bits < 1 << len(BOX) and bits.bit_count() == size
    return tuple(p for i, p in enumerate(BOX) if bits >> i & 1)


def readings(layer: Layer) -> list[Reading]:
    """Prescribe values on a frame, solve by cofactors and test all sites."""
    rows = tuple(p + (1,) for p in layer)
    frame = next(b for b in combinations(rows, 5) if det(b))
    d = det(frame)
    # The column j of the cofactor matrix gives the weights for coefficient j.
    columns = [
        tuple(
            (-1) ** (i + j)
            * det(tuple(r[:j] + r[j + 1 :] for r in frame[:i] + frame[i + 1 :]))
            for i in range(5)
        )
        for j in range(5)
    ]
    result = []
    for prescribed in VALUES:
        if len(set(prescribed)) == 1:
            continue
        coeff = tuple(
            sum(a * b for a, b in zip(col, prescribed, strict=True)) for col in columns
        )
        numer = {p: sum(a * b for a, b in zip(p, coeff, strict=True)) for p in rows}
        assert tuple(numer[p] for p in frame) == tuple(d * t for t in prescribed)
        if not set(numer.values()) <= {-d, 0, d}:
            continue
        vals = tuple(numer[p] // d for p in rows)
        assert set(vals) == {-1, 0, 1}
        g = gcd(d, *coeff)
        # Equation q[0:4] dot x + q[4] * height = q[5].
        eq = tuple(v // g for v in (*coeff[:4], -d, -coeff[4]))
        result.append((eq, vals))
    return result


def profile(eq: Point) -> tuple[str, int]:
    """Sorted absolute normal and absolute level of the primitive equation."""
    return "".join(map(str, sorted(map(abs, eq[:5])))), abs(eq[5])


def histogram(values: Point) -> Point:
    """Identify a reading with its negative."""
    a, b, c = (values.count(v) for v in (-1, 0, 1))
    return min(a, c), b, max(a, c)


def signed_orbit(layer: Layer) -> set[Layer]:
    """All sets obtained by permuting and reflecting the four coordinates."""
    return {
        tuple(sorted(tuple(p[j] * s[j] for j in order) for p in layer))
        for order in permutations(range(4))
        for s in product((-1, 1), repeat=4)
    }


def affine_classes(
    layers: list[Layer], forms: list[list[Reading]]
) -> set[tuple[int, ...]]:
    """Identify all census orbits reached by four independent affine readings."""
    lookup = {}
    for i, layer in enumerate(layers, 1):
        for image in signed_orbit(layer):
            assert image not in lookup
            lookup[image] = i
    assert len(lookup) == {19: 3536, 20: 68}[len(layers[0])]
    classes = set()
    for i, available in enumerate(forms, 1):
        reached = set()
        for basis in combinations(available, 4):
            if det(tuple(eq[:4] for eq, _ in basis)):
                image = tuple(sorted(zip(*(v for _, v in basis), strict=True)))
                reached.add(lookup[image])
        assert i in reached
        classes.add(tuple(sorted(reached)))
    assert sum(map(len, classes)) == len(layers)
    return classes


def check_histograms(
    forms: list[list[Reading]], classes: list[tuple[int, ...]]
) -> None:
    """Test both directions of the affine-equivalence criterion."""
    signatures = [tuple(sorted(histogram(v) for _, v in row)) for row in forms]
    for group in classes:
        signature = signatures[group[0] - 1]
        matching = tuple(i for i, s in enumerate(signatures, 1) if s == signature)
        assert matching == group
        print(
            "Orbits",
            group,
            "histogram multiplicities",
            sorted(Counter(signature).items()),
        )


def main() -> None:
    if not __debug__:
        raise RuntimeError("Assertions required")
    data = json.loads(
        Path(__file__).with_name("orbits.json").read_text(encoding="utf-8")
    )
    for n in (19, 20):
        layers = [decode(mask, n) for mask in data[str(n)]]
        assert len(layers) == {19: 24, 20: 3}[n]
        forms = [readings(layer) for layer in layers]
        profiles = {profile(eq) for row in forms for eq, _ in row}
        expected = {("00011", 0), ("00111", 0), ("01111", 0)}
        if n == 19:
            expected.update((u, 1) for u in ("01112", "11111", "11112", "11122"))
        assert profiles == expected
        counts = [len(row) for row in forms]
        classes = sorted(affine_classes(layers, forms))
        print(
            n, "sites,", len(layers), "signed orbits,", len(classes), "affine classes"
        )
        assert len(classes) == {19: 8, 20: 2}[n]
        check_histograms(forms, classes)
        print("Primitive profiles", sorted(profiles))
        if n == 20:
            assert classes == [(1, 2), (3,)] and counts == [7, 7, 4]
            assert all(histogram(v) == (6, 8, 6) for row in forms for _, v in row)
            a, b, _ = layers
            assert tuple(sorted((x, y, z - y, t) for x, y, z, t in a)) == b
            assert all(
                set(row) == {tuple(-x for x in p) for p in row} for row in layers
            )
            print("Shear (x,y,z,t) -> (x,y,z-y,t) sends orbit 1 representative to 2")


if __name__ == "__main__":
    main()
