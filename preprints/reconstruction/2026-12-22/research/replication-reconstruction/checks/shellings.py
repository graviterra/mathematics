"""Graviterra. Exact checks for the generalized shelling notes.

Run with python3 -SB shellings.py from this directory, without -O.
All positions, convex certificates and separators are checked using integers.
"""

import sys
from collections import defaultdict
from collections.abc import Iterator
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd

from verify import BITS, FOUR, Closure, anti_exchange, closure, contained

Vector = tuple[int, ...]
Point = tuple[int, int]


def members(mask: int) -> list[int]:
    return [i for i in BITS if mask & i]


def add(vectors: list[Vector]) -> Vector:
    return tuple(map(sum, zip(*vectors, strict=True)))


def scale(a: int, v: Vector) -> Vector:
    return tuple(a * x for x in v)


def flags(c: Closure) -> dict[int, list[int]]:
    """One chain through each closed set, given by its sequence of labels."""
    result = {}
    for order in permutations(BITS):
        initial = [sum(order[:i]) for i in range(5)]
        if all(c[a] == a for a in initial):
            for a in initial:
                result[a] = list(order)
    assert set(result) == {a for a in FOUR if c[a] == a}
    return result


def audit_split(c: Closure, orders: dict[int, list[int]], left: int) -> tuple[int, int]:
    roots = [
        (t, x)
        for t in FOUR
        for x in members(c[t] & ~t)
        if all(not (x & c[t ^ i]) for i in members(t))
    ]
    adjacent: dict[int, set[tuple[int, int]]] = defaultdict(set)
    for t, x in roots:
        adjacent[t & left].add((x, t & ~left))
    records = sorted(set().union(*adjacent.values()))
    m = len(records)
    d = 4 + m
    factor = d + 1
    units = [tuple(int(i == j) for i in range(d)) for j in range(d)]
    p = dict(zip(BITS, units[:4], strict=True))
    tags = dict(zip(records, units[4:], strict=True))
    zero = (0,) * d
    q = {
        u: add([scale(-1, p[i]) for i in members(u)] + [tags[j] for j in nbrs])
        for u, nbrs in adjacent.items()
    }
    r = {
        (x, v): add(
            [scale(factor, p[x]), scale(-1, tags[x, v])]
            + [scale(-1, p[i]) for i in members(v)]
        )
        for x, v in records
    }
    s = {j: scale(-1, tags[j]) for j in records}
    aux = {zero, *q.values(), *r.values(), *s.values()}
    assert len(aux) <= 1 + 2 ** left.bit_count() + 2 * m

    # Verify a convex certificate for every required addition on every input.
    added = 0
    excluded = 0
    for a in FOUR:
        for x in members(c[a] & ~a):
            t = next(t for t, y in roots if y == x and contained(t, a))
            u, j = t & left, (x, t & ~left)
            terms = [q[u], r[j]] + [s[h] for h in adjacent[u] if h != j]
            assert set(terms) <= aux
            terms.extend(p[i] for i in members(t))
            terms.extend([zero] * (factor - len(terms)))
            assert len(terms) == factor and add(terms) == scale(factor, p[x])
            added += 1
        if c[a] == a:
            order = orders[a]
            base = 1 + max(1, m * factor)
            g = {i: base**k for k, i in enumerate(order)}
            linear = tuple(g[i] for i in BITS) + tuple(
                0 if any(g[i] > g[x] for i in members(v)) else factor * g[x]
                for x, v in records
            )
            assert all(
                sum(x * y for x, y in zip(pt, linear, strict=True)) <= 0 for pt in aux
            )
            assert min(g.values()) > 0
            assert max((g[i] for i in members(a)), default=0) < min(
                (g[i] for i in members(15 ^ a)), default=base**4
            )
        # The checked separator for c[a] works against a as well.
        excluded += (15 ^ c[a]).bit_count()
    assert added + excluded == 32
    return added, excluded


def check_auxiliary() -> None:
    geometries = added = excluded = 0
    for mask in range(1 << 14):
        sets = {0, 15} | {i + 1 for i in range(14) if mask & (1 << i)}
        if any(a & b not in sets for a, b in combinations(sets, 2)):
            continue
        c = closure(sorted(sets))
        if not anti_exchange(c):
            continue
        geometries += 1
        orders = flags(c)
        for left in FOUR:
            yes, no = audit_split(c, orders, left)
            added += yes
            excluded += no
    assert geometries == 485
    print(f"{geometries} convex geometries with all 16 ordered splits each")
    print(f"{added} additions and {excluded} nonmemberships certified")


def area(a: Point, b: Point, c: Point) -> int:
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def hull(points: list[Point], mask: int) -> int:
    """Labels in the ordinary convex hull by triangles and closed segments."""
    selected = [v for i, v in enumerate(points) if mask & (1 << i)]
    result = mask
    for i, z in enumerate(points):
        if mask & (1 << i):
            continue
        for a, b in combinations(selected, 2):
            if area(a, b, z) == 0 and all(
                min(x, y) <= t <= max(x, y) for x, y, t in zip(a, b, z, strict=True)
            ):
                result |= 1 << i
                break
        else:
            for a, b, c in combinations(selected, 3):
                orient = area(a, b, c)
                if orient and all(
                    orient * t >= 0
                    for t in (area(a, b, z), area(b, c, z), area(c, a, z))
                ):
                    result |= 1 << i
                    break
    return result


def subsets(mask: int) -> Iterator[int]:
    part = mask
    while part:
        yield part
        part = (part - 1) & mask
    yield 0


def check_chart(points: list[Point], labels: int, q: int, ordinary: list[int]) -> None:
    qx, qy = points[q.bit_length() - 1]
    relative = {
        1 << i: (x - qx, y - qy) for i, (x, y) in enumerate(points) if labels & (1 << i)
    }
    # The extreme rays of a two-dimensional separating cone are perpendicular
    # to grid differences. A sum of their primitive vectors fits this box.
    u, v = next(
        (u, v)
        for u, v in product(range(-6, 7), repeat=2)
        if all(u * x + v * y > 0 for x, y in relative.values())
    )
    table = {
        i: (Fraction(v * x - u * y, u * x + v * y), Fraction(-1, u * x + v * y))
        for i, (x, y) in relative.items()
    }
    ordered = sorted(table, key=table.get)
    assert len({x for x, _ in table.values()}) == len(table)
    for a in subsets(labels):
        actual = a
        for i, j, k in combinations(ordered, 3):
            if a & i and a & k and not a & j:
                x, y = table[j]
                l, b = table[i]
                r, t = table[k]
                if y * (r - l) <= b * (r - x) + t * (x - l):
                    actual |= j
        assert actual == (ordinary[a | q] & labels)


def check_plane() -> None:
    for mask in range(256):
        assert list(subsets(mask)) == [a for a in range(mask, -1, -1) if a & mask == a]
    points = list(product(range(4), range(3)))
    full = (1 << len(points)) - 1
    ordinary = [hull(points, a) for a in range(full + 1)]
    seen = set()
    configurations = reductions = 0
    for aux in range(1, full + 1):
        available = full ^ ordinary[aux]
        if available.bit_count() < 3:
            continue
        for labels in subsets(available):
            if labels.bit_count() < 3:
                continue
            if any(
                (ordinary[aux | (1 << i)] & labels) != (1 << i)
                for i in range(len(points))
                if labels & (1 << i)
            ):
                continue
            configurations += 1
            for j in range(len(points)):
                q = 1 << j
                if not (q & ordinary[aux]):
                    continue
                for a in subsets(labels):
                    assert ((ordinary[aux | a] ^ ordinary[q | a]) & labels) == 0
                reductions += 1
                if not (q & ordinary[labels]) and (labels, q) not in seen:
                    check_chart(points, labels, q, ordinary)
                    seen.add((labels, q))
    print(f"{configurations} planar shellings on the four-by-three grid")
    print(f"{reductions} replacements with one auxiliary point")
    print(f"{len(seen)} distinct separated charts checked on every subset")


def det(columns: tuple[Vector, ...]) -> int:
    if len(columns) == 1:
        return columns[0][0]
    return sum(
        (-1) ** i * v[0] * det(tuple(w[1:] for j, w in enumerate(columns) if j != i))
        for i, v in enumerate(columns)
    )


def lifted_supports(points: list[Vector], z: int) -> set[int]:
    """Find all independent certificates using labels other than z and two auxiliaries."""
    others = [i for i in range(10) if i != z]
    masks = set()
    full_rank = False
    for basis in combinations(others, 4):
        columns = tuple(points[i] for i in basis)
        denominator = det(columns)
        if not denominator:
            continue
        full_rank = True
        # Every independent certificate extends to a basis with zero padding.
        mask = 0
        for j, i in enumerate(basis):
            numerator = det(columns[:j] + (points[z],) + columns[j + 1 :])
            if denominator * numerator < 0:
                break
            if numerator and i < 8:
                mask |= 1 << i
        else:
            masks.add(mask)
    assert full_rank
    return masks


def check_separation() -> None:
    """SEPARATION.md. Check the planar data, order obstruction and separated lift."""
    a = [(10, 0), (10, 20), (-20, 10), (-20, -10), (10, -20)]
    b = [(2, 2), (-1, 3), (-4, 0)]
    planar = a + b + [(0, 0)]
    closed = [hull(planar, s | 256) & 255 for s in range(256)]
    assert all(closed[1 << i] == 1 << i for i in range(8))
    entries = [
        [(6, 6), (3, 9), (36, 12)],
        [(6, 6), (30, 18), (14, 10)],
        [(6, 6), (8, 16), (16, 8)],
    ]
    for i, row in enumerate(entries):
        pairs = [(i, i + 1), ((i - 1) % 5, i + 1), (i, i + 2)]
        for (u, v), (j, k) in zip(row, pairs, strict=True):
            assert min(u, v) > 0 and u + v <= 60
            assert add([scale(u, a[j]), scale(v, a[k])]) == scale(60, b[i])
            assert closed[(1 << j) | (1 << k)] & (1 << (5 + i))

    for pos in permutations(range(5)):
        assert not all(
            max(pos[i - 1], pos[i]) < min(pos[i + 1], pos[i + 2])
            or min(pos[i - 1], pos[i]) > max(pos[i + 1], pos[i + 2])
            for i in range(3)
        )

    # Homogeneous integer columns use the last entry as a positive denominator.
    lifted = []
    for x, y in a + b:
        h = max(abs(x), abs(y))
        assert 0 < h < 40
        lifted.append((40 * x, 40 * y, h, 40 - h))
    lifted.extend([(0, 0, 0, 1), (0, 0, -1, 1)])
    supports = [lifted_supports(lifted, z) for z in range(8)]
    for s, expected in enumerate(closed):
        found = s
        for z, masks in enumerate(supports):
            if any(t & s == t for t in masks):
                found |= 1 << z
        assert found == expected
    print("8 labels, 9 pair certificates, 120 excluded orders, 256 lifted closures")


def check_dimensions() -> None:
    """SEPARATION.md Section 3. Compare coefficient lists modulo the all-ones relation."""
    dimensions = [*range(2, 35), 49, 64, 99, 100, 199, 256]
    count = 0
    for d in dimensions:
        big = 2 * d + 5
        scale_factor = 2 * d * big + 1
        indices = range(d + 1)
        x = list(indices)
        y = [int(j == 1) - int(j == d) for j in indices]
        helpers = [
            [
                0 if j == i else 1 if j == i + 1 else 3 if j == i + 2 else big
                for j in indices
            ]
            for i in range(d)
        ]
        c = [1, 3] + [big] * (d - 2) + [0]
        outer = [[int(j == i) for j in indices] for i in indices]
        rays = set()
        for v in [*outer, x, y, *helpers, c]:
            low = min(v)
            z = [a - low for a in v]
            divisor = gcd(*z)
            assert divisor > 0
            rays.add(tuple(a // divisor for a in z))
        assert len(rays) == 2 * d + 4

        def check_basis(
            stem: list[int],
            omit: tuple[int, ...],
            extra: list[int] | None = None,
            limit: int = scale_factor,
        ) -> None:
            if extra is None:
                (i,) = omit
                assert stem[i] == 0 and all(a > 0 for j, a in enumerate(stem) if j != i)
                assert sum(stem) < limit
                return
            i, j = omit
            # Distinct omitted entries certify independence. Recover the
            # coefficient of the extra vector by subtraction.
            assert abs(extra[i] - extra[j]) == 1
            t = (stem[i] - stem[j]) // (extra[i] - extra[j])
            constant = stem[i] - t * extra[i]
            residual = [a - constant - t * b for a, b in zip(stem, extra, strict=True)]
            assert t > 0 and sum(residual) + t < limit
            assert residual[i] == residual[j] == 0
            assert all(a > 0 for h, a in enumerate(residual) if h not in omit)

        for i, b in enumerate(helpers):
            check_basis(b, (i,))
            check_basis(b, (i, i + 1), x)
            count += 2
            if i <= d - 2:
                check_basis(b, (i + 1, i + 2), x)
                count += 1
        check_basis(helpers[0], (0, 1), y)
        check_basis(c, (d,))
        check_basis(c, (d, 0), y)
        check_basis(c, (0, 1), y)
        count += 4
    print(f"{len(dimensions)} dimensions, {count} full-size stem certificates")


if __name__ == "__main__":
    if not __debug__ or sys.flags.optimize:
        raise RuntimeError("Run with assertions enabled")
    print("Graviterra | Generalized convex shellings")
    check_auxiliary()
    check_plane()
    check_separation()
    check_dimensions()
