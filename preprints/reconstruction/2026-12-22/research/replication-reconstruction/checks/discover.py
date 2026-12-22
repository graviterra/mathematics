"""Graviterra · Recover a finite rational basis from exact maximum queries.

Use recover(d, observe) for nonnegative rational profiles. The callback takes
an integer word and returns one int or Fraction. The result has independent
witnesses and a transcript. See DISCOVERY.md for the proof and limitations.
For small dimensions only: facet enumeration uses all support/vertex subsets.
"""

from __future__ import annotations

import json
from collections.abc import Callable, Iterable
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm
from pathlib import Path

Word = tuple[int, ...]
Point = tuple[Fraction, ...]
Observation = Callable[[Word], Fraction | int]


def dot(p: Word, x: Point) -> Fraction:
    return sum((i * a for i, a in zip(p, x, strict=True)), Fraction(0))


def determinant(rows: tuple[Word, ...]) -> int:
    """Bareiss elimination with exact integer pivots, including empty minors."""
    if not rows:
        return 1
    n = len(rows)
    a = [list(row) for row in rows]
    sign = previous = 1
    for j in range(n - 1):
        if not a[j][j]:
            i = next((i for i in range(j + 1, n) if a[i][j]), None)
            if i is None:
                return 0
            a[j], a[i] = a[i], a[j]
            sign *= -1
        pivot = a[j][j]
        for i in range(j + 1, n):
            for k in range(j + 1, n):
                a[i][k] = (pivot * a[i][k] - a[i][j] * a[j][k]) // previous
        previous = pivot
    return sign * a[-1][-1]


def integers(row: Point) -> Word:
    n = lcm(*(x.denominator for x in row))
    return tuple(int(n * x) for x in row)


def facets(points: Iterable[Point]) -> tuple[Word, ...]:
    """All primitive facet directions of conv(points) minus the orthant."""
    vertices = sorted(points)
    d = len(vertices[0])
    out: set[Word] = set()
    for t in range(1, 1 + min(len(vertices), d)):
        for support in combinations(range(d), t):
            # Zero positions supply d-t independent downward rays. Select
            # t points whose projections on this support span a (t-1)-face.
            for base, *rest in combinations(vertices, t):
                diffs = tuple(
                    integers(tuple(v[j] - base[j] for j in support)) for v in rest
                )
                c = tuple(
                    (-1) ** i * determinant(tuple(a[:i] + a[i + 1 :] for a in diffs))
                    for i in range(t)
                )
                if not (min(c) > 0 or max(c) < 0):
                    continue
                div = gcd(*c)
                ray = [0] * d
                for i, j in enumerate(support):
                    ray[j] = abs(c[i]) // div
                p = tuple(ray)
                if p not in out:
                    h = dot(p, base)
                    if all(dot(p, v) <= h for v in vertices):
                        out.add(p)
    return tuple(sorted(out, key=lambda p: (sum(p), p)))


@dataclass(frozen=True)
class Witness:
    point: Point
    rows: tuple[Word, ...]
    weights: Word
    center: Word


@dataclass(frozen=True)
class Result:
    witnesses: tuple[Witness, ...]
    transcript: tuple[tuple[Word, Fraction], ...]

    @property
    def basis(self) -> tuple[Point, ...]:
        return tuple(w.point for w in self.witnesses)


def recover(d: int, observe: Observation) -> Result:
    """Ask only maximum-value queries, with no list or size bound as input."""
    if d < 1:
        raise ValueError("positive dimension required")
    cache: dict[Word, Fraction] = {}

    def query(p: Word) -> Fraction:
        if p not in cache:
            answer = observe(p)
            if not isinstance(answer, (int, Fraction)) or answer < 0:
                raise ValueError("need an exact nonnegative int or Fraction")
            cache[p] = Fraction(answer)
        return cache[p]

    start = (1,) * d
    bound = query(start) + 1
    found: dict[Point, Witness] = {}
    pending = [(start, Fraction(1))]
    while True:
        while pending:
            seed, allowance = pending.pop()
            p = seed
            pivot = max(range(d), key=seed.__getitem__)
            rows = [p]
            weights = [1]
            x = [Fraction(0)] * d
            for j in range(d):
                if j == pivot:
                    continue
                while True:
                    # Integer-scaled directions. The primary word is p,
                    # the new word is b=M*p+e_j, and their sum uses M*p.
                    m = 1 + (2 * bound) // allowance
                    b = tuple(m * z + int(i == j) for i, z in enumerate(p))
                    center = tuple(m * z + w for z, w in zip(p, b, strict=True))
                    left = m * query(p)
                    right = query(b)
                    gap = left + right - query(center)
                    if gap < 0:
                        raise ValueError("inconsistent maxima")
                    if not gap:
                        x[j] = right - left
                        weights = [m * w for w in weights] + [1]
                        rows.append(b)
                        allowance *= m
                        p = center
                        break
                    # Disjoint children. Retain the old rank on the first.
                    pending.append((b, min(m * allowance - bound, gap / 2)))
                    allowance = min(allowance, gap / (2 * m))
            x[pivot] = (query(seed) - dot(seed, tuple(x))) / seed[pivot]
            a = tuple(x)
            if a in found or min(a) < 0:
                raise ValueError("inconsistent profile")
            found[a] = Witness(a, tuple(rows), tuple(weights), p)
        for normal in facets(found):
            gap = query(normal) - max(dot(normal, a) for a in found)
            if gap < 0:
                raise ValueError("inconsistent facet")
            if gap > 0:
                pending.append((normal, gap))
                break
        else:
            return Result(tuple(found[a] for a in sorted(found)), tuple(cache.items()))


def certify(result: Result) -> int:
    """Check a transcript without querying the hidden list. Return facet count."""
    basis = result.basis
    answers = dict(result.transcript)
    if (
        not basis
        or len(set(basis)) != len(basis)
        or len(answers) != len(result.transcript)
    ):
        raise ValueError("empty basis or duplicate entries")
    d = len(basis[0])
    if any(not isinstance(z, (int, Fraction)) or z < 0 for x in basis for z in x):
        raise ValueError("invalid profile entries")
    if d == 0 or any(len(x) != d for x in basis):
        raise ValueError("incorrect dimension")

    def valid_word(p: Word) -> bool:
        # Numeric tuple equality alone accepts equal-valued floats.
        return (
            isinstance(p, tuple)
            and len(p) == d
            and all(type(z) is int and z >= 0 for z in p)
            and any(p)
        )

    for p, h in result.transcript:
        if (
            not isinstance(h, (int, Fraction))
            or not valid_word(p)
            or h != max(dot(p, x) for x in basis)
        ):
            raise ValueError("invalid transcript")
    for w in result.witnesses:
        if (
            len(w.rows) != d
            or any(not valid_word(row) or row not in answers for row in w.rows)
            or not determinant(w.rows)
        ):
            raise ValueError("missing independent equations")
        if (
            not valid_word(w.weights)
            or min(w.weights) <= 0
            or not valid_word(w.center)
            or w.center not in answers
        ):
            raise ValueError("missing positive center")
        if any(
            sum(w.weights[i] * w.rows[i][j] for i in range(d)) != w.center[j]
            for j in range(d)
        ):
            raise ValueError("incorrect center")
        if any(dot(p, w.point) != answers[p] for p in w.rows):
            raise ValueError("incorrect profile equations")
    normals = facets(basis)
    if any(p not in answers for p in normals):
        raise ValueError("unverified facet")
    return len(normals)


def example(
    rows: list[list[int | Fraction]], expected: Iterable[int], name: str
) -> None:
    profiles = tuple(tuple(map(Fraction, row)) for row in rows)
    target = {profiles[i] for i in expected}
    d = len(profiles[0])
    calls: list[Word] = []

    def observe(p: Word) -> Fraction:
        calls.append(p)
        return max(dot(p, a) for a in profiles)

    result = recover(d, observe)
    f = certify(result)
    k = len(target)
    if set(result.basis) != target or calls != [p for p, _ in result.transcript]:
        raise ArithmeticError("wrong reconstruction or query list")
    limit = 1 if d == 1 else f + 2 * d * k - 1
    if len(calls) > limit:
        raise ArithmeticError("query bound exceeded")
    if name:
        print(
            f"{name}: d={d} k={k} f={f} queries={len(calls)} bound={limit} longest={max(map(sum, calls))}"
        )


def test_rejections() -> None:
    """Reject rounded directions, missing data and false certificates."""
    result = recover(2, lambda p: max(3 * p[0], 5 * p[1], p[0] + 4 * p[1]))
    w, *other = result.witnesses
    bad = [
        replace(w, rows=(tuple(map(float, w.rows[0])), w.rows[1])),
        replace(w, center=tuple(map(float, w.center))),
        replace(w, weights=tuple(map(float, w.weights))),
        replace(w, weights=(0, 1)),
        replace(w, center=w.rows[0]),
        replace(w, rows=(w.rows[0], w.rows[0])),
    ]
    tests = [replace(result, witnesses=(v, *other)) for v in bad]
    tests.append(
        replace(
            result,
            transcript=tuple((p, h) for p, h in result.transcript if p != (0, 1)),
        )
    )
    tests.append(replace(result, witnesses=tuple(other)))
    for altered in tests:
        try:
            certify(altered)
        except ValueError:
            continue
        raise ArithmeticError("an invalid transcript was accepted")
    print(f"Rejected all {len(tests)} altered certificates")


def main() -> None:
    print("Graviterra | Discovery from exact maximum queries")
    test_rejections()
    example([[7], [7], [2]], [0], "one probe")
    example([[3, 4, 2], [2, 4, 0], [1, 2, 2]], [0], "dominated points")
    example([[1, 0], [0, Fraction(133, 97)], [0, 0]], [0, 1], "rational pair")
    example([[1, 0], [0, 1], [Fraction(1, 2), Fraction(1, 2)]], [0, 1], "redundant tie")
    example(
        [[4, 0, 0], [2, 5, 0], [2, 0, 5], [0, 4, 4], [3, 3, 3]],
        range(5),
        "opening example",
    )
    # For a binary family a point is indispensable exactly when it is maximal.
    total = 0
    for d in (1, 2, 3):
        grid = [list(row) for row in product((0, 1), repeat=d)]
        for mask in range(1, 1 << len(grid)):
            family = [x for i, x in enumerate(grid) if mask >> i & 1]
            keep = [
                i
                for i, a in enumerate(family)
                if not any(
                    all(x <= y for x, y in zip(a, b, strict=True)) and a != b
                    for b in family
                )
            ]
            example(family, keep, "")
            total += 1
    print(
        f"All {total} nonempty binary families in dimensions one through three verified"
    )
    for filename in ("four-probes-seven.json", "four-probes-fourteen.json"):
        table = json.loads(
            Path(__file__).with_name(filename).read_text(encoding="utf-8")
        )
        entries = [table["root"], *table["leaves"]]
        example(entries, range(len(entries)), filename)


if __name__ == "__main__":
    main()
