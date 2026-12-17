"""Integral certificates for the six-conflict tetrahedron. Python 3.10+."""

from collections import Counter
from collections.abc import Iterable, Iterator
from itertools import combinations, product
from typing import NamedTuple

Point = tuple[int, int, int, int]
AXES = range(4)


def add(p: Point, q: Point) -> Point:
    """Add two points in homogeneous barycentric coordinates."""
    return (p[0] + q[0], p[1] + q[1], p[2] + q[2], p[3] + q[3])


def point(i: int, high: int, low: int) -> Point:
    """Put high in the chosen coordinate, low in all others."""
    x = [low] * 4
    x[i] = high
    return (x[0], x[1], x[2], x[3])


SITES = tuple(point(i, 1, 0) for i in AXES)
ENDS = {
    (i, j): add(point(i, 2, 0), point(j, -1, 0)) for i in AXES for j in AXES if i != j
}
MIDDLES = {
    add(add(SITES[i], SITES[k]), point(j, -1, 0))
    for j in AXES
    for i, k in combinations(AXES, 2)
    if j not in (i, k)
}
BENT = tuple(point(i, -2, 1) for i in AXES)
GROUND = {x for x in product(range(-1, 5), repeat=4) if sum(x) == 1}
CANDIDATES = sorted((GROUND - set(SITES) - MIDDLES) | set(BENT))
INDEX = {x: i for i, x in enumerate(CANDIDATES)}


def mask(points: Iterable[Point]) -> int:
    """Encode a finite set of candidate vertices."""
    out = 0
    for x in points:
        out |= 1 << INDEX[x]
    return out


def indices(n: int) -> Iterator[int]:
    """Indices of set bits."""
    while n:
        bit = n & -n
        yield bit.bit_length() - 1
        n ^= bit


class Option(NamedTuple):
    """Necessary old labels and forbidden old labels at one negative index."""

    need: int
    forbid: int


def covers(vertices: tuple[Point, ...], targets: tuple[Point, ...], j: int) -> bool:
    """Test flat convex polygons by orienting all their supporting edges."""
    a, b, _ = (i for i in AXES if i != j)
    for x, y in combinations(vertices, 2):

        def side(z: Point, x: Point = x, y: Point = y) -> int:
            return (y[a] - x[a]) * (z[b] - x[b]) - (y[b] - x[b]) * (z[a] - x[a])

        signs = [side(z) for z in vertices if z != x and z != y]
        if 0 in signs:
            return False  # Three old vertices on one line.
        if min(signs) < 0 < max(signs):
            continue
        if any(side(t) * signs[0] < 0 for t in targets):
            return False
    return True


def options(j: int) -> Iterator[Option]:
    """All flat and bent possibilities described in PAYMENT.md."""
    targets = tuple(ENDS[i, j] for i in AXES if i != j)
    flat = [x for x in CANDIDATES if x[j] == -1]
    forbidden = mask([*flat, BENT[j]])
    for size in (3, 4):
        for vertices in combinations(flat, size):
            if covers(vertices, targets, j):
                need = mask(vertices)
                yield Option(need, forbidden & ~need)

    # Along each of three exposed lines the far old endpoint is at
    # coordinate j equal to -1 or 0. The near endpoint is BENT[j].
    other = tuple(
        add(point(i, 4, 0), add(point(j, 1, 0), (-1,) * 4)) for i in AXES if i != j
    )
    forbidden = mask(
        x for x in CANDIDATES if any(x[j] + x[k] < -1 for k in AXES if k != j)
    )
    forbidden |= mask((*targets, *other))
    for picks in product(*zip(targets, other, strict=True)):
        need = mask((BENT[j], *picks))
        yield Option(need, forbidden & ~need)


def compatible(left: list[Option], right: list[Option]) -> list[int]:
    """Bit mask of admissible right options for each left option."""
    return [
        sum(
            1 << i
            for i, y in enumerate(right)
            if not (x.need & y.forbid or x.forbid & y.need)
        )
        for x in left
    ]


def unions(lists: list[list[Option]]) -> Iterator[int]:
    """Combine options at all four indices, rejecting only direct conflicts."""
    a, b, c, d = lists
    ab, ac, ad, bc, bd, cd = (compatible(x, y) for x, y in combinations(lists, 2))
    for i, first in enumerate(a):
        for j in indices(ab[i]):
            last = ad[i] & bd[j]
            for k in indices(ac[i] & bc[j]):
                for l in indices(last & cd[k]):
                    yield first.need | b[j].need | c[k].need | d[l].need


def certificate(vertices: list[Point]) -> int:
    """Find q + k old labels = k+1 old labels, repetitions allowed."""
    sums = set(vertices)
    for k in (1, 2):
        lhs = {add(x, y) for x in sums for y in SITES}
        sums = {add(x, y) for x in sums for y in vertices}
        if sums & lhs:
            return k
    raise AssertionError(f"Unresolved vertex set {vertices}")


def main() -> None:
    """Check all candidate unions with at least five old trisection ends."""
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert len(CANDIDATES) == 44 and len(MIDDLES) == 12 and len(ENDS) == 12
    lists = [list(options(j)) for j in AXES]
    print("Local option counts:", [len(block) for block in lists])
    ends = mask(ENDS.values())
    tally: Counter[tuple[int, int]] = Counter()
    total = 0
    for v in unions(lists):
        total += 1
        n = (v & ends).bit_count()
        if n >= 5:
            k = certificate([CANDIDATES[i] for i in indices(v)])
            tally[n, k] += 1
    print("Compatible option tuples:", total)
    print("Old ends | q + one = two | q + two = three")
    for n in range(5, 13):
        print(f"{n:8} | {tally[n, 1]:13} | {tally[n, 2]:15}")
    print(
        "All tuples with at least five old ends have a certificate:",
        sum(tally.values()),
    )


if __name__ == "__main__":
    main()
