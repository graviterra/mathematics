"""Exact finite exclusions for the four-probe dip. See FOUR-PROBES.md.

Standard library only.  All arithmetic in the search is integral.
A pruning rule need only be necessary for an empty configuration.
"""

from __future__ import annotations

from collections.abc import Iterator
from itertools import combinations, product
from math import gcd

Ray = tuple[int, ...]
Masks = list[list[int]]
PAIRS = tuple(combinations(range(4), 2))


def indices(mask: int) -> Iterator[int]:
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def parity(p: Ray) -> Ray:
    return tuple(x % 2 for x in p)


def allowed_pair(p: Ray, q: Ray, n: int) -> bool:
    if sum(p) + sum(q) <= n:
        return False
    # Otherwise a nonprimitive rank-two span would put a lattice point
    # in the triangle (0,p,q), by reflection in (p+q)/2.
    return gcd(*(p[i] * q[j] - p[j] * q[i] for i, j in PAIRS)) == 1


def normal(p: Ray, q: Ray, y: Ray) -> Ray:
    """Alternating three-by-three minors, representing a plane modulo y."""
    a, b, c, d = p
    e, f, g, h = q
    i, j, k, l = y
    return (
        b * (g * l - h * k) - c * (f * l - h * j) + d * (f * k - g * j),
        -a * (g * l - h * k) + c * (e * l - h * i) - d * (e * k - g * i),
        a * (f * l - h * j) - b * (e * l - h * i) + d * (e * j - f * i),
        -a * (f * k - g * j) + b * (e * k - g * i) - c * (e * j - f * i),
    )


def orientation(p: Ray) -> int:
    """Signed one-based index of the first nonzero minor, or zero."""
    for i, x in enumerate(p, 1):
        if x:
            return i if x > 0 else -i
    return 0


def grid(n: int) -> list[Ray]:
    return sorted(
        (v for v in product(range(n + 1), repeat=4) if sum(v) <= n and gcd(*v) == 1),
        key=lambda p: (sum(parity(p)), parity(p), p),
        reverse=True,
    )


def odd_check() -> None:
    """Check all choices of five distinct odd classes at budget four."""
    rays = [p for p in grid(4) if sum(p) % 2]

    def obstruction(subset: tuple[Ray, ...]) -> int:
        for size in (2, 3):
            for pts in combinations(subset, size):
                for weights in product((1, 2), repeat=size):
                    v = tuple(
                        sum(w * t for w, t in zip(weights, col, strict=True))
                        for col in zip(*pts, strict=True)
                    )
                    if sum(v) <= 4 * gcd(*v):
                        return size
        raise ArithmeticError(f"Surviving five odd classes {subset}")

    by_size = {2: 0, 3: 0}
    for group in combinations(rays, 5):
        if len(set(map(parity, group))) == 5:
            by_size[obstruction(group)] += 1
    if by_size != {2: 2204, 3: 756}:
        raise ArithmeticError("Unanticipated counts for budget four")
    print("Budget four, blocked by pairs or triples:", by_size)


def conflicts(
    pts: list[Ray], edges: list[int]
) -> tuple[Masks, list[tuple[Masks, Masks]]]:
    """Triple exclusions and orientation tables for quadruple exclusions."""
    size = len(pts)
    bits = [1 << i for i in range(size)]
    tri = [[0] * size for _ in pts]
    full = []
    for y in pts:
        if sum(c > 0 for c in y) < 3:
            continue
        # A nonzero orientation of p,q is recorded only for allowed pairs.
        # The three orientations must use the same first cofactor.
        planes = {
            (i, j): normal(p, pts[j], y)
            for i, p in enumerate(pts)
            for j in indices(edges[i])
        }
        side = [[0] * size for _ in pts]
        for (i, j), h in planes.items():
            side[i][j] = orientation(h)
        plus = [[0] * size for _ in pts]
        minus = [[0] * size for _ in pts]
        for (i, j), (u, v, w, x) in planes.items():
            t = side[i][j]
            if not t:
                continue
            pos = neg = 0
            for k in indices(edges[i] & edges[j]):
                a, b, c, d = pts[k]
                sign = a * u + b * v + c * w + d * x
                if sign > 0:
                    pos |= bits[k]
                elif sign < 0:
                    neg |= bits[k]
                elif side[j][k] == t and side[i][k] == -t:
                    tri[i][j] |= bits[k]
            plus[i][j] = pos
            minus[i][j] = neg
        if all(y):
            full.append((plus, minus))
    return tri, full


def check(n: int, target: int) -> None:
    """Exclude target contacts, and thereby any larger family."""
    pts = grid(n)
    size = len(pts)
    bits = [1 << i for i in range(size)]
    groups = []
    for i, p in enumerate(pts):
        if i == 0 or parity(p) != parity(pts[i - 1]):
            groups.append(0)
        groups[-1] |= bits[i]
    if len(groups) != 15:
        raise ValueError("Expected 15 nonempty parity classes")
    edges = [
        sum(bits[j] for j, q in enumerate(pts) if i < j and allowed_pair(p, q, n))
        for i, p in enumerate(pts)
    ]
    tri, full = conflicts(pts, edges)
    nodes = 0

    def visit(start: int, available: int, chosen: tuple[int, ...]) -> None:
        nonlocal nodes
        nodes += 1
        if len(chosen) == target:
            raise ArithmeticError(f"Surviving family: {[pts[i] for i in chosen]}")
        for g in range(start, len(groups)):
            if sum(bool(available & group) for group in groups[g:]) < target - len(
                chosen
            ):
                return
            for k in indices(available & groups[g]):
                later = available & edges[k]
                for i in chosen:
                    later &= ~tri[i][k]
                if not later and len(chosen) + 1 < target:
                    continue
                # Alternating signs mean a positive dependence modulo y.
                for i, j in combinations(chosen, 2):
                    for plus, minus in full:
                        if plus[i][j] & bits[k]:
                            later &= ~(minus[i][j] & plus[i][k] & minus[j][k])
                        elif minus[i][j] & bits[k]:
                            later &= ~(plus[i][j] & minus[i][k] & plus[j][k])
                visit(g + 1, later, chosen + (k,))

    visit(0, (1 << size) - 1, ())
    print(
        f"Budget {n}, {size} rays, {nodes} nodes, no {target}-point family.", flush=True
    )


if __name__ == "__main__":
    odd_check()
    check(4, 12)
    check(5, 13)
    check(6, 13)
    check(7, 14)
