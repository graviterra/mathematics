"""Classify smooth top vertices in four dimensions through budget 29.

Run python3 -SB smooth_four.py alongside four_probes.py.
All tests use ordinary integer arithmetic.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Iterator
from itertools import combinations, combinations_with_replacement, product
from math import gcd

from four_probes import Ray, normal

Table = list[list[Ray]]
AXES = [tuple(int(i == j) for i in range(4)) for j in range(4)]
ZERO = (0, 0, 0, 0)
LIMIT = 30


def parity(p: Ray) -> int:
    return sum((x % 2) << i for i, x in enumerate(p))


def difference(p: Ray, q: Ray) -> Ray:
    return tuple(x - y for x, y in zip(p, q, strict=True))


def tops() -> Iterator[Ray]:
    for q in combinations_with_replacement(range(2, LIMIT - 5), 4):
        if sum(q) > LIMIT or gcd(*q) > 1 or parity(q).bit_count() < 2:
            continue
        m = sum(q) - 1
        if all(sum((r * x) % m for x in q) > r for r in range(1, m)):
            yield q


def obstructions(q: Ray) -> Table:
    """List cheap integral vectors in anchor coordinates, grouped by negative index."""
    m = sum(q) - 1
    out: Table = [[] for _ in range(4)]
    for r in range(1, m):
        b = tuple((r * x) % m for x in q)
        k = (sum(b) - r) // m
        for indices in combinations(range(4), k):
            z = tuple(x - m * (i in indices) for i, x in enumerate(b))
            for i in indices:
                out[i].append(z)
    return out


def blocked(w: Ray, tests: Table) -> bool:
    """Reject if a cheap vector is a positive combination of this ray and anchors."""
    for i, x in enumerate(w):
        if x >= 0:
            continue
        for z in tests[i]:
            # z - (z[i]/x) w is nonnegative and nonzero.
            a = z[i]
            diffs = [a * y - x * b for y, b in zip(w, z, strict=True)]
            if min(diffs) >= 0 and max(diffs) > 0:
                return True
    return False


def buckets(q: Ray) -> Table:
    choices: Table = [[] for _ in range(16)]
    for g in (ZERO, *AXES, q):
        choices[parity(g)] = [g]
    free = {p for p, options in enumerate(choices) if not options}
    tests = obstructions(q)
    m = sum(q) - 1
    for g in product(*(range(x) for x in q)):
        p = parity(g)
        if p not in free or gcd(*g) != 1 or gcd(*difference(q, g)) != 1:
            continue
        w = tuple(m * x - (sum(g) - 1) * y for x, y in zip(g, q, strict=True))
        if min(w) >= 0 or sum(x > 0 for x in w) < 2:
            continue
        if not blocked(w, tests):
            choices[p].append(g)
    return choices


def fits(x: Ray, g: Ray) -> bool:
    return all(a >= b for a, b in zip(x, g, strict=True))


def descent(x: Ray, choices: Table, prune: bool) -> bool:
    """Subtract forced digits. At the first undecided digit only require a fit."""
    while any(x):
        if min(x) < 0:
            return False
        p = parity(x)
        if len(choices[p]) > 1:
            if not prune:
                return any(fits(x, g) for g in choices[p])
            choices[p] = [g for g in choices[p] if fits(x, g)]
            if len(choices[p]) != 1:
                return bool(choices[p])
        x = tuple((a - b) // 2 for a, b in zip(x, choices[p][0], strict=True))
    return True


def tables(q: Ray, choices: Table) -> Iterator[list[Ray]]:
    while True:
        total = sum(map(len, choices))
        fixed = [row[0] for row in choices[1:] if len(row) == 1 and row[0] != q]
        for u, v in combinations(fixed, 2):
            if not descent(difference(difference(q, u), v), choices, True):
                return
        for p, row in enumerate(choices):
            if len(row) == 1:
                continue
            choices[p] = [
                u
                for u in row
                if all(
                    descent(difference(difference(q, u), v), choices, False)
                    for v in fixed
                )
            ]
            if not choices[p]:
                return
        if total == sum(map(len, choices)):
            break
    if len(fixed) == 14:
        yield fixed
        return
    p = min(
        (i for i in range(16) if len(choices[i]) > 1), key=lambda i: len(choices[i])
    )
    for u in choices[p]:
        # Rows are replaced wholesale, never modified in place.
        child = choices.copy()
        child[p] = [u]
        yield from tables(q, child)


def supporting_planes(contacts: list[Ray]) -> set[Ray]:
    """Return all facet normals, or the empty set if a ray is not extreme."""
    n = len(contacts)
    seen = [(1 << n) - 1] * n
    planes = set()
    for i, j, k in combinations(range(n), 3):
        a, b, c, d = normal(contacts[i], contacts[j], contacts[k])
        if not (a or b or c or d):
            continue
        sign = mask = 0
        for t, (x, y, u, v) in enumerate(contacts):
            score = a * x + b * y + c * u + d * v
            if score == 0:
                mask |= 1 << t
            elif sign * score < 0:
                break
            else:
                sign = 1 if score > 0 else -1
        else:
            seen[i] &= mask
            seen[j] &= mask
            seen[k] &= mask
            div = sign * gcd(a, b, c, d)
            planes.add((a // div, b // div, c // div, d // div))
    if any(mask != 1 << i for i, mask in enumerate(seen)):
        return set()
    return planes


def extra_ray(m: int, contacts: list[Ray], planes: set[Ray]) -> bool:
    """Test the whole positive grid, slicing the last coordinate exactly."""
    for a in range(1, m - 2):
        for b in range(1, m - a - 1):
            for c in range(1, m - a - b):
                lo, hi = 1, m - a - b - c
                for i, j, k, h in planes:
                    z = i * a + j * b + k * c
                    if h > 0:
                        lo = max(lo, -(z // h))
                    elif h < 0:
                        hi = min(hi, -z // h)
                    elif z < 0:
                        break
                    if hi < lo:
                        break
                else:
                    for d in range(lo, hi + 1):
                        if gcd(a, b, c, d) == 1 and (a, b, c, d) not in contacts:
                            return True
    return False


def main() -> None:
    stats: Counter[int] = Counter()
    answers = []
    for q in tops():
        stats[0] += 1
        choices = buckets(q)
        if not all(choices):
            continue
        stats[1] += 1
        for digits in tables(q, choices):
            stats[2] += 1
            contacts = [difference(q, g) for g in digits]
            planes = supporting_planes(contacts)
            if not planes:
                continue
            stats[3] += 1
            if not extra_ray(sum(q) - 1, contacts, planes):
                stats[4] += 1
                answers.append((q, digits))
                print("top", q, "deficits", digits)
    print("tops, populated, tables, extreme, valid:", *[stats[i] for i in range(5)])
    if stats[4] != 3 or any(q != (3, 7, 9, 11) for q, _ in answers):
        raise ArithmeticError("Unexpected smooth top classification")


if __name__ == "__main__":
    main()
