"""Exclude nonsmooth simple top vertices of index two through six by budget 29.

Run python3 -SB simple_four.py alongside smooth_four.py and four_probes.py.
All vectors used in the cone inequalities are scaled by the index p.
"""

from __future__ import annotations

from collections.abc import Iterator
from itertools import combinations, combinations_with_replacement, product
from math import gcd

from smooth_four import AXES, ZERO, Ray, Table, blocked, difference, parity


def residues(p: int) -> Iterator[list[Ray]]:
    """List the possible cyclic superlattices up to coordinate permutation."""
    for a in combinations_with_replacement(range(p), 4):
        if gcd(p, *a) != 1:
            continue
        rows = [tuple(k * x % p for x in a) for k in range(p)]
        if min(sum(row) for row in rows[1:]) <= p:
            continue
        if any(tuple(sorted(row)) < a for row in rows[1:] if gcd(p, *row) == 1):
            continue
        if 1 not in a:
            raise ArithmeticError("A basis with a unit residue was expected")
        yield rows


def costs(p: int, a: Ray) -> list[Ray]:
    """Positive integral costs on the lattice, reduced coordinatewise."""
    out: list[Ray] = []
    for w in sorted(product(range(1, p + 1), repeat=4), key=sum):
        if sum(w) > p + 3:
            break
        if sum(x * y for x, y in zip(w, a, strict=True)) % p:
            continue
        if all(any(x < y for x, y in zip(w, v, strict=True)) for v in out):
            out.append(w)
    return out


def tops(p: int, rows: list[Ray]) -> Iterator[Ray]:
    a = rows[1]
    weights = costs(p, a)

    def visit(f: Ray, q: Ray, left: int) -> Iterator[Ray]:
        i = len(q)
        if i == 4:
            if any(
                sum(x * y for x, y in zip(q, w, strict=True)) <= p * (29 + min(w))
                for w in weights
            ):
                yield q
            return
        start = q[-1] if i and a[i] == a[i - 1] else p + (f[i] or p)
        for x in range(start, 1 + left - (3 - i) * (p + 1), p):
            yield from visit(f, q + (x,), left - x)

    for f in rows:
        yield from visit(f, (), 30 * p)


def obstructions(q: Ray, p: int, rows: list[Ray]) -> Table | None:
    """Reject tops with an extra cheap lattice point in the anchor cone."""
    m = sum(q) - p
    pm = p * m
    markers = []
    for f in rows:
        for r in range(sum(f) % p or p, m, p):
            b = tuple((r * x - m * a) % pm for x, a in zip(q, f, strict=True))
            k = (sum(b) - p * r) // pm
            if k <= 0:
                return None
            markers.append((b, k))
    out: Table = [[] for _ in q]
    for b, k in markers:
        for group in combinations(range(4), k):
            z = tuple(x - pm * (i in group) for i, x in enumerate(b))
            for i in group:
                out[i].append(z)
    return out


class Lattice:
    """Scaled coordinates for inequalities, basis coordinates for primitivity and parity."""

    def __init__(self, p: int, rows: list[Ray]):
        self.p = p
        self.rows = rows
        self.a = rows[1]
        self.j = self.a.index(1)
        self.axes = [tuple(p * x for x in e) for e in AXES]
        self.fixed = {self.residue(e) for e in self.axes}

    def coords(self, q: Ray) -> Ray:
        j = self.j
        return tuple(
            (x - y * q[j]) // self.p if i != j else x
            for i, (x, y) in enumerate(zip(q, self.a, strict=True))
        )

    def residue(self, q: Ray) -> int:
        return parity(self.coords(q))

    def buckets(self, q: Ray, tests: Table) -> Table:
        table: Table = [[] for _ in range(16)]
        for z in (ZERO, *self.axes, q):
            table[self.residue(z)] = [z]
        free = {k for k in range(16) if not table[k]}
        m = sum(q) - self.p
        for f in self.rows:
            box = (range(a, b - self.p + 1, self.p) for a, b in zip(f, q, strict=True))
            for g in product(*box):
                k = self.residue(g)
                if (
                    k not in free
                    or gcd(*self.coords(g)) > 1
                    or gcd(*self.coords(difference(q, g))) > 1
                ):
                    continue
                w = tuple(
                    m * x - (sum(g) - self.p) * y for x, y in zip(g, q, strict=True)
                )
                if min(w) >= 0 or sum(x > 0 for x in w) < 2:
                    continue
                if not blocked(w, tests):
                    table[k].append(g)
        return table

    def valid(self, q: Ray, digits: tuple[Ray, ...]) -> bool:
        contacts = [g for g in digits if g != ZERO and g != q]
        for u, v in combinations(contacts, 2):
            x = difference(difference(q, u), v)
            while any(x):
                if min(x) < 0:
                    return False
                g = digits[self.residue(x)]
                x = tuple((a - b) // 2 for a, b in zip(x, g, strict=True))
        return True


def check(p: int) -> None:
    groups = points = anchors = populated = complete = 0
    for rows in residues(p):
        groups += 1
        lattice = Lattice(p, rows)
        for q in tops(p, rows):
            if gcd(*lattice.coords(q)) > 1 or lattice.residue(q) in lattice.fixed:
                continue
            points += 1
            tests = obstructions(q, p, rows)
            if tests is None:
                continue
            anchors += 1
            table = lattice.buckets(q, tests)
            if not all(table):
                continue
            populated += 1
            for digits in product(*table):
                complete += 1
                if lattice.valid(q, digits):
                    raise ArithmeticError((p, rows[1], q, digits))
    print(
        f"index {p}, lattices {groups}, tops {points}, anchors {anchors}, populated {populated}, tables {complete}, survivors 0"
    )


if __name__ == "__main__":
    for index in range(2, 7):
        check(index)
