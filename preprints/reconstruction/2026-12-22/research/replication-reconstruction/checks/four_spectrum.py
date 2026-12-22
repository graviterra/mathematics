"""Finite four-probe exclusions with exact integer masks. Requires NumPy.

Run beside four_probes.py. The default is budget eight. Pass a single
budget from 4 through 11 or --all for the full replay. Higher budgets
take longer and can use about a gigabyte of RAM.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from collections.abc import Callable, Iterator
from functools import lru_cache
from itertools import combinations, permutations
from math import gcd

import numpy as np

from four_probes import PAIRS, Ray, allowed_pair, grid, indices

Permutation = tuple[int, ...]
Quadruples = Callable[[int, int, int], int]
TARGET = {4: 12, 5: 13, 6: 13, 7: 14, 8: 13, 9: 14, 10: 14, 11: 14}


def label(p: Ray) -> int:
    return sum((x & 1) << i for i, x in enumerate(p))


def permutations_of_points(points: list[Ray]) -> list[Permutation]:
    """Index permutations induced by the 24 permutations of the coordinates."""
    index = {p: i for i, p in enumerate(points)}
    return [
        tuple(index[tuple(p[t] for t in order)] for p in points)
        for order in permutations(range(4))
    ]


def third_points(points: list[Ray], p: Ray, q: Ray, allowed: int) -> int:
    """Exclude r when another grid ray lies in the cone of p, q and r."""
    a, b = max(PAIRS, key=lambda ij: abs(p[ij[0]] * q[ij[1]] - p[ij[1]] * q[ij[0]]))
    det = p[a] * q[b] - p[b] * q[a]
    if det < 0:
        a, b, det = b, a, -det
    c, d = (j for j in range(4) if j not in (a, b))
    buckets: dict[tuple[int, int], list[tuple[int, int, int, int]]] = defaultdict(list)
    for i, r in enumerate(points):
        # det*r = x*p + y*q + u*e_c + v*e_d, det > 0.
        x = r[a] * q[b] - r[b] * q[a]
        y = p[a] * r[b] - p[b] * r[a]
        u = det * r[c] - x * p[c] - y * q[c]
        v = det * r[d] - x * p[d] - y * q[d]
        g = gcd(u, v)
        if g:
            buckets[u // g, v // g].append((i, x, y, g))

    bad = 0
    for bucket in buckets.values():
        if len(bucket) < 2:
            continue
        for i, x, y, g in bucket:
            if not (allowed >> i) & 1:
                continue
            # Another ray in this bucket has positive r coefficient h/g.
            # Both residual coefficients of p and q must be nonnegative.
            for j, z, w, h in bucket:
                if i != j and x * h <= z * g and y * h <= w * g:
                    bad |= 1 << i
                    break
    return bad


def make_triples(
    points: list[Ray], edges: list[int], group: list[Permutation]
) -> list[list[int]]:
    """Compute once per orbit of unordered allowed pairs."""
    table = [[-1] * len(points) for _ in points]
    for i, p in enumerate(points):
        for j in indices(edges[i] & ((1 << i) - 1)):
            if table[i][j] >= 0:
                continue
            bad = tuple(
                indices(third_points(points, p, points[j], edges[i] & edges[j]))
            )
            for perm in group:
                a, b = perm[i], perm[j]
                if table[a][b] < 0:
                    table[a][b] = table[b][a] = sum(1 << perm[k] for k in bad)
    return table


def make_quadruples(points: list[Ray]) -> Quadruples:
    """Return a cached function mapping an ordered triple to forbidden fourth indices."""
    # For nonnegative rows of sums <= n, the sum of absolute permutation
    # terms in any r by r minor is <= n**r. Even intermediate sums in
    # this six-term expansion therefore fit int16 for n <= 11.
    n = max(map(sum, points))
    if not 4 <= n <= 11 or n**4 > np.iinfo(np.int16).max:
        raise ValueError("budget outside the exact int16 range for this replay")
    p = np.asarray(points, dtype=np.int16)
    # A strictly positive combination of four independent nonnegative
    # vectors has full support. Other obstructions need fewer generators.
    interior = p[(p > 0).all(axis=1)]
    minors = {
        (a, b): interior[:, a, None] * p[:, b] - interior[:, b, None] * p[:, a]
        for a, b in PAIRS
    }
    count = len(interior)
    width = 8 * ((len(points) + 7) // 8)
    units = sum(1 << (j * width) for j in range(count))
    folds = []
    for j in reversed(range((count - 1).bit_length())):
        stride = width * (1 << j)
        folds.append((stride, (1 << stride) - 1))

    # Each cached pair holds two sign matrices packed into Python integers.
    limit = min(20000, (450 * 2**20) // (2 * count * (width // 8)))

    @lru_cache(maxsize=limit)
    def signs(i: int, j: int) -> tuple[int, int]:
        # Entry (y,l) is det(points[i], points[j], interior[y], points[l]).
        a, b, c, d = points[i]
        e, f, g, h = points[j]
        det = (
            (a * f - b * e) * minors[2, 3]
            - (a * g - c * e) * minors[1, 3]
            + (a * h - d * e) * minors[1, 2]
            + (b * g - c * f) * minors[0, 3]
            - (b * h - d * f) * minors[0, 2]
            + (c * h - d * g) * minors[0, 1]
        )
        pos = np.packbits(det > 0, axis=1, bitorder="little")
        neg = np.packbits(det < 0, axis=1, bitorder="little")
        return int.from_bytes(pos.tobytes(), "little"), int.from_bytes(
            neg.tobytes(), "little"
        )

    @lru_cache(maxsize=310000)
    def forbidden(i: int, j: int, k: int) -> int:
        ij_pos, ij_neg = signs(i, j)
        ik_pos, ik_neg = signs(i, k)
        jk_pos, jk_neg = signs(j, k)
        # Broadcast the kth column across each row by replacing its 1 bit
        # with a block of width consecutive 1 bits, then apply Cramer's rule.
        pos = (ij_pos >> k) & units
        neg = (ij_neg >> k) & units
        left = ((pos << width) - pos) & ij_neg & ik_pos & jk_neg
        right = ((neg << width) - neg) & ij_pos & ik_neg & jk_pos
        mask = left | right
        # OR all rows. Unused padding bits from packbits are zero.
        for stride, low in folds:
            mask = (mask & low) | (mask >> stride)
        return mask

    return forbidden


class Search:
    """Search one representative of each orbit of missing parity classes."""

    def __init__(self, budget: int) -> None:
        self.points = grid(budget)
        self.group = permutations_of_points(self.points)
        self.edges = [0] * len(self.points)
        self.classes = [0] * 16
        for i, p in enumerate(self.points):
            self.classes[label(p)] |= 1 << i
            for j in range(i):
                if allowed_pair(p, self.points[j], budget):
                    self.edges[i] |= 1 << j
                    self.edges[j] |= 1 << i
        if not all(self.classes[1:]) or self.classes[0]:
            raise ArithmeticError("unexpected parity classes")
        self.triples = make_triples(self.points, self.edges, self.group)
        self.quadruples = make_quadruples(self.points)
        self.nodes = 0
        self.orbits = 0

    def roots(self, target: int) -> Iterator[tuple[tuple[int, ...], list[Permutation]]]:
        seen: set[tuple[int, ...]] = set()
        for missing in combinations(range(1, 16), 15 - target):
            if missing in seen:
                continue
            reps = [next(indices(self.classes[g])) for g in missing]
            stabilizer = []
            for perm in self.group:
                image = tuple(sorted(label(self.points[perm[i]]) for i in reps))
                seen.add(image)
                if missing == image:
                    stabilizer.append(perm)
            yield tuple(g for g in range(1, 16) if g not in missing), stabilizer

    def visit(
        self,
        chosen: tuple[int, ...],
        available: int,
        left: tuple[int, ...],
        stabilizer: list[Permutation],
    ) -> None:
        self.nodes += 1
        if not left:
            raise ArithmeticError(
                f"Surviving family: {[self.points[i] for i in chosen]}"
            )
        choices = []
        for g in left:
            mask = available & self.classes[g]
            choices.append((mask.bit_count(), g, mask))
        choices.sort()
        _, _, options = choices[0]
        remain = tuple(g for _, g, _ in choices[1:])
        masks = [m for _, _, m in choices[1:]]
        available &= ~options
        earlier = 0
        # In a completion take the smallest possible index in this class
        # across its entire stabilizer orbit. No earlier orbit can then
        # supply a point in any other class of that completion.
        for k in indices(options):
            if earlier & (1 << k):
                continue
            later = available & self.edges[k] & ~earlier
            next_group = stabilizer
            if len(stabilizer) > 1:
                for perm in stabilizer:
                    earlier |= 1 << perm[k]
                next_group = [perm for perm in stabilizer if perm[k] == k]
            for i in chosen:
                later &= ~self.triples[i][k]
            if not all(later & m for m in masks):
                continue
            for i, j in combinations(chosen, 2):
                later &= ~self.quadruples(*sorted((i, j, k)))
                if not all(later & m for m in masks):
                    break
            else:
                self.visit(chosen + (k,), later, remain, next_group)

    def exclude(self, target: int) -> None:
        for left, stabilizer in self.roots(target):
            self.orbits += 1
            self.visit((), sum(self.classes[g] for g in left), left, stabilizer)


def check(n: int) -> None:
    target = TARGET[n]
    search = Search(n)
    search.exclude(target)
    print(
        f"Budget {n}, {len(search.points)} rays, {search.orbits} orbits, "
        f"{search.nodes} nodes, no {target}-point family.",
        flush=True,
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("budget", type=int, nargs="?", choices=tuple(TARGET))
    group.add_argument("--all", action="store_true", help="check all eight budgets")
    args = parser.parse_args()
    for n in TARGET if args.all else (args.budget or 8,):
        check(n)


if __name__ == "__main__":
    main()
