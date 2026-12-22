"""Construct and verify one-rule score tables with an exact one-copy exit.

Run "python3 -I -B construct.py 4 4" to print a certified example.
The search enumerates words, so use small parameters. All scores are integers.
"""

from __future__ import annotations

import argparse
import json
from collections.abc import Iterator, Sequence
from itertools import combinations, combinations_with_replacement
from math import comb

Vector = tuple[int, ...]
Support = frozenset[int]


def unit(d: int, j: int) -> Vector:
    return tuple(int(i == j) for i in range(d))


def words(d: int, n: int) -> Iterator[Vector]:
    for length in range(1, n + 1):
        for letters in combinations_with_replacement(range(d), length):
            counts = [0] * d
            for j in letters:
                counts[j] += 1
            yield tuple(counts)


def dot(row: Vector, word: Vector) -> int:
    return sum(x * y for x, y in zip(row, word, strict=True))


def cube_bound(d: int, n: int, r: int) -> int:
    if d < 2 or n < 1 or r < 1 or 2 * r - 1 > min(d, n):
        raise ValueError("Need d >= 2 and 1 <= 2r - 1 <= min(d,N)")
    b, k = d - 2 * r + 1, n - 2 * r + 2
    half = 2 ** (r - 1)
    ordinary = (
        (2**r - 1) * half * sum(comb(b, j) for j in range(min(b, k) + 1)) - half + 1
    )
    return ordinary + half * (half - 1) * comb(b, k + 1)


class Cube:
    """Counts in the integral coordinates of FINITE-THRESHOLD.md."""

    def __init__(self, d: int, n: int, r: int) -> None:
        self.minimum = cube_bound(d, n, r)
        self.b = d - 2 * r + 1
        self.k = (n - 2 * r + 2,) + (1,) * (r - 1)
        self.r = r
        self.d = d
        self.scale = n + 2

    def coordinates(self, w: Vector) -> tuple[Vector, Vector]:
        x = w[self.r :]
        a = (w[0] + sum(x[: self.b]),) + tuple(
            w[i] + x[self.b + i - 1] for i in range(1, self.r)
        )
        return a, x

    def next_word(self) -> Vector:
        a = [v + 1 for v in self.k]
        a[0 if self.b else 1] -= 1
        return tuple(a) + unit(self.d - self.r, 0)

    def contact(self, w: Vector) -> bool:
        a, x = self.coordinates(w)
        if (
            any(val not in (lo, lo + 1) for val, lo in zip(a, self.k, strict=True))
            or max(x) > 1
        ):
            return False
        if not any(val == lo for val, lo in zip(a, self.k, strict=True)):
            return False
        return any(x) or self.r == 1 or a[1] == 1

    def blocker(self, w: Vector) -> Vector:
        """One row per contact. The input w must pass contact()."""
        if not self.contact(w):
            raise ValueError("Expected a selected corner")
        a, x = self.coordinates(w)
        if any(x):
            s = x.index(1)
            j = next(i for i, base in enumerate(self.k) if a[i] == base)
            penalty = (2 * self.scale + self.k[j] - 1) // self.k[j]

            def face(b: Vector, y: Vector) -> tuple[int, int]:
                return y[s], b[j] - self.k[j] * y[s]
        elif self.r == 1:
            return tuple(self.scale * int(i >= 1) - 1 for i in range(self.d))
        else:
            penalty = self.scale

            def face(b: Vector, y: Vector) -> tuple[int, int]:
                return b[1], sum(y)

        def gain(c: Vector) -> int:
            b, y = self.coordinates(c)
            z, gap = face(b, y)
            f = sum(
                b[i] - base * z if a[i] == base else (base + 1) * z - b[i]
                for i, base in enumerate(self.k)
            )
            f += sum(z - yv if xv else yv for xv, yv in zip(x, y, strict=True))
            return 2 * (f + penalty * gap) - z

        return tuple(gain(unit(self.d, i)) for i in range(self.d))


class Band:
    """A family of large supports with a shared coordinate inside each extension."""

    def __init__(self, d: int, n: int, supports: set[Support]) -> None:
        if not 1 <= n < d or not supports:
            raise ValueError("Need 1 <= N < d and at least one support")
        if any(not n < 2 * len(a) <= 2 * n or not a <= set(range(d)) for a in supports):
            raise ValueError("Supports must lie in [d] and have sizes in (N/2,N]")
        self.d, self.n = d, n
        self.supports = frozenset(supports)
        self.minimum = len(supports)

    def next_word(self) -> Vector:
        return (1,) * (self.n + 1) + (0,) * (self.d - self.n - 1)

    def blocker(self, w: Vector) -> Vector:
        scale = self.n + 2
        if max(w) > 1:
            j = w.index(max(w))
            return tuple(4 - (2 * self.n + 1) * int(i == j) for i in range(self.d))
        s = frozenset(i for i, c in enumerate(w) if c)
        inside = [a for a in self.supports if a <= s]
        if not inside:
            return tuple(scale * int(i not in s) - 1 for i in range(self.d))
        common = frozenset.intersection(*inside)
        if not common:
            raise ValueError(f"No common coordinate on {sorted(s)}")
        j = min(common)
        return tuple(
            3 * (scale * int(i not in s) + len(s) * int(i == j) - 1) - int(i == j)
            for i in range(self.d)
        )


def verify(
    d: int,
    n: int,
    root: Vector,
    leaves: Sequence[Vector],
    next_word: Vector,
    witnesses: Sequence[Vector],
    minimum: int,
    *,
    cap: int | None = None,
) -> None:
    """Independently check the certificate by integer totals on every old word."""
    if (
        d < 2
        or n < 1
        or len(leaves) < minimum
        or len(witnesses) != len(leaves)
        or not leaves
    ):
        raise ValueError("Invalid certificate dimensions")
    if cap is None:
        cap = 21 * (n + 2)
    for profile in [root, *leaves]:
        if len(profile) != d or not all(
            type(x) is int and 0 <= x <= cap for x in profile
        ):
            raise ValueError("Invalid primitive score vector")
    for slot in [next_word, *witnesses]:
        if len(slot) != d or not all(type(x) is int and x >= 0 for x in slot):
            raise ValueError("Invalid count vector")
    if sum(next_word) != n + 1 or any(
        dot(row, next_word) >= dot(root, next_word) for row in leaves
    ):
        raise ValueError("No strict win at the advertised next word")
    for i, w in enumerate(witnesses):
        if not 1 <= sum(w) <= n:
            raise ValueError("Deletion witness exceeds budget")
        value = dot(root, w)
        if any(
            not (dot(row, w) > value if i == j else dot(row, w) < value)
            for j, row in enumerate(leaves)
        ):
            raise ValueError("Invalid deletion or rival exposure")
    for w in words(d, n):
        if not any(dot(row, w) > dot(root, w) for row in leaves):
            raise ValueError(f"No strict blocker at {w}")


def prune_band(design: Band, old: list[Vector]) -> tuple[list[Vector], list[Vector]]:
    """Remove redundant cuts while retaining a strict blocker at each word."""
    cuts = list(dict.fromkeys(design.blocker(w) for w in old))
    covered = [[i for i, w in enumerate(old) if dot(row, w) < 0] for row in cuts]
    counts = [0] * len(old)
    for indices in covered:
        for i in indices:
            counts[i] += 1
    if not all(counts):
        raise ArithmeticError("Cuts failed to block a word")
    keep = []
    witnesses = []
    for row, indices in zip(cuts, covered, strict=True):
        private = next((i for i in indices if counts[i] == 1), None)
        if private is None:
            for i in indices:
                counts[i] -= 1
        else:
            keep.append(row)
            witnesses.append(old[private])
    return keep, witnesses


def construct(d: int, n: int, design: Cube | Band) -> dict[str, object]:
    old = list(words(d, n))
    new = design.next_word()
    if isinstance(design, Cube):
        witnesses = [w for w in old if design.contact(w)]
        if len(witnesses) != design.minimum:
            raise ArithmeticError("Incorrect cube contact count")
        keep = [design.blocker(w) for w in witnesses]
    else:
        keep, witnesses = prune_band(design, old)
    root = tuple(max(0, max(row[j] for row in keep)) for j in range(d))
    leaves = [tuple(a - b for a, b in zip(root, row, strict=True)) for row in keep]
    verify(d, n, root, leaves, new, witnesses, design.minimum)
    return {
        "probes": d,
        "budget": n,
        "verified_words": len(old),
        "minimum_rivals": design.minimum,
        "rivals": len(leaves),
        "root": root,
        "leaves": leaves,
        "next_word": new,
        "deletion_witnesses": witnesses,
    }


def self_check() -> None:
    total = 0
    cases = 0
    for d in range(2, 7):
        for n in range(1, 8):
            designs: list[Cube | Band] = [
                Cube(d, n, r) for r in range(1, (min(d, n) + 1) // 2 + 1)
            ]
            if n < d:
                sets = {frozenset(c) for c in combinations(range(d), n)}
                designs.append(Band(d, n, sets))
                if n >= 3:
                    # An extra layer, all containing a common coordinate.
                    sets.update(
                        frozenset([0, *c]) for c in combinations(range(1, d), n - 2)
                    )
                    designs.append(Band(d, n, sets))
            for design in designs:
                table = construct(d, n, design)
                expected = comb(d + n, n) - 1
                if table["verified_words"] != expected:
                    raise ArithmeticError("Wrong number of nonempty count vectors")
                total += expected
                cases += 1
    print(f"Integer score tables: {cases} verified designs, {total} count vectors.")
    verify(
        3,
        2,
        (3, 3, 3),
        [(4, 0, 0), (2, 5, 0), (2, 0, 5), (0, 4, 4)],
        (1, 1, 1),
        [(1, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1)],
        4,
    )
    print(
        "Opening example: four indispensable rivals at budget two, full visibility at three."
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("d", type=int, nargs="?")
    parser.add_argument("n", type=int, nargs="?")
    parser.add_argument(
        "--check", action="store_true", help="Check the bundled small tables"
    )
    methods = parser.add_mutually_exclusive_group()
    methods.add_argument(
        "--r", type=int, help="Prefix length for the cube construction"
    )
    methods.add_argument(
        "--layer", action="store_true", help="Use the full N-set layer when N < d"
    )
    args = parser.parse_args()
    if args.check:
        self_check()
        return
    d, n = args.d, args.n
    if d is None or n is None or d < 2 or n < 1:
        parser.error("Provide d >= 2 and N >= 1, or use --check")
    design: Cube | Band
    if args.layer:
        if n >= d:
            parser.error("--layer requires N < d")
        design = Band(d, n, {frozenset(c) for c in combinations(range(d), n)})
    else:
        r = (
            args.r
            if args.r is not None
            else max(
                range(1, (min(d, n) + 1) // 2 + 1), key=lambda k: cube_bound(d, n, k)
            )
        )
        if not 1 <= 2 * r - 1 <= min(d, n):
            parser.error("Need 1 <= 2r - 1 <= min(d,N)")
        design = Cube(d, n, r)
    print(json.dumps(construct(d, n, design), indent=2))


if __name__ == "__main__":
    main()
