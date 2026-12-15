"""An exact finite distance test for the two 24-mark carbon models.

Run with Python 3.11+ and the standard library. Inputs follow the hand words
on p. 2, symmetric cell on pp. 5–6 and tetrahedron on p. 9 of
https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/fiber-note.pdf
The model uses 72 backbone carbons and 24 methyl carbons. Distances are in pm.
"""

from itertools import combinations
from math import isqrt
from typing import NamedTuple

S = 10**18
# Hand word x, multiplier and shift taking marked template indices y to the
# corresponding recording, followed by the marked clock positions in that clip.
CASES = (
    ("001011100110110100011001", -1, 20, {0, 3, 8, 9, 10, 13, 14, 16, 17, 18, 19, 23}),
    ("011011100101100100011010", 1, 12, {0, 1, 5, 8, 9, 10, 11, 14, 15, 16, 18, 19}),
)
# Lexicographic pair order on the positions 0, 1, 4, 11 using outer methyls.
TARGET = (441, 1605, 3185, 1236, 3100, 2550)


class Box(NamedTuple):
    """Closed [lo, hi]/S. Outward rounding after every product, quotient and root."""

    lo: int
    hi: int

    def __add__(self, other):
        return Box(self.lo + other.lo, self.hi + other.hi)

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if isinstance(other, int):
            other = Box(other * S, other * S)
        p = [a * b for a in self for b in other]
        return Box(min(p) // S, -(-max(p) // S))

    def __truediv__(self, other):
        if isinstance(other, int):
            other = Box(other * S, other * S)
        if other.lo <= 0:
            raise ValueError("Expected positive denominator")
        return Box(
            min(a * S // b for a in self for b in other),
            -min(-a * S // b for a in self for b in other),
        )

    def root(self):
        return Box(isqrt(self.lo * S), isqrt(self.hi * S) + 1)


def carbons(y):
    one = Box(S, S)
    two, zero, rt = one * 2, one * 0, (one * 3).root()
    s = (two - (two + rt).root()).root() / 2  # sin(pi/24)
    c = (one - s * s).root()
    co, si = one - s * s * 2, c * s * 2
    z = (one * 55 - s * 12 - s * s * 8) / 100
    a, b = (two / 3).root(), (one / 3 - z * z).root()
    h, j = a * c + b * s, b * c - a * s
    d = h * h + z * z
    r = (d - one / 9).root()
    u = (h, j, z)
    v = ((h / 3 + z * r) / d, zero, (z / 3 - h * r) / d)
    w = (h, -j, z)
    step = tuple((u[k] + v[k] + w[k]) * 154 for k in range(3))
    # p = -T^{-1}w, q = u. The two remaining tetrahedral directions
    # are (-p-q +/- sqrt(3) p cross q)/2.
    p = (-co * h + si * j, si * h + co * j, z)
    methyl = []
    for sign in (1, -1):
        xyz = []
        for k in range(3):
            cross = p[k - 2] * u[k - 1] - p[k - 1] * u[k - 2]
            xyz.append((-p[k] - u[k] + cross * rt * sign) * 77)
        methyl.append(tuple(xyz))
    backbone = [
        (zero,) * 3,
        tuple(t * 154 for t in u),
        tuple((u[k] + v[k]) * 154 for k in range(3)),
    ]
    result = {}
    for i, state in enumerate(y):
        for idx, xyz in [(3 * i + j + 1, point) for j, point in enumerate(backbone)] + [
            (73 + i, methyl[state])
        ]:
            x1, x2, x3 = xyz
            for _ in range(i):
                x1, x2, x3 = (
                    step[0] + co * x1 - si * x2,
                    step[1] + si * x1 + co * x2,
                    step[2] - x3,
                )
            result[idx] = (x1, x2, x3)
    return result


def rounded(p, q):
    delta = [u - v for u, v in zip(p, q, strict=True)]
    lo = isqrt(sum(0 if a <= 0 <= b else min(a * a, b * b) for a, b in delta))
    hi = isqrt(sum(max(a * a, b * b) for a, b in delta)) + 1
    nearest = (lo + S // 2) // S
    if nearest != (hi + S // 2) // S:
        raise ValueError("Ambiguous rounding")
    # An error of 0.18 pm in either direction before rounding must never
    # change whether this edge belongs to any of the six target bins.
    error = 18 * S // 100
    for t in TARGET:
        left, right = t * S - S // 2, t * S + S // 2
        if left < lo - error and hi + error < right:
            continue
        if hi + error < left or lo - error > right:
            continue
        raise ValueError("Distance too close to a target bin boundary")
    return nearest


def check():
    for n, (word, direction, shift, recording) in enumerate(CASES):
        y = [int(x) ^ (i % 2) for i, x in enumerate(word)]
        outer = {i for i, b in enumerate(y) if b}
        if {(direction * i + shift) % 24 for i in outer} != recording:
            raise ValueError("Recording mismatch")
        points = carbons(y)
        if set(points) != set(range(1, 97)):
            raise ValueError("Incomplete numbering")
        edges = {}
        for i, j in combinations(points, 2):
            edges[i, j] = edges[j, i] = rounded(points[i], points[j])
        # Six distinct labels uniquely order a matching tetrahedron.
        # Start from each oriented 441 pm edge, allowing either end first.
        hits = set()
        a, b, c, d, e, f = TARGET
        for (i, j), length in edges.items():
            if length != a:
                continue
            for k in points:
                if edges.get((i, k)) == b and edges.get((j, k)) == d:
                    for last in points:
                        if (
                            edges.get((i, last)),
                            edges.get((j, last)),
                            edges.get((k, last)),
                        ) == (c, e, f):
                            hits.add((i, j, k, last))
        expected = {
            tuple(73 + (offset + side * t) % 24 for t in (0, 1, 4, 11))
            for side in (-1, 1)
            for offset in range(24)
            if all((offset + side * t) % 24 in outer for t in (0, 1, 4, 11))
        }
        if hits != expected or len(hits) != (3, 2)[n]:
            raise ValueError("Rounded and cyclic counts disagree")
        print(
            f"Paper example {n + 1}, 24-step pattern {2 - n}, {len(edges) // 2} distances, {len(hits)} matches"
        )
        print(sorted(hits))


if __name__ == "__main__":
    check()
