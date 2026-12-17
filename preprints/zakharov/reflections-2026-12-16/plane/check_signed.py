"""Exact missing points of kA - lA for a prism and k+l=p-1. Python 3.11+."""
from collections import Counter
from itertools import product
from typing import NamedTuple

Triple = tuple[int, int, int]
Point = tuple[int, int, int, int]


def orbit(p: int, h: Triple) -> Triple:
    """Scale all heights together, remove independent signs and sort."""
    def scaled(d: int) -> Triple:
        a, b, c = sorted(min(d*x % p, -d*x % p) for x in h)
        return a, b, c

    return min(scaled(d) for d in range(1, p))


def prism(h: Triple) -> list[Point]:
    """Corner and midpoint labels in (x,y,z,height) coordinates."""
    a, b, c = h
    entries = [(2, 0, 0, 0), (0, 2, 0, 0), (0, 0, 2, 0)]
    for s in (-1, 1):
        entries.extend([(0, 1, 1, s*a), (1, 0, 1, s*b), (1, 1, 0, s*c)])
    return entries


class Shift(NamedTuple):
    """Move one coordinate cyclically on the p by p by p board."""
    direct: int
    wrap: int
    up: int
    down: int

    def apply(self, board: int) -> int:
        return ((board & self.direct) << self.up) | ((board & self.wrap) >> self.down)


def shift(p: int, stride: int, delta: int) -> Shift:
    """Bit i has coordinate (i // stride) % p along the specified axis."""
    full = (1 << p**3)-1
    d = delta % p
    wrap = sum(1 << i for i in range(p**3) if i // stride % p >= p-d)
    return Shift(full ^ wrap, wrap, d*stride, (p-d)*stride)


def add(board: int, moves: list[list[Shift]]) -> int:
    """Take the union of all nine translates. No geometric prediction is used."""
    out = 0
    for move in moves:
        translated = board
        for step in move:
            translated = step.apply(translated)
        out |= translated
    return out


def missing(p: int, board: int, total: int) -> set[Point]:
    """Recover z from the known coordinate total. Bits index x,y,height."""
    holes = ((1 << p**3)-1) ^ board
    result = set()
    while holes:
        bit = holes & -holes
        q, w = divmod(bit.bit_length()-1, p)
        x, y = divmod(q, p)
        result.add((x, y, (total-x-y) % p, w))
        holes ^= bit
    return result


def predicted(p: int, h: Triple, k: int, ell: int) -> set[Point]:
    """The proposed endpoint and height-ratio exceptions, with overlaps merged."""
    expected = set()
    if ell == 1:
        expected.add((p-2, p-2, p-2, 0))
    if k == 1:
        expected.add((2, 2, 2, 0))
    if k % 2 and ell % 2:
        for i in range(3):
            a, b, c = h[i], h[(i+1) % 3], h[(i+2) % 3]
            if (b*b-c*c) % p or (a*a-4*b*b) % p:
                continue
            for t in (k, -ell):
                levels = [t % p]*3
                levels[i] = (2*(k-ell)-2*t) % p
                expected.add((levels[0], levels[1], levels[2], 0))
    return expected


def verify(p: int) -> tuple[Counter[int], Counter[int]]:
    shifts = {(stride, d): shift(p, stride, d)
              for stride in (p*p, p, 1) for d in range(p)}
    full = (1 << p**3)-1
    classes = Counter(orbit(p, h) for h in product(range(1, p), repeat=3))
    counts = Counter()
    expanded = Counter()
    for h, mult in sorted(classes.items()):
        points = prism(h)
        moves = {}
        for sign in (1, -1):
            moves[sign] = [[shifts[p*p, sign*x % p], shifts[p, sign*y % p],
                            shifts[1, sign*w % p]] for x, y, _, w in points]
            single = add(1, moves[sign])
            assert missing(p, full ^ single, 2*sign) == {
                tuple(sign*q % p for q in point) for point in points
            }
        positive = 1  # the empty sum is the origin
        for k in range(1, p-1):
            ell = p-1-k
            positive = add(positive, moves[1])
            board = positive
            for _ in range(ell):
                board = add(board, moves[-1])
            actual = missing(p, board, 2*(k-ell))
            expected = predicted(p, h, k, ell)
            if actual != expected:
                raise AssertionError((p, h, k, ell, actual, expected))
            counts[len(actual)] += 1
            expanded[len(actual)] += mult
    assert counts.total() == len(classes)*(p-2)
    assert expanded.total() == (p-1)**3*(p-2)
    return counts, expanded


def report(label: str, counts: Counter[int]) -> None:
    print(f"{label}: {counts.total()} cases, {counts[0]} complete, "
          f"{counts.total()-counts[0]} exceptional "
          f"({counts[1]} with one hole, {counts[2]} with two)")
    assert set(counts) <= {0, 1, 2}


def main() -> None:
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("One case is one height orbit and one ordered positive split of p-1.")
    total = Counter()
    ordered = Counter()
    for p in (5, 7, 11, 13, 17, 19):
        counts, expanded = verify(p)
        report(f"p={p}, {counts.total()//(p-2)} orbits", counts)
        total.update(counts)
        ordered.update(expanded)
    report("Orbit total", total)
    report("Including all ordered nonzero height triples by symmetry", ordered)
    print("Every computed missing set matched the predicted points exactly.")


if __name__ == "__main__":
    main()
