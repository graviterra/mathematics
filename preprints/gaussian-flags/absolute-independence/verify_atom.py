"""The rational three-bit median model, checked by exact type counts."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations

POINTS = frozenset(range(1, 8))
LINES = tuple(
    sorted({tuple(sorted((a, b, a ^ b))) for a, b in combinations(POINTS, 2)})
)
TRI = 8


def contributions(
    line: tuple[int, ...], outside: int, removed: int, marked: bool
) -> tuple[Counter[int], Counter[int]]:
    """Primitive slots in one three-dimensional copy and its outside subspace."""
    if removed in line:
        slot = 1 << line.index(removed) if marked else 0
        combined = Counter(
            [slot] + [slot | (1 << i) for i, p in enumerate(line) if p != removed]
        )
    else:
        slot = 0
        combined = Counter([TRI, slot])
    return combined, combined.copy() if outside == removed and marked else (
        Counter() if outside == removed else Counter([slot])
    )


def counts(
    line: tuple[int, ...], outside: int, m: int, n: int
) -> tuple[Counter[int], Counter[int]]:
    """Counter keys 0..7 indicate scalar truth patterns, 8 the triangle."""
    full = Counter({0: 13 * m + 10 * n, 7: 10 * m + 13 * n})
    inside = Counter({7: 10 * m + 13 * n})
    for removed in POINTS:
        for marked, copies, dual_copies in (
            (False, m + 2 * n, 2 * m + n),
            (True, 2 * m, 2 * n),
        ):
            a, b = contributions(line, outside, removed, marked)
            for t, slots in a.items():
                dual = t ^ 7 if t != TRI else TRI
                full[t] += copies * slots
                full[dual] += dual_copies * slots
                inside[t] += copies * b[t]
                inside[dual] += dual_copies * (slots - b[t])
    return full, inside


def check_geometry() -> None:
    for z in POINTS:
        vertices = {line for line in LINES if z not in line}
        assert len(vertices) == 4
        edges = {p: frozenset(v for v in vertices if p not in v) for p in POINTS - {z}}
        assert len(set(edges.values())) == 6 and all(
            len(e) == 2 for e in edges.values()
        )
        for triple in combinations(edges, 3):
            triangle = len(set.union(set(), *(edges[p] for p in triple))) == 3
            assert triangle == (tuple(sorted(triple)) in LINES)
    for a, b, c in permutations(POINTS, 3):
        if a ^ b != c:
            transform = {
                v: (a if v & 1 else 0) ^ (b if v & 2 else 0) ^ (c if v & 4 else 0)
                for v in POINTS
            }
            assert set(transform.values()) == POINTS
            assert all(
                tuple(sorted(transform[v] for v in line)) in LINES for line in LINES
            )


def determinant(a: tuple[int, ...], b: tuple[int, ...], c: tuple[int, ...]) -> int:
    return sum(
        a[i] * (b[(i + 1) % 3] * c[(i + 2) % 3] - c[(i + 1) % 3] * b[(i + 2) % 3])
        for i in range(3)
    )


def check_bases() -> None:
    """Every tree change of basis used for an outside point is unimodular."""
    checked = 0
    for removed in POINTS:
        vertices = [line for line in LINES if removed not in line]
        edge = {}
        for p in POINTS - {removed}:
            i, j = [k for k, v in enumerate(vertices) if p not in v]
            edge[p] = tuple(int(s == i) - int(s == j) for s in range(3))
        for line in LINES:
            for outside in POINTS - set(line):
                if removed not in line:
                    a, b, c = (edge[p] for p in line)
                    assert any(
                        tuple(i * x + j * y for x, y in zip(a, b)) == c
                        for i in (-1, 1)
                        for j in (-1, 1)
                    )
                    choices = (
                        POINTS - set(line) - {removed}
                        if outside == removed
                        else {outside}
                    )
                    assert all(abs(determinant(a, b, edge[p])) == 1 for p in choices)
                else:
                    a, b = (edge[p] for p in line if p != removed)
                    assert abs(determinant(a, b, edge[outside])) == 1
                checked += 1
    assert checked == 196
    print("Integral tree and triangle bases checked on all 196 deletion cases")


def check_counts(m: int, n: int) -> None:
    dim = 128 * (m + n)
    for line in LINES:
        for outside in POINTS - set(line):
            a, b = counts(line, outside, m, n)
            assert a == Counter(
                {
                    0: 28 * m + 24 * n,
                    7: 24 * m + 28 * n,
                    TRI: 20 * (m + n),
                    **{
                        i: 4 * m + 8 * n if i.bit_count() == 1 else 8 * m + 4 * n
                        for i in range(1, 7)
                    },
                }
            )
            assert a == b + b
            assert sum(a.values()) + a[TRI] == dim
            for i, j in permutations((1, 2, 4), 2):
                assert sum(a[x] for x in range(8) if x & i) + a[TRI] == dim // 2
                assert sum(a[x] for x in range(8) if x & i and x & j) == dim // 4
            assert Q(dim - a[0] - a[7], dim) - Q(1, 2) == Q(3, 32)
    print(
        "copies", (m, n), "dimension", dim, "all 28 splits, gain 3/32, residuals 0, 0"
    )


def vectors(block: int, i: int) -> list[tuple[int, ...]]:
    if block == TRI:
        return [[(1, 0)], [(0, 1)], [(1, 1)]][i]
    return [(1,)] if block & (1 << i) else []


def rank_mod(rows: list[tuple[int, ...]], prime: int) -> int:
    pivots = {}
    for row in rows:
        v = [x % prime for x in row]
        for k in range(len(v)):
            x = v[k]
            if not x:
                continue
            if k not in pivots:
                pivots[k] = [u * pow(x, -1, prime) % prime for u in v]
                break
            v = [(a - x * b) % prime for a, b in zip(v, pivots[k])]
    return len(pivots)


def histories() -> None:
    """Compute sums on all pairs of the nine types, independently of the formulas."""
    hist, _ = counts((1, 2, 3), 4, 1, 1)
    for prime in (2, 3, 5, 101):
        gate = digit = 0
        for u, num in hist.items():
            for mask in range(8):
                gate += num * rank_mod(
                    [a for i in range(3) if mask & (1 << i) for a in vectors(u, i)],
                    prime,
                )
            for v, other in hist.items():
                digit += (
                    num
                    * other
                    * rank_mod(
                        [
                            tuple(x * y for x in a for y in b)
                            for i in range(3)
                            for a in vectors(u, i)
                            for b in vectors(v, i)
                        ],
                        prime,
                    )
                )
        # The intersection in any triangle factor vanishes.
        sp1 = Q(gate - hist[7], 256 * 8)
        sp2 = Q(digit - hist[7] ** 2, 256**2)
        assert (sp1, sp2, sp1 - sp2) == (Q(139, 256), Q(511, 1024), Q(45, 1024))
    print(
        "Quarter spreads on 81 digit pairs and 72 magnitude cases, difference 45/1024"
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O. Assertions must be enabled.")
    check_geometry()
    assert rank_mod([(1, 1), (1, 1)], 2) == 1
    assert rank_mod([(1, 1), (1, 0)], 3) == 2
    check_bases()
    for m, n in ((1, 0), (0, 1), (1, 1)):
        check_counts(m, n)
    histories()
