"""Reproduce the ordered tetrahedron census in tetrahedron-binary.md.

Run with python3 -B validation/check_zakharov_binary_faces.py.
This finite check assumes the paper's numerical tests on each triangular
level. Their geometric necessity and the rationality of large levels are
separate questions. All comparisons and score calculations use integers.
"""

from collections import Counter, defaultdict
from collections.abc import Iterator
from functools import cache
from itertools import product

Edge = tuple[int, int, int, int]
Boundary = tuple[Edge, Edge, Edge]
Table = tuple[int, ...]
Levels = dict[int, list[Table]]
LOADS = range(5)
NINE_THREE = {(1, 4, 4), (3, 3, 3), (4, 4, 1)}
NINE_FOUR = {
    tuple(map(int, row))
    for row in ("0144", "0333", "0441", "1224", "1332", "1413", "2142", "2223", "3033")
}
NINE_FOUR |= {row[::-1] for row in NINE_FOUR}


@cache
def deficit(m: int, *others: int) -> bool:
    """Test an occupied average. Preserve repetitions in the list."""
    if m == 0 or 0 in others:
        return True
    gap = sum(4 - x for x in others)
    needed = min(m, 2) + (m == 4)
    if gap != needed:
        return gap > needed
    if m == 3:
        return others.count(3) == 2
    if m == 4:
        return 1 in others or others.count(3) == 3
    return True


@cache
def outer(i: int, a: int, b: int, j: int) -> bool:
    mass = i + a + b + j
    return (
        (mass < 9 or (i, a, b, j) in NINE_FOUR)
        and deficit(a, i, b) and deficit(b, a, j)
        and deficit(a, i, i, j) and deficit(b, i, j, j)
    )


def tables() -> Iterator[tuple[int, int, Table]]:
    """Enumerate all ordered levels scoring at least −8.

    With centroid load at most four, mass at most 17 implies score at most
    −9. The mass cap of 24 is an input. There is no upper score filter.
    """
    for c, a, b, d, e, f, g in product(LOADS, repeat=7):
        lines = ((a, c, e), (b, c, f), (d, c, g))
        if any(sum(line) >= 9 and line not in NINE_THREE for line in lines):
            continue
        if not all(deficit(c, *row) for row in ((a, e), (b, f), (d, g), (a, d, f), (b, e, g))):
            continue
        nine_i, nine_j, nine_k = b + c + f == 9, a + c + e == 9, d + c + g == 9
        rest = a + b + d + e + f + g + c
        for i, j, k in product(LOADS, repeat=3):
            n = rest + i + j + k
            score = 3 * n + 3 * c - i - j - k - 72
            if not 18 <= n <= 24 or score < -8:
                continue
            if (nine_i and n - i > 19) or (nine_j and n - j > 19) or (nine_k and n - k > 19):
                continue
            if not (outer(i, a, b, j) and outer(j, d, e, k) and outer(k, f, g, i)):
                continue
            if not (deficit(c, i, j, k) and deficit(c, i, d, e)
                    and deficit(c, j, f, g) and deficit(c, k, a, b)):
                continue
            yield score, n, (i, j, k, a, b, d, e, f, g, c)


def edges(t: Table, u: Table) -> Boundary:
    """Add the two boundary populations in cyclic order, omitting the centroid."""
    i, j, k = t[0] + u[0], t[1] + u[1], t[2] + u[2]
    return (
        (i, t[3] + u[3], t[4] + u[4], j),
        (j, t[5] + u[5], t[6] + u[6], k),
        (k, t[7] + u[7], t[8] + u[8], i),
    )


def neighbors(levels: Levels) -> Iterator[tuple[int, Boundary]]:
    """Pair levels of total score at least −1, ordering only their scores."""
    for a in range(-3, 3):
        for b in range(max(a, -1 - a), 3):
            for t in levels.get(a, ()):
                for u in levels.get(b, ()):
                    yield a + b, edges(t, u)


def distinguished(short: Levels, levels: Levels, maxima: dict[Edge, int]) -> Counter[Boundary]:
    """Stream the distinguished pairs and retain only surviving boundaries."""
    survivors: Counter[Boundary] = Counter()
    for a in range(-8, -2):
        for b in range(-6 - a, 3):
            for t in short.get(a, ()):
                for u in levels.get(b, ()):
                    x, y, z = edges(t, u)
                    if x not in maxima or y not in maxima or z not in maxima:
                        continue
                    ceiling = a + b + maxima[x] + maxima[y] + maxima[z]
                    if ceiling < 6:
                        continue
                    if (a, b, ceiling) != (-6, 2, 6):
                        raise AssertionError(f"Unexpected match {a=} {b=} {ceiling=} {t=} {u=}")
                    survivors[x, y, z] += 1
    return survivors


def check_corners(
    survivors: Counter[Boundary], levels: Levels, maxima: dict[Edge, int]
) -> None:
    """Under saturation, compare the three possible loads at the same vertex."""
    base = ((2, 4, 4, 4), (4, 4, 4, 4), (4, 4, 4, 2))
    rotations = {base[i:] + base[:i]: 2 for i in range(3)}
    if dict(survivors) != rotations:
        raise AssertionError(f"Unexpected distinguished boundaries {survivors=}")

    # A second pass avoids retaining every pair under every first edge.
    incident = {edge for boundary in survivors for edge in boundary}
    records: dict[Edge, set[tuple[int, Edge, Edge]]] = defaultdict(set)
    for score, (x, y, z) in neighbors(levels):
        if x in incident and score == maxima[x]:
            records[x].add((score, y, z))
    expected = {
        (2, 4, 4, 4): {(3, (4, 4, 7, 3), (3, 6, 6, 2))},
        (4, 4, 4, 4): {(4, (4, 4, 4, 6), (6, 4, 4, 4))},
        (4, 4, 4, 2): {(3, (2, 6, 6, 3), (3, 7, 4, 4))},
    }
    if records != expected:
        raise AssertionError(f"Maximum records differ from the paper {records=}")

    loads: dict[Edge, set[int]] = defaultdict(set)
    for x in sorted(records):
        for score, y, z in sorted(records[x]):
            if not (x[-1] == y[0] and y[-1] == z[0] and z[-1] == x[0]):
                raise AssertionError(f"Broken cyclic order {x=} {y=} {z=}")
            loads[x].add(y[-1])
            print(f"first={x} maximum={score} second={y} third={z}")
    for boundary, count in sorted(survivors.items()):
        possible = [loads[x] for x in boundary]
        if set.intersection(*possible):
            raise AssertionError(f"Consistent opposite corner {boundary=} {possible=}")
        print(f"pairs={count} scores=(-6, 2) ceiling=6 edges={boundary} "
              f"opposite={[sorted(s) for s in possible]} intersection=empty")


def verify() -> None:
    levels: Levels = defaultdict(list)
    short: Levels = defaultdict(list)
    for score, n, table in tables():
        levels[score].append(table)
        if n <= 19:
            short[score].append(table)
    counts = {
        s: (len(short[s]), len(rows) - len(short[s]))
        for s, rows in sorted(levels.items())
    }
    expected = {
        -8: (7413, 7083), -7: (3936, 7092), -6: (1248, 6506),
        -5: (420, 4398), -4: (126, 2877), -3: (6, 1870), -2: (0, 834),
        -1: (0, 360), 0: (0, 221), 1: (0, 42), 2: (0, 6),
    }
    if counts != expected:
        raise AssertionError(f"Level counts differ from the paper {counts=}")
    print("score   n=18..19   n=20..24")
    for s, (low, high) in counts.items():
        print(f"{s:5d} {low:10d} {high:10d}")
    print("  >=3          0          0")

    maxima: dict[Edge, int] = {}
    pairs: Counter[int] = Counter()
    for score, (x, _, _) in neighbors(levels):
        pairs[score] += 1
        maxima[x] = max(maxima.get(x, score), score)
    expected_pairs = {-1: 125844, 0: 68965, 1: 11442, 2: 3090, 3: 252, 4: 36}
    if len(maxima) != 1584 or dict(pairs) != expected_pairs:
        raise AssertionError(f"Adjacent pairs differ {len(maxima)=} {pairs=}")
    print(f"first edges={len(maxima)} adjacent pairs by score={dict(sorted(pairs.items()))}")

    survivors = distinguished(short, levels, maxima)
    check_corners(survivors, levels, maxima)
    print(f"Verified {sum(survivors.values())} surviving pairs, "
          f"{len(survivors)} rotations and no consistent opposite corner.")


if __name__ == "__main__":
    verify()
