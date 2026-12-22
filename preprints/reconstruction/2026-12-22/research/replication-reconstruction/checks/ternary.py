"""Graviterra. Integer tests of the block construction in TERNARY.md.

Run with python3 -ISB ternary.py, with assertions enabled.
"""

from collections import Counter
from itertools import pairwise, product

Matrix = list[list[int]]


def hadamard(b: int) -> Matrix:
    if b == 12:
        # Paley construction using the quadratic residues modulo 11.
        residues = {j * j % 11 for j in range(1, 11)}
        result = [[1] * 12] + [
            [1] + [1 if (j - i) % 11 in residues else -1 for j in range(11)]
            for i in range(11)
        ]
    else:
        result = [[(-1) ** ((i & j).bit_count()) for i in range(b)] for j in range(b)]
    for i, row in enumerate(result):
        for j, other in enumerate(result):
            assert sum(x * y for x, y in zip(row, other, strict=True)) == b * (i == j)
    return result


def tour(b: int, m: int) -> list[int]:
    assert b >= 4 and b % 2 == 0 and m >= b + 1 and (b >= 6 or m % 2 == 1)
    offsets = [sign * j for j in range(2, b // 2 + 1) for sign in (1, -1)]
    # Hierholzer on the middle edges. The two reserved cycles use +/- 1.
    outgoing = [[(i + j) % m for j in offsets] for i in range(m)]
    trail = [0]
    reverse = []
    while trail:
        if outgoing[trail[-1]]:
            trail.append(outgoing[trail[-1]].pop())
        else:
            reverse.append(trail.pop())
    assert reverse[0] == reverse[-1] == 0
    path = list(range(m)) + list(reversed(reverse))[:-1] + [(-i) % m for i in range(m)]
    expected = {(i, (i + j) % m) for i in range(m) for j in offsets + [1, -1]}
    assert Counter(path) == Counter({i: b for i in range(m)})
    assert set(zip(path, path[1:] + [0], strict=True)) == expected
    assert len(expected) == len(path) == b * m
    return path


def certify_plateau(
    b: int,
    m: int,
    first: list[int],
    columns: list[dict[int, int]],
    d: Matrix,
    inv: Matrix,
) -> int:
    """Check shorter joint witnesses. Scale v and the mesh by b**n."""
    n = b * m
    scaled_v = [0] * n
    for j, h in enumerate(columns, 1):
        for i, x in h.items():
            scaled_v[i] += first[i] * x * b ** (n - j)
    assert min(scaled_v) > 0
    step = b ** (2 * m + 3)
    initial = b * b
    longest = 0
    for rival, v in enumerate(scaled_v):
        amount = initial * sum(scaled_v)
        k = (amount + v - 1) // v
        gains = [initial] * n
        gains[rival] -= k
        residue = amount - k * v
        digits = 1 + (-residue + step - 1) // step
        for j in range(n - 2 * m - 2, 1, -1):
            digits, digit = divmod(digits, b)
            for i, x in columns[j - 1].items():
                gains[i] += digit * first[i] * x
        assert digits == 0
        assert (
            step <= sum(x * y for x, y in zip(gains, scaled_v, strict=True)) < 2 * step
        )
        assert gains[rival] < 0 and all(
            x > 0 for j, x in enumerate(gains) if j != rival
        )
        witness = [sum(x * y for x, y in zip(row, gains, strict=True)) for row in inv]
        assert min(witness) > 0
        actual = [sum(x * y for x, y in zip(row, witness, strict=True)) for row in d]
        assert actual == gains
        longest = max(longest, sum(witness))
    assert longest < 4 * step
    return longest


def certify(b: int, m: int) -> None:
    n = b * m
    h = hadamard(b)
    path = tour(b, m)
    visits = Counter()
    columns = []
    for block in path:
        start = b * block
        vec = dict(enumerate(h[visits[block]], start))
        columns.append(vec)
        visits[block] += 1

    first = [sum(col.get(i, 0) for col in columns[:m]) for i in range(n)]
    last = [sum(col.get(i, 0) for col in columns[-m:]) for i in range(n)]
    assert set(first + last) <= {-1, 1}

    d = [[int(i == j) for j in range(n)] for i in range(n)]
    for source, target in pairwise(columns):
        for (i, u), (j, v) in product(target.items(), source.items()):
            assert d[i][j] == 0
            d[i][j] = -u * v
    for i, row in enumerate(d):
        for j in range(n):
            row[j] *= first[i] * last[j]
    assert all(t in (-1, 0, 1) for row in d for t in row)

    # Candidate inverse from the geometric series. Test it by ordinary
    # multiplication without assuming any nilpotence properties.
    inv = [[int(i == j) for j in range(n)] for i in range(n)]
    accumulated = [0] * n
    for col in columns:
        for i, u in col.items():
            for j, val in enumerate(accumulated):
                inv[i][j] += u * val
        accumulated = [b * val + col.get(j, 0) for j, val in enumerate(accumulated)]
    for i, row in enumerate(inv):
        for j in range(n):
            row[j] *= last[i] * first[j]
    assert min(map(min, inv)) > 0
    vectors = list(zip(*inv, strict=True))
    for i, row in enumerate(d):
        for j, col in enumerate(vectors):
            assert sum(x * y for x, y in zip(row, col, strict=True)) == int(i == j)

    counts = list(map(sum, inv))
    total = sum(counts)
    assert total == b ** (n - 2 * m + 2) * sum(b**j for j in range(m)) ** 2
    assert total > b**n
    assert all(sum(x * y for x, y in zip(row, counts, strict=True)) == 1 for row in d)
    # Every rival is exposed before the first root win. Omitting that rival
    # from the gains also produces a witness for the shorter premise.
    for i, col in enumerate(vectors):
        witness = [s - x for s, x in zip(counts, col, strict=True)]
        assert min(witness) > 0 and sum(witness) < total
        witness[d[i].index(-1)] += 1
        assert sum(witness) < total
        gains = [sum(x * y for x, y in zip(row, witness, strict=True)) for row in d]
        assert gains[i] == -1 and all(g >= 0 for j, g in enumerate(gains) if i != j)
    print(f"b={b} m={m} n={n} cost={total}")
    longest = certify_plateau(b, m, first, columns, d, inv)
    print(f"  all private witnesses by {longest}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("Graviterra | Three score levels, exact costs and positive inverses")
    for b, m in [(4, 5), (4, 7), (8, 9), (8, 10), (12, 13), (12, 14)]:
        certify(b, m)
