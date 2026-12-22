"""Exhaust each control centre through 15 controls, using pure Python 3.10+."""

from collections import Counter
from fractions import Fraction
from functools import reduce
from operator import xor


def syndrome(x):
    return reduce(xor, (j + 1 for j in range(x.bit_length()) if (x >> j) & 1), 0)


def rank(columns):
    pivots = {}
    for column in columns:
        while column:
            lead = column.bit_length() - 1
            if lead not in pivots:
                pivots[lead] = column
                break
            column ^= pivots[lead]
    return len(pivots)


def require(ok, *where):
    if not ok:
        raise AssertionError(where)


def check(m):
    q = 2**m
    k = q - 1
    n = 2**k
    colours = tuple(map(syndrome, range(n)))
    require(Counter(colours) == {c: n // q for c in range(q)}, m)
    coordinate_mask = (1 << m) - 1
    flat = 0
    for x in range(n):
        neighbours = [x ^ (1 << j) for j in range(k)]
        seen = [colours[x]] + [colours[u] for u in neighbours]
        require(sorted(seen) == list(range(q)), m, x, seen)
        # Column zero is the unmodified data bit, with coefficient 1.
        # The higher bits are the satellite corrections for each mark.
        columns = [1] * q
        for j, colour in enumerate(seen[1:], start=1):
            for c in (seen[0], colour):
                if c:
                    columns[c] ^= 1 << j
        require(rank(columns) == q, m, x, columns)
        require(any((c == 1) != (seen[0] == 1) for c in seen[1:]), m, x)
        # Coordinate subcube of the same density as one syndrome class.
        flat += all((x & coordinate_mask == 0) == (u & coordinate_mask == 0)
                    for u in neighbours)
    require(flat * q == n * (q - 1 - m), m, flat)
    print(f"m={m}  controls={k}  centres={n}  positive rank={q}  "
          f"flip rate=1/{q}  syndrome covariance=0  "
          f"coordinate covariance={Fraction(flat, n)}")


if __name__ == "__main__":
    for bits in range(1, 5):
        check(bits)
