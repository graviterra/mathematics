"""Thirteen rivals in four probes and an explicit lift. See THIRTEEN.md.

Python 3.10+, standard library only.  No search for the score rows.
"""

from __future__ import annotations

import argparse
import json
from fractions import Fraction
from itertools import product
from math import comb

Row = tuple[int, ...]
Rows = list[Row]
Experiment = tuple[Rows, Rows, Rows]


def dot(a: Row, b: Row) -> int:
    return sum(x * y for x, y in zip(a, b, strict=True))


def inverse(a: Rows) -> Rows:
    """Exact Gauss-Jordan inversion. Every map in the proof is unimodular."""
    n = len(a)
    m = [
        [Fraction(x) for x in r] + [Fraction(i == j) for j in range(n)]
        for i, r in enumerate(a)
    ]
    for j in range(n):
        p = next(i for i in range(j, n) if m[i][j])
        m[j], m[p] = m[p], m[j]
        scale = m[j][j]
        m[j] = [v / scale for v in m[j]]
        for i, r in enumerate(m):
            if i != j:
                m[i] = [x - r[j] * y for x, y in zip(r, m[j], strict=True)]
    if any(v.denominator != 1 for r in m for v in r[n:]):
        raise ArithmeticError("nonintegral inverse")
    return [tuple(int(v) for v in r[n:]) for r in m]


def transport(a: Rows, gains: Rows, contacts: Rows, wins: Rows) -> Experiment:
    """Move count vectors by a and gains by right multiplication by a^{-1}."""
    cols = list(zip(*inverse(a), strict=True))

    def move(vs: Rows) -> Rows:
        return [tuple(dot(r, v) for r in a) for v in vs]

    return [tuple(dot(g, r) for r in cols) for g in gains], move(contacts), move(wins)


def base(t: int) -> Experiment:
    """The time t of the first strict win is 8, or any integer >= 10."""
    if t != 8 and t < 10:
        raise ValueError("the four-probe formula needs t=8 or t>=10")
    # Coordinates in the lattice are (x,y,z,w), with g=x+y+2z, h=x+2y+2w.
    contacts = [
        (0, 0, 1, 0),
        (1, 0, 0, 0),
        (1, 0, 0, 1),
        (-1, 0, 1, 2),
        (-1, 0, 1, 1),
        (0, 1, 0, 0),
        (0, 1, 0, 1),
        (0, -1, 1, 3),
        (0, -1, 1, 2),
        (-1, -1, 2, 2),
        (1, 1, 0, -1),
        (-1, 1, 1, 0),
        (1, -1, 1, 1),
    ]
    gains = [
        (3, 7, -2, 8),
        (-1, 4, 4, 2),
        (1, 3, 10, -2),
        (7, 3, 10, -2),
        (7, 4, 4, 2),
        (4, -1, 6, 2),
        (3, 1, 8, -2),
        (3, 3, 8, -2),
        (4, 11, 6, 2),
        (3, 6, 1, 3),
        (1, 1, 1, 3),
        (3, 1, 1, 3),
        (1, 6, 1, 3),
    ]
    if t == 8:
        a = [(0, 0, 1, 0), (0, 1, 0, 1), (1, 1, 1, 0), (3, 3, 4, 1)]
    else:
        k, odd = divmod(t, 2)
        g = (1, 1, 2, 0)
        c, d = ((1, 2, 1, 1), (1, 2, 2, 1)) if odd else ((1, 1, 3, 0), (2, 3, 2, 1))
        last = tuple(y + (k - 5 + odd) * x for x, y in zip(g, d, strict=True))
        a = [g, (1, 1, 1, 1), c, last]
    return transport(a, gains, contacts, [(0, 0, 1, 1)])


def lift(old: Experiment, t: int, final: bool) -> Experiment:
    """Add one probe at the same exit time and 2^n-1 more rivals."""
    g, v, q = old
    n = len(q[0])
    b = t - n
    if b <= n or any(min(r) <= 0 for r in v + q):
        raise ArithmeticError("need positive old vectors and t>2n")
    # Temporary coordinates are (x_1,...,x_n,h).
    gains = [r + (1 + max(sum(max(0, -x) for x in r), dot(r, q[0])),) for r in g]
    contacts = [r + (0,) for r in v]
    winners = [r + (0,) for r in q] + [(1,) * (n + 1)]
    for s in product((0, 1), repeat=n):
        if all(s):
            continue
        contacts.append(s + (1,))
        gains.append(tuple(-2 if bit else 2 * t for bit in s) + (2 * sum(s) - 1,))
    e = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    if final:
        a = [row + (b - 1 if i == 0 else 0,) for i, row in enumerate(e)]
        a.append((0,) * n + (1,))
    else:
        a = [r + (1,) for r in e[:-1]]
        a.append(e[0] + (2,))
        a.append(tuple(x - y for x, y in zip(e[-1], e[0], strict=True)) + (b - n - 1,))
    return transport(a, gains, contacts, winners)


def experiment(d: int, t: int) -> Experiment:
    if d < 4 or t < 2 * d - 1 or t in (7, 9):
        raise ValueError("need d>=4, t>=2d-1, and either t=8 or t>=10")
    table = base(t)
    for n in range(4, d):
        table = lift(table, t, n + 1 == d)
    return table


def counts(d: int, n: int):
    if d == 1:
        yield (n,)
    else:
        for k in range(n + 1):
            for tail in counts(d - 1, n - k):
                yield (k,) + tail


def certificate(d: int, t: int) -> dict:
    gains, contacts, wins = experiment(d, t)
    if len(gains) != 2**d - d + 1 or len(wins) != d - 3 or len(set(wins)) != len(wins):
        raise ArithmeticError("unexpected size")
    if any(min(p) < 0 or not 0 < sum(p) < t for p in contacts):
        raise ArithmeticError("bad private word")
    if any(min(p) < 0 or sum(p) != t for p in wins):
        raise ArithmeticError("bad exit word")
    for i, p in enumerate(contacts):
        if not all(
            (dot(r, p) < 0 if i == j else dot(r, p) > 0) for j, r in enumerate(gains)
        ):
            raise ArithmeticError("failed private comparison")
    root = tuple(max(0, *col) for col in zip(*gains, strict=True))
    leaves = [tuple(x - y for x, y in zip(root, r, strict=True)) for r in gains]
    old = 0
    for n in range(1, t):
        for p in counts(d, n):
            if not any(dot(r, p) < 0 for r in gains):
                raise ArithmeticError(f"missing strict blocker at {p}")
            old += 1
    layer = list(counts(d, t))
    weak = {p for p in layer if all(dot(r, p) >= 0 for r in gains)}
    if weak != set(wins) or not all(dot(r, p) > 0 for p in wins for r in gains):
        raise ArithmeticError("incorrect first wins")
    if old != comb(d + t - 1, d) - 1 or len(layer) != comb(d + t - 1, d - 1):
        raise ArithmeticError("incomplete count grid")
    return {
        "probes": d,
        "budget": t - 1,
        "verified_words": old,
        "verified_next_words": len(layer),
        "rivals": len(leaves),
        "minimum_rivals": len(leaves),
        "root": root,
        "leaves": leaves,
        "deletion_witnesses": contacts,
        "next_word": wins[0],
        "first_wins": wins,
        "maximum_score": max(map(max, [root, *leaves])),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probes", type=int)
    parser.add_argument(
        "budget", type=int, help="last blocked cost, one less than the first win"
    )
    ns = parser.parse_args()
    d, n = ns.probes, ns.budget
    if not 4 <= d <= 7 or n < 2 * d - 2 or n in (6, 8) or comb(d + n + 1, d) > 300000:
        parser.error(
            "use a small instance with 4..7 probes, N>=2d-2, N=7 or N>=9, and <=300000 vectors"
        )
    print(json.dumps(certificate(d, n + 1), indent=2))


if __name__ == "__main__":
    main()
