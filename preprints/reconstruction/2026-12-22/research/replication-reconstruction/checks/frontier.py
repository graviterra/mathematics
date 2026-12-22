"""Integer score tables on the entire rank frontier. See FRONTIER.md.

Use python3 -SB frontier.py [probes budget rank]. The default checks examples.
The optional --grid switch also enumerates all old and next counts on small grids.
"""

from __future__ import annotations

import argparse
import json
from fractions import Fraction
from itertools import product
from math import comb, gcd

import ceiling as top
from ceiling import plus, require, scale
from thirteen import Experiment, Rows, counts, dot, transport


def permute(data: Experiment, order: tuple[int, ...]) -> Experiment:
    def change(rows: Rows) -> Rows:
        return [tuple(r[j] for j in order) for r in rows]

    return change(data[0]), change(data[1]), change(data[2])


def single(n: int, t: int) -> Experiment:
    gains, v, w = top.experiment(n, t)
    tight = []
    for g, p in zip(gains, v, strict=True):
        row = plus(scale(sum(p), g), (-dot(g, p),) * n)
        div = gcd(*row)
        tight.append(tuple(x // div for x in row))
    last = 3 if n == 4 else 4
    order = (2,) + tuple(j for j in range(n) if j not in (2, last)) + (last,)
    return permute((tight, v, w), order)


def four(t: int) -> Experiment:
    indices = [i for i in range(14) if i != 2]
    q = top.Q
    diff = plus(top.P[2], scale(-1, q))
    require(
        scale(4, top.P[6]) == plus(top.P[7], top.P[12], q, scale(-1, diff)),
        "lower endpoint",
    )
    require(
        scale(4, top.P[8]) == plus(top.P[3], top.P[7], q, scale(2, diff)),
        "upper endpoint",
    )
    r1, r2, r3, r4 = map(top.restrict, top.R)
    b = t % 3 or 3
    c = (t - 7 * b - 9) // 3
    rows = [r3, r2, r1, plus(r4, scale(-1, r1), scale(b - 1, r2), scale(c - 1, r3))]
    return transport(
        rows,
        [top.restrict(top.face(i)) for i in indices],
        [top.P[i][:4] for i in indices],
        [q[:4], top.P[2][:4]],
    )


def five_rivals(t: int, rank: int) -> Experiment:
    gains = [(0, 2, 1), (3, -3, 1), (3, 1, -3), (2, -1, -1), (1, 0, 2)]
    v = [(1, 0, 0), (1, 1, 0), (1, 0, 1), (1, 1, 1), (2, 1, -1)]
    w = [(2, 1, 0), (2, 0, 1)][:rank]
    a = 1 if t % 2 else (2 if rank == 1 or t % 4 == 0 else 4)
    c = (t - a) // 2
    if rank == 1:
        rows = [(1, 0, 0), (1, 1, 1), (c - 2, a - 1, a)]
    elif a == 1:
        rows = [(1, 0, 0), (1, 1, 0), (c - 2, 0, 1)]
    else:
        u = next((c + e) // a - 1 for e in (1, -1) if (c + e) % a == 0)
        rows = [(1, 1, 0), (u, 0, 1), (c - u - 1, a - 1, a - 1)]
    return transport(rows, gains, v, w)


def four_rivals(t: int) -> Experiment:
    if t % 2:
        r = s = 1
        a = (t + 1) // 2
        y = 2
    else:
        size = t // 2 - (1 if t % 4 == 0 else 2)
        r = (-pow(t, -1, size)) % size
        s = size - r
        a = (t * r + 1) // size
        y = (t - 4) // 2
    b = t - a
    require(a * s - b * r == 1 and 0 < 2 * r < a and 0 < 2 * s < b, "unimodular pair")
    rows = [(a - 2 * r, b - 2 * s, t - 2 - 2 * y), (r, s, y), (r, s, y + 1)]
    if t % 2:
        rows.reverse()
    gains = [(0, 1, 3 * t), (1, 0, 3 * t), (2 * a - r, 2 * b - s, 0), (r, s, 1)]
    v = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (b, -a, 1)]
    w = [(1, 1, 0), (s - b, a - r, 1), (s, -r, 1)]
    return transport(rows, gains, v, w)


def lift(data: Experiment, t: int) -> Experiment:
    g, v, w = data
    n = len(w[0])
    require(t > 2 * n, "short budget")
    gains = [r + (1 + max(dot(r, w[0]), sum(max(0, -x) for x in r)),) for r in g]
    contacts = [p + (0,) for p in v]
    winners = [p + (0,) for p in w] + [(1,) * (n + 1)]
    for mask in product((0, 1), repeat=n):
        if not all(mask):
            contacts.append(mask + (1,))
            gains.append(tuple(-1 if bit else t for bit in mask) + (sum(mask),))
    e = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    rows = [row + (1,) for row in e[:-1]] + [
        e[0] + (2,),
        plus(e[-1], scale(-1, e[0])) + (t - 2 * n - 1,),
    ]
    return transport(rows, gains, contacts, winners)


def experiment(d: int, t: int, rank: int) -> Experiment:
    if d < 3 or t < 9 * d + 21 or not 1 <= rank <= d:
        raise ValueError("need d>=3, T>=9d+21 and 1<=rank<=d")
    if rank == d:
        data = four_rivals(t)
    elif d == 3 or rank == d - 1:
        data = five_rivals(t, min(2, rank))
    elif rank == d - 2:
        data = four(t)
    else:
        data = single(d - rank + 1, t)
    while True:
        g, v, w = data
        n = len(w[0])
        require(
            all(min(p) > 0 and p[-1] > (d - n) * p[0] for p in v + w),
            "positive transport",
        )
        if n == d:
            break
        data = lift(data, t)
    modulus = len(g) * t + 1
    strict = [plus(scale(modulus, row), (-i,) * d) for i, row in enumerate(g, 1)]
    return strict, v, w


def independent(w: Rows) -> bool:
    """Exact row elimination over the rationals."""
    a = [list(map(Fraction, p)) for p in w]
    i = 0
    for j in range(len(w[0])):
        pivot = next((k for k in range(i, len(w)) if a[k][j]), None)
        if pivot is None:
            continue
        a[i], a[pivot] = a[pivot], a[i]
        for k in range(i + 1, len(w)):
            b = a[k][j] / a[i][j]
            a[k] = [x - b * y for x, y in zip(a[k], a[i], strict=True)]
        i += 1
    return i == len(w)


def certificate(d: int, t: int, rank: int, grid: bool = False) -> dict:
    g, v, w = experiment(d, t, rank)
    m = 5 if d == 3 and rank == 1 else 2**d - 1 - rank
    require(
        len(g) == len(v) == m and len(w) == rank and independent(w),
        "cardinality or rank",
    )
    require(
        all((x + i) % (m * t + 1) == 0 for i, row in enumerate(g, 1) for x in row),
        "distinct priorities through the first winning layer",
    )
    for i, p in enumerate(v):
        require(
            0 < sum(p) < t
            and all(
                (dot(r, p) < 0 if i == j else dot(r, p) > 0) for j, r in enumerate(g)
            ),
            f"private signs {i}",
        )
    require(all(sum(p) == t and all(dot(r, p) > 0 for r in g) for p in w), "first wins")
    root = tuple(max(0, *col) for col in zip(*g, strict=True))
    leaves = [plus(root, scale(-1, row)) for row in g]
    result = {
        "probes": d,
        "budget": t - 1,
        "rivals": m,
        "rank": rank,
        "priority_modulus": m * t + 1,
        "root": root,
        "leaves": leaves,
        "deletion_witnesses": v,
        "first_wins": w,
        "maximum_score": max(map(max, [root, *leaves])),
        "verification": "private signs, costs, priorities and rank, with the proof in FRONTIER.md",
    }
    if grid:
        total = 0
        wins = set(w)
        for n in range(1, t + 1):
            for p in counts(d, n):
                total += 1
                values = {dot(row, p) for row in g}
                require(len(values) == m and 0 not in values, f"tie at {p}")
                require((min(values) > 0) == (p in wins), f"wrong winner at {p}")
        require(total == comb(t + d, d) - 1, "grid size")
        result.update(
            verified_vectors=total,
            verification="all nonempty counts through the first win, including absence of ties",
        )
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", nargs="*", type=int, metavar="integer")
    parser.add_argument("--grid", action="store_true")
    args = parser.parse_args()
    if not args.instance and not args.grid:
        for d in range(3, 8):
            start = 9 * d + 21
            tested = 0
            for t in range(start, start + 12):
                for rank in range(1, d + 1):
                    certificate(d, t, rank, d == 3 and t == start)
                    tested += 1
            print(
                f"d={d} T={start}..{start + 11}, all ranks verified in {tested} constructions"
            )
        print(f"Exhaustive d=3, T=48, all ranks, {comb(51, 3) - 1} vectors per table")
        return
    if len(args.instance) != 3:
        parser.error("supply probes, last blocked budget and rank together")
    d, n, r = args.instance
    if not 3 <= d <= 10 or n < 9 * d + 20 or not 1 <= r <= d:
        parser.error("use 3..10 probes, N>=9d+20 and rank between 1 and d")
    if args.grid and comb(n + d + 1, d) > 800000:
        parser.error("use --grid only with at most 800000 count vectors")
    print(json.dumps(certificate(d, n + 1, r, args.grid), indent=2))


if __name__ == "__main__":
    main()
