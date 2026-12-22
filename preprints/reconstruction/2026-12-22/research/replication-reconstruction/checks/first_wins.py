"""A table with 2^d-d rivals and d-1 prescribed independent first wins.

Use python3 -SB first_wins.py 6 10 for the example in NEAR-PARITY.md.
For small inputs only. The independent checker enumerates count vectors.
"""

from __future__ import annotations

import argparse
import json
from itertools import combinations, product
from math import comb

from construct import Vector, dot, unit, verify, words


def make_table(d: int, n: int) -> dict[str, object]:
    k = d - 1
    if d < 2 or n % 2 or n < 2 * k:
        raise ValueError("Need d >= 2 and even N >= 2(d-1)")
    b = (n // 2 - k,) + (1,) * (k - 1)

    def counts(r: int, z: Vector) -> Vector:
        return (r,) + tuple(v + r * c for v, c in zip(z, b, strict=True))

    def row(a: int, p: Vector) -> Vector:
        # a*r + p.z in the original physical coordinates
        return (a - dot(p, b),) + p

    witnesses = []
    gains = []
    for x in product((0, 1), repeat=k):
        witnesses.append(counts(1, x))
        if any(x):
            gains.append(
                row(
                    3 * (k + 1) * sum(x) - 1, tuple(-3 * (k + 1) if i else 3 for i in x)
                )
            )
        else:
            gains.append(row(-1, tuple(3 * 2 ** (k - j - 1) for j in range(k))))
    for i in range(k):
        for size in range(1, k - i):
            for extra in combinations(range(i + 1, k), size):
                z = tuple(int(j == i) - int(j in extra) for j in range(k))
                witnesses.append(counts(2, z))
                p = tuple(
                    -2 if j == i else 2 * k if j in extra else -1 for j in range(k)
                )
                gains.append(row(3 + 4 * k * size, tuple(4 * v for v in p)))
    root = tuple(max(0, max(col)) for col in zip(*gains, strict=True))
    leaves = [tuple(a - g for a, g in zip(root, gain, strict=True)) for gain in gains]
    exits = [counts(2, unit(k, i)) for i in range(k)]
    target = 2**d - d
    if len(leaves) != target:
        raise ArithmeticError("Incorrect number of rivals")
    cap = 2 * (max(3 * 2 ** (k - 1), 8 * k) * (1 + sum(b)) + 4 * k * (k + 1) + 3)
    verify(d, n, root, leaves, exits[0], witnesses, target, cap=cap)
    first = [
        c
        for c in words(d, n + 1)
        if sum(c) == n + 1 and all(dot(c, g) > 0 for g in gains)
    ]
    if not set(exits) <= set(first) or any(c[0] != 2 for c in first):
        raise ArithmeticError("Incorrect first winning layer")
    return {
        "probes": d,
        "budget": n,
        "verified_words": comb(d + n, n) - 1,
        "verified_next_words": comb(d + n, n + 1),
        "minimum_rivals": target,
        "rivals": len(leaves),
        "root": root,
        "leaves": leaves,
        "next_word": exits[0],
        "prescribed_wins": exits,
        "first_wins": first,
        "deletion_witnesses": witnesses,
        "cap": cap,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("d", type=int)
    parser.add_argument("n", type=int)
    args = parser.parse_args()
    if args.d < 2 or args.n % 2 or args.n < 2 * (args.d - 1):
        parser.error("Need d >= 2 and even N >= 2(d-1)")
    print(json.dumps(make_table(args.d, args.n), indent=2))


if __name__ == "__main__":
    main()
