"""Explicit maximal disappearing rules. See ../CEILING.md.

Run with python3 -SB from this directory. The default mode checks the finite
certificate for the proof and exercises the constructions. No search or LP.
"""

from __future__ import annotations

import argparse
import json
from functools import cache
from itertools import product
from math import comb, gcd

from thirteen import Experiment, Row, Rows, counts, dot, inverse, transport

# Projected coordinates (a,b,c,u,v). The last two rows are candidates only.
POINTS = [
    tuple(map(int, string))
    for string in """
    11100 11200 21311 12222 01200 12111 02111 02211 11211 21211
    12100 02300 03122 11111 11110 11210 12221 12210 11101 02112
    11201 02101 02212 02201 21212 12112 21201 12101 03123 21312
    12211 02102 02202 21202 01101 02301
    """.split()  # noqa: SIM905
]
P = POINTS[:34]
Q = P[30]
NEGATIVE = {2, 10, 17, 18, 20, 26, 27, 29, 30, 33}
FIXED = {4, 11}
OMIT_ZERO = {30, 31, 32, 33}
H = (6, 10, 3, -3, 1)
R = [(2, 4, 1, -1, 0), (1, 2, 1, 0, 0), (1, 1, 0, 0, 0), (2, 3, 1, -1, 0)]
L = R[2]
LAST = (0, 0, 0, -1, 1)
UQ = (8, 6, 0, -7, -1)
SUPPORTS = [
    (3, 4, -2, -2, -1),
    (0, 2, -1, 1, 0),
    (1, 2, -1, 1, -1),
    (2, 2, -1, -2, 0),
    (4, 3, -1, -4, 0),
    (-1, 1, 0, 0, 1),
    (-1, 2, 0, 0, 0),
    (0, 0, 0, 0, 1),
    (0, 0, 0, 1, 0),
    (0, 1, 0, -1, 0),
    (1, 0, 0, -1, 1),
    (1, 0, 0, 0, 0),
    (1, 2, 0, 0, -2),
    (-1, 0, 1, 0, 0),
    (0, 2, 1, -2, -1),
    (1, -1, 1, -1, 2),
    (1, -1, 1, 0, 1),
    (-1, 0, 2, -1, 0),
    (-1, 0, 2, 1, -1),
    (4, -3, 2, -2, 6),
    (-1, -1, 3, -1, 1),
    (-1, -1, 3, 0, 0),
]
# Active alternatives, mandatory-tail and upper-bound forms for each exception.
EXCEPTIONS = {
    18: ({27, 33}, (-2, 1, 0, 0, 0), (1, 1, 0, 0, 0)),
    19: ({22, 28, 31, 32}, (0, 0, 1, 4, -3), (0, 2, 1, -1, 0)),
    20: ({4, 33}, (-2, 1, 0, 0, 0), (1, 1, 0, 0, 0)),
    23: ({4, 11, 21, 31, 32}, (0, 2, -1, 0, -3), (0, 2, -1, 0, 1)),
    34: ({32}, (0, 0, 0, 0, -1), (0, 0, 0, 0, 1)),
    35: ({4, 32}, (0, 0, 0, 0, -1), (0, 0, 0, 0, 1)),
}


def require(ok: bool, msg: str) -> None:
    if not ok:
        raise ArithmeticError(msg)


def plus(*rows: Row) -> Row:
    return tuple(map(sum, zip(*rows, strict=True)))


def scale(s: int, r: Row) -> Row:
    return tuple(s * x for x in r)


def parity(r: Row) -> Row:
    return tuple(x % 2 for x in r)


def sign(i: int) -> int:
    return -1 if i in NEGATIVE else 1


@cache
def face(i: int) -> Row:
    return plus((0,) * 5, *(f for f in SUPPORTS if dot(f, POINTS[i]) == 0))


def audit_projection() -> None:
    require(len(set(POINTS)) == 36, "points")
    require(all(dot(f, p) >= 0 for f in SUPPORTS for p in P), "supporting forms")
    require(all(16 <= dot(H, p) <= 30 and 1 <= dot(L, p) <= 3 for p in P), "heights")
    box = list(product(range(3), range(1, 4), range(1, 4), range(3), range(4)))
    require(set(P) <= set(box), "nonzero integral projection bounds")
    require(
        all(
            30 * p[j] < limit * dot(H, p)
            for p in P
            for j, limit in enumerate((3, 4, 4, 3, 4))
        ),
        "same box for nonzero integral projections in the cone through height 30",
    )
    survivors = {
        p for p in box if dot(H, p) <= 30 and all(dot(f, p) >= 0 for f in SUPPORTS)
    }
    require(survivors == set(POINTS), "projected integer points")
    top = {i for i, p in enumerate(P) if dot(H, p) == 30}
    require(
        top == {27, 28, 29, 30, 33} and all(P[i][4] > P[i][3] for i in top - {30}),
        "top",
    )
    require(plus(P[0], P[6], P[8]) == scale(2, Q), "exit identity")
    for i, p in enumerate(POINTS):
        eligible = {j for j, r in enumerate(P) if i != j and dot(face(i), r) == 0}
        if i == 30:
            require(dot(UQ, Q) == 12, "winner height")
            for j, r in enumerate(P):
                if j != 30:
                    require(
                        dot(UQ, r) > (12 if j in NEGATIVE else 0), f"winner cap {j}"
                    )
        elif i in EXCEPTIONS:
            others, b, u = EXCEPTIONS[i]
            require(
                eligible == others and dot(b, p) == -1 and dot(u, p) > 0, f"face {i}"
            )
            for j in others:
                z = P[j]
                require(
                    dot(b, z) >= (-5 if j in OMIT_ZERO else 0), f"mandatory {i}/{j}"
                )
                if j in FIXED:
                    require(dot(u, z) >= 0, f"fixed {i}/{j}")
                else:
                    require(
                        sign(i) == sign(j) and dot(u, z) > dot(u, p), f"cap {i}/{j}"
                    )
        else:
            require(not eligible, f"nonunique ray {i}")
    print(
        f"{len(box)} projected candidates, {len(survivors)} survivors, {len(SUPPORTS)} supports"
    )
    print("29 ordinary faces, 6 exceptional faces, 1 top fibre verified")


def restrict(r: Row) -> Row:
    """Restrict a form to the four-dimensional slice v=u."""
    return r[:3] + (r[3] + r[4],)


def audit_sizes() -> None:
    for d in (4, 5):
        stops = 14 if d == 4 else 30
        zero = [(0,) * d] + [p[:d] for p in P[:stops]] + [Q[:d]]
        require(len(set(map(parity, zero))) == 2**d, "zero-tail parities")
    nonzero = [p for i, p in enumerate(P) if i not in FIXED]
    require(len(set(map(parity, nonzero))) == 32, "nonzero-tail parities")
    require(all(p[3] == p[4] for p in P[:14] + [Q]), "four-dimensional slice")
    inverse([restrict(r) for r in R])
    inverse(R + [plus(R[0], LAST)])
    require(
        plus(*R, LAST) == H and tuple(dot(r, Q) for r in R) == (11, 7, 3, 9), "heights"
    )
    for i, p in enumerate(P):
        gap = tuple(dot(r, Q) - dot(r, p) for r in R)
        require(min(gap) >= 0 and min(dot(r, p) for r in R) >= 1, "positive counts")
        require(dot(plus(R[0], LAST), p) >= 1 and dot(R[3], p) >= 2, "extra counts")
        require(
            1 <= dot(plus(R[0], R[1], R[3], LAST), p) <= 27,
            "coordinatewise bound on fifth count",
        )
        if i < 14:
            require(sum(gap) > 0, "four-probe gap")
        constant = (
            dot((2, 2, 1, 2), gap)
            - dot(LAST, p)
            + int(i in OMIT_ZERO and i in NEGATIVE)
        )
        slope = gap[3] - int(i not in NEGATIVE | FIXED)
        require(constant > 0 and slope >= 0, f"cost gap {i}")
    print("Parity, unimodularity and all affine cost gaps verified")


def first_time(d: int) -> int:
    if d < 4:
        raise ValueError("at least four probes required")
    return 30 if d == 4 else 9 * d + 12


def count_map(d: int, t: int) -> Rows:
    """Add copies of other rows to one row to implement the desired costs."""
    delta = t - first_time(d)
    a, b = ((0, 0), (0, 1), (1, 0))[delta % 3]
    c = (delta - 11 * a - 7 * b) // 3
    if c < 0:
        raise ValueError("exit increment must be 0, 3, 6, 7 or at least 9")
    if d == 4:
        rows = [restrict(r) for r in R]
        rows[-1] = plus(
            rows[-1], *(scale(n, r) for n, r in zip((a, b, c, 0), rows, strict=True))
        )
        return rows
    k = d - 5
    rows = [r + (0,) * k for r in R]
    fifth = plus(
        rows[0],
        LAST + (0,) * k,
        scale(a, rows[0]),
        scale(1 + b, rows[1]),
        scale(c, rows[2]),
        rows[3],
    )
    rows.append(fifth)
    rows.extend(R[3] + tuple(int(i == j) for i in range(k)) for j in range(k))
    return rows


def audit_offsets() -> None:
    """Verify the identities in the proof of the spectrum for these cubes."""
    for n, i, terms in [
        (3, 18, [27, 33]),
        (4, 19, [28, 28, 32]),
        (4, 23, [4, 4, 21, 21, 32]),
        (6, 30, [2, 17, 17, 17, 18, 19, 19]),
        (21, 30, [17] * 11 + [21] * 3 + [26] + [28] * 3 + [29] * 4),
    ]:
        require(scale(n, P[i]) == plus(*(P[j] for j in terms)), f"identity {n}/{i}")
    for i, gap in {
        17: (0, 0, 0, 0, 1),
        27: (0, 1, 0, 0, -1),
        28: (0, 0, 0, 1, -1),
        29: (1, 0, 0, 0, -1),
        11: (0, 0, 1, 0, 0),
        2: (1, 0, 0, 0, 0),
        10: (0, 1, 0, 0, 0),
        12: (0, 0, 0, 1, 0),
    }.items():
        require(
            tuple(dot(r, Q) - dot(r, P[i]) for r in R + [LAST]) == gap,
            f"cost identity {i}",
        )
    for d in (4, 5, 6):
        for delta in range(40):
            try:
                a = count_map(d, first_time(d) + delta)
            except ValueError:
                require(delta in {1, 2, 4, 5, 8}, "missed time")
                continue
            require(delta not in {1, 2, 4, 5, 8}, "wrong time")
            inverse(a)
            require(
                sum(dot(r, Q[:d] + (0,) * max(0, d - 5)) for r in a)
                == first_time(d) + delta,
                "transport",
            )
    print("Five sign identities, eight cost identities and exit offsets verified")


def isolate(i: int, t: Row) -> Row:
    """Strict integral cut for a designated lifted corner, before transport."""
    k = len(t)
    p = P[i]
    b = scale(-1, L)
    u = UQ if i == 30 else L
    if i in EXCEPTIONS:
        _, b, u = EXCEPTIONS[i]
    s = sign(i)
    # Only at the top fibre can another active row have the opposite sign.
    a = 21
    h = a * (k + 1) if i == 30 else a
    w = tuple(-s * h * dot(u, p) if x else s * a for x in t)
    head = plus(scale(4, b), L, scale(h * sum(map(abs, t)), u))
    f = face(i)
    bound = sum(map(abs, w))
    growth = max([0] + [1 + bound - dot(head, z) for z in P if dot(f, z) > 0])
    g = plus(head, scale(growth, f)) + w
    div = gcd(*g)
    return tuple(x // div for x in g)


def experiment(d: int, t: int) -> Experiment:
    a = count_map(d, t)
    k = max(0, d - 5)
    gains, contacts = [], []
    for i, p in enumerate(P[:14] if d == 4 else P):
        tails = [(0,) * k] if i in FIXED else product((0, sign(i)), repeat=k)
        for tail in tails:
            if i in OMIT_ZERO and not any(tail):
                continue
            g = isolate(i, tail)
            gains.append(restrict(g) if d == 4 else g)
            contacts.append(p[:d] + tail)
    return transport(a, gains, contacts, [Q[:d] + (0,) * k])


def certificate(d: int, t: int, grid: bool) -> dict:
    gains, contacts, [q] = experiment(d, t)
    require(len(gains) == len(contacts) == 2**d - 2, "size")
    require(all(min(v) > 0 and sum(v) < t for v in contacts), "private costs")
    require(
        min(q) > 0 and sum(q) == t and all(dot(g, q) > 0 for g in gains), "first win"
    )
    require(
        len(set(map(parity, contacts + [q, (0,) * d]))) == 2**d, "physical parities"
    )
    for i, v in enumerate(contacts):
        require(
            all(
                (dot(g, v) < 0 if i == j else dot(g, v) > 0)
                for j, g in enumerate(gains)
            ),
            f"comparison {i}",
        )
    root = tuple(max(0, *column) for column in zip(*gains, strict=True))
    leaves = [tuple(x - y for x, y in zip(root, g, strict=True)) for g in gains]
    result = {
        "probes": d,
        "budget": t - 1,
        "rivals": len(gains),
        "minimum_rivals": len(gains),
        "root": root,
        "leaves": leaves,
        "deletion_witnesses": contacts,
        "next_word": q,
        "first_wins": [q],
        "maximum_score": max(map(max, [root, *leaves])),
        "verification": "parities, costs and private comparisons, with the descent proof in CEILING.md",
    }
    if grid:
        old = layer = 0
        for n in range(1, t + 1):
            for v in counts(d, n):
                if v != q:
                    require(
                        any(dot(r, v) < 0 for r in gains), f"unexpected weak win {v}"
                    )
                if n < t:
                    old += 1
                else:
                    layer += 1
        require(
            old == comb(d + t - 1, d) - 1 and layer == comb(d + t - 1, d - 1),
            "count grid",
        )
        result.update(
            verified_words=old,
            verified_next_words=layer,
            verification="all nonempty count vectors through the first win",
        )
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probes", type=int, nargs="?")
    parser.add_argument("budget", type=int, nargs="?")
    parser.add_argument(
        "--grid",
        action="store_true",
        help="also enumerate the old and first winning layers",
    )
    args = parser.parse_args()
    if args.probes is None and args.budget is None and not args.grid:
        audit_projection()
        audit_sizes()
        audit_offsets()
        for d in range(4, 10):
            t = first_time(d)
            c = certificate(d, t, d == 4)
            print(
                f"d={d} N={t - 1} rivals={c['rivals']} first={c['next_word']} max_score={c['maximum_score']}"
            )
            if d == 4:
                print(
                    f"Exhaustive check of {c['verified_words']} old and {c['verified_next_words']} next count vectors"
                )
        return
    d, n = args.probes, args.budget
    if d is None or n is None or not 4 <= d <= 10:
        parser.error(
            "supply both probes (4 to 10) and budget, or no arguments for the audit"
        )
    if n < first_time(d) - 1:
        parser.error(
            f"this construction needs a budget of at least {first_time(d) - 1}"
        )
    if args.grid and comb(n + 1 + d, d) > 300000:
        parser.error("use --grid only for at most 300000 vectors")
    try:
        result = certificate(d, n + 1, args.grid)
    except ValueError as err:
        parser.error(str(err))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
