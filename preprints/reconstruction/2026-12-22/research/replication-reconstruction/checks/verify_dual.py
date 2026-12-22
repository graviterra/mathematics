"""Independent exact exclusions of thirteen empty rays for four probes.

Run with Python 3.10+ and NumPy. Uses integer arithmetic only. The three
prunings are necessary conditions, not individually sufficient criteria.
No orbit or symmetry reduction. No project imports or builds.
"""

from itertools import combinations, product
from math import gcd

import numpy as np


def parity(v):
    return sum((a % 2) << j for j, a in enumerate(v))


def indices(m):
    while m:
        i = m.bit_length() - 1
        yield i
        m -= 1 << i


def compatible(P, indices_in, n):
    """Keep tuples passing all small positive integer tests.

    If u=sum(w_i p_i) satisfies |u| <= n gcd(u), the normalization of u
    is an old grid point that is a proper combination of selected points.
    We test all weights 1..6 (dropping repeated ratios). Missing a larger
    obstruction would only retain more candidates.
    """
    coords = [P[t] for t in indices_in]
    live = np.arange(len(coords[0]))
    for weights in product(range(1, 7), repeat=len(coords)):
        if gcd(*weights) == 1:
            total = sum(w * q[live] for w, q in zip(weights, coords, strict=True))
            live = live[np.sum(total, axis=1) > n * np.gcd.reduce(total, axis=1)]
    return live


def positive_tests(P, n):
    size = len(P)
    left, right = np.array(list(combinations(range(size), 2)), dtype=np.int64).T
    edges = [0] * size
    for h in compatible(P, (left, right), n):
        i, j = int(left[h]), int(right[h])
        edges[i] |= 1 << j

    triples = np.array(
        [
            (i, j, k)
            for i in range(size)
            for j in indices(edges[i])
            for k in indices(edges[i] & edges[j])
        ],
        dtype=np.int64,
    )
    tri = [[0] * size for _ in range(size)]
    for start in range(0, len(triples), 30000):
        t = triples[start : start + 30000]
        for i, j, k in t[compatible(P, t.T, n)].tolist():
            tri[i][j] |= 1 << k
    print(
        "Compatible pairs, triples:",
        sum(m.bit_count() for m in edges),
        sum(m.bit_count() for row in tri for m in row),
        flush=True,
    )
    return edges, tri


def separating_sides(P, y):
    """Masks of candidate sides of planes through this full-support y.

    Empty rays have a linear form vanishing at y, strictly positive on
    every selected ray other than y. Quotient by y to get q in R^3.
    Move the form until a selected nonzero q=a is tight. We may move
    generically so all other tight vectors are parallel to a. Quotient
    again by a, and consider the remaining planar directions. A strict
    separator for those directions belongs to an open angular sector.
    Each sector borders a line perpendicular to a nonzero projected
    point t=(x_i,z_i). The sign of x_i z_j-z_i x_j, with either sign of
    a tiny dot-product perturbation to break ties, tests both adjacent
    sectors. Either normal orientation is tested. Points parallel to a
    and y are allowed automatically. This relaxation is safe for an
    upper bound. Integer magnitudes during this calculation are at most
    2*(2*18**2)**2 since full support gives max(y)<=3 and n<=6.
    """
    q = y[3] * P[:, :3] - P[:, 3:4] * np.array(y[:3], dtype=np.int64)
    family = set()
    for a in q:
        if not np.any(a):
            continue
        j = int(np.argmax(np.abs(a)))
        u = a[j] * q - q[:, j : j + 1] * a
        x, z = (u[:, k] for k in range(3) if k != j)
        angle = x[:, None] * z - z[:, None] * x
        tie = x[:, None] * x + z[:, None] * z
        nonzero = (x != 0) | (z != 0)
        for first in (angle, -angle):
            for second in (tie, -tie):
                accept = (first > 0) | ((first == 0) & (second >= 0))
                packed = np.packbits(accept[nonzero], axis=1, bitorder="little")
                family.update(line.tobytes() for line in packed)
    rows = np.frombuffer(b"".join(sorted(family)), dtype=np.uint8).reshape(
        len(family), -1
    )
    all_bits = np.unpackbits(rows, axis=1, bitorder="little")
    bitlines = np.packbits(all_bits[:, : len(P)].T, axis=1, bitorder="little")
    return [int.from_bytes(line, "little") for line in bitlines], (1 << len(family)) - 1


def check(n):
    if n not in (5, 6):
        raise ValueError("Only budgets five and six were checked.")
    rays = sorted(
        (v for v in product(range(n + 1), repeat=4) if sum(v) <= n and gcd(*v) == 1),
        key=lambda v: (parity(v).bit_count(), parity(v), v),
        reverse=True,
    )
    P = np.array(rays, dtype=np.int64)
    size = len(P)
    classes = list(dict.fromkeys(map(parity, rays)))
    if len(classes) != 15:
        raise ArithmeticError("Expected every nonzero parity class")
    mask = {
        g: sum(1 << i for i, q in enumerate(rays) if parity(q) == g) for g in classes
    }
    print("Budget, primitive rays:", n, size, flush=True)
    edges, tri = positive_tests(P, n)
    polars = [separating_sides(P, y) for y in rays if min(y) > 0]
    all_options = [full for _, full in polars]
    options = [[m[i] for m, _ in polars] for i in range(size)]
    print(
        "Sides by full-support ray:", [a.bit_length() for a in all_options], flush=True
    )
    calls = 0

    def search(groups, allowed, selected, available):
        nonlocal calls
        calls += 1
        if not groups:
            raise ArithmeticError(f"Surviving candidate: {[rays[i] for i in selected]}")
        if not all(mask[g] & allowed for g in groups):
            return
        for i in indices(mask[groups[0]] & allowed):
            remaining = allowed & edges[i]
            for j in selected:
                remaining &= tri[j][i]
            if len(groups) > 1 and not remaining:
                continue
            updated = []
            for old, new in zip(available, options[i], strict=True):
                joint = old & new
                if not joint:
                    break
                updated.append(joint)
            else:
                search(groups[1:], remaining, selected + (i,), updated)

    pairs = 0
    for a, b in combinations(classes, 2):
        pairs += 1
        search(
            [g for g in classes if g not in (a, b)], (1 << size) - 1, (), all_options
        )
    print("Omissions, search nodes, survivors:", pairs, calls, 0, flush=True)


if __name__ == "__main__":
    check(5)
    check(6)
