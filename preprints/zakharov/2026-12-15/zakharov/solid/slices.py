"""Enumerate the doubled middle-slice cases."""

import json
from itertools import combinations, product
from pathlib import Path


def cases():
    for t in [1, 2]:
        for e in range(t):
            for k in range(2 + 2 * t + 2 + 2):
                yield (t, e, k, 0)
    for e, k, l in product(range(2), range(5), range(5)):
        yield (0, e, k, l)


def sites(param):
    t, e, k, l = param

    def contain(x, y, z):
        if t:
            return (
                y >= 0
                and t * x - y >= (e, -1, -2 - e)[z]
                and t * x + y <= (k, 1 + t, 2 + 2 * t - k)[z]
            )
        return (0, 0, 0)[z] <= x + y <= (k, 2, 4 - k)[z] and (e, -1, -2 - e)[
            z
        ] <= x - y <= (l + e, 1, 2 - l - e)[z]

    return [
        (x, y, z)
        for x, y, z in product(range(-8, 9), range(-8, 9), range(3))
        if contain(x, y, z)
    ]


def cross(u, v):
    return (
        u[1] * v[2] - u[2] * v[1],
        u[2] * v[0] - u[0] * v[2],
        u[0] * v[1] - u[1] * v[0],
    )


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def search(p, models):
    rows = []
    for w in product(range(-4, 5), range(-4, 5), range(-8, 9)):
        if not any(w):
            continue
        vals = [dot(w, q) for q in p]
        mi = min(vals)
        m = max(vals) - mi
        if m <= 6:
            rows.append((w, -mi, tuple(i - mi for i in vals), m))
    rows.sort(key=lambda t: sum(map(abs, t[0])))
    axes = [r[0] for r in rows if sum(map(abs, r[0])) == 1] + [t[0] for t in rows]
    for w, x, h, m in rows:
        if m > 2:
            continue
        if m < 2:
            for v, u in combinations([(1, 0, 0), (0, 1, 0), (0, 0, 1)], 2):
                if abs(dot(cross(w, v), u)) == 1:
                    return (-2, [w, v, u], [x, 0, 0])
        for v, y, g, n in rows:
            if m == 2 and (n > 2 or any(i + j > 2 for i, j in zip(h, g))):
                continue
            a = cross(w, v)
            if not any(a):
                continue
            for u in axes:
                if abs(dot(a, u)) == 1:
                    return (-1 if m == 2 else -2, [w, v, u], [x, y, 0])
    for index in [1, 2, 3, 4, 9, 10, 11, 0, 5, 6, 7, 8]:
        sites = models[index]["points"]
        if len(sites) < len(p):
            continue
        opt = []
        for j in range(3):
            lo = min(t[j] for t in sites)
            hi = max(t[j] for t in sites)
            opt.append(
                [
                    (w, x + i, tuple(z + i for z in h))
                    for w, x, h, m in rows
                    if m <= hi - lo
                    for i in range(lo, hi + 1 - m)
                ]
            )
        pairs = {tuple(t[:2]) for t in sites}
        valid = set(map(tuple, sites))
        for w, x, h in opt[0]:
            for v, y, g in opt[1]:
                if any(t not in pairs for t in zip(h, g)):
                    continue
                a = cross(w, v)
                if not any(a):
                    continue
                for u, z, k in opt[2]:
                    if abs(dot(a, u)) == 1 and all(t in valid for t in zip(h, g, k)):
                        return (index, [w, v, u], [x, y, z])
    raise RuntimeError(p)


def solve():
    models = json.loads((Path(__file__).parent / "ten.json").read_text())
    records = []
    for ch in cases():
        s = sites(ch)
        j, A, o = search(s, models)
        det = dot(A[0], cross(A[1], A[2]))
        D = [cross(A[(i + 1) % 3], A[(i + 2) % 3]) for i in range(3)]
        inverse = [[det * n for n in q] for q in zip(*D)]
        records.append([ch, j, A, o, inverse])
    return records


if __name__ == "__main__":
    print(json.dumps(solve()))
