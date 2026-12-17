"""Exhaust the two profiles in THIRTYONE.md using only integer operations."""

from itertools import combinations_with_replacement
from math import comb


def balanced(n, k):
    return sum(comb((n + i) // k, 2) for i in range(k))


def populations(n, k, cap, low=0):
    if k == 0:
        if n == 0 and cap >= 0:
            yield ()
        return
    if n < k * low or balanced(n, k) > cap:
        return
    for a in range(low, n // k + 1):
        for row in populations(n - a, k - 1, cap - comb(a, 2), a):
            yield (a,) + row


def profiles(m):
    # x,y,z count ordinary two-color families with 0,1,2 matching vertices.
    for p, q, r in combinations_with_replacement(range(m + 1), 3):
        x, y, z = p, q - p, r - q
        yield (x, y, z, m - r)


def degree(s, loose):
    if s < 2:
        return 0
    if s == 2:
        return 2
    if loose:
        return 5 if s == 3 else 2 * s
    return 6 if s == 3 else 9 if s == 4 else 3 * s


def ordinary():
    for m in range(4, 17):
        trials, low, detail = 0, 0, 0
        for x, y, z, u in profiles(m):
            t = y + 2 * z
            k = 16 - m - x - y - z
            n = 32 - t
            if k < 0 or (k == 0 and n > 0):
                continue
            trials += 1
            if 2 * n - 2 * k + t > 9 * m:
                continue
            h = 6 * x + 5 * y + 3 * z + 4 * u
            cap = h + (27 - 2 * m) * m // (m - 1)
            for row in populations(n, k, cap):
                low += 1
                if t + sum(degree(i, True) for i in row) > 9 * m:
                    continue
                detail += 1
                if t + sum(degree(i, x + y > 0) for i in row) <= 9 * m:
                    raise ValueError((m, x, y, z, u, row))
        print("ordinary", m, trials, low, detail, 0)


def exceptional():
    # dimension, reserved colors, matches, private pairs in remaining colors, net identifiers, incidence discount
    for t in range(3):
        yield 1, 2, t, (9 - t) // 2, 0, 0
    for c in (3, 4):
        for t in range(5):
            yield 2, c, t, ((9 - t) // 2 if t >= 2 else (12 - t) // 2), -1, int(t <= 1)
    for c in range(4, 9):
        for t in range(c):
            yield 3, c, t, (9 - t) // 2, -5, 0


def saturated():
    counts = {d: [0, 0] for d in (1, 2, 3)}
    for d, c, a, ha, g, e in exceptional():
        for m in range(3, 17 - c):
            for x, y, z, u in profiles(m):
                t = a + y + 2 * z
                k = 16 - m - x - y - z - c
                n = 32 - t
                if k < 0 or (k == 0 and n > 0):
                    continue
                counts[d][0] += 1
                if 2 * n - 2 * k + t - e > 8 * m + 9:
                    continue
                counts[d][1] += 1
                h = ha + 6 * x + 5 * y + 3 * z + 3 * u
                if balanced(n, k) <= h + 26 - g - 2 * m:
                    raise ValueError((d, c, a, m, x, y, z, u, n, k))
    for d, v in counts.items():
        print("saturated", d, *v, 0)


if __name__ == "__main__":
    ordinary()
    saturated()
