"""Exterior tetrahedron payments at 121 old vertices. See TETRA.md."""
from itertools import combinations_with_replacement
from math import comb

from dense_prices import price_minima


def surplus() -> None:
    for old in range(4):
        for k in range(1, 4):
            for s in range(old + 4 - k):
                assert (s - 6)**2 >= 2*k*(6 - 2*old)
    for e in range(7):
        least = 100
        for active, h in enumerate((0, 4, 6, 9, 12)):
            w = 4 - e
            v = 4 - min(e, comb(4-active, 2))
            arrows = 4 if e == 6 else 8
            saving = 2*(24 - 2*arrows + 3*(w+v) - h)
            assert saving >= 4*max(0, -v)
            least = min(saving, least)
        print("conflicts", e, "minimum doubled saving", least)


def costs(m: int, u: int):
    # Relax each of the m-1 remaining private families. Assume one
    # color and price 26 for the additional omitted family D.
    rows = [(1, 1, 26), (2, 0, 26), (3, -1, 26), (4, -2, 26),
            (5, -3, 30), (5, -4, 50), (5, -5, 56)]
    for other in combinations_with_replacement(rows, m-1):
        singles = sum(c == 1 for c, v, p in other)
        colors = 26 - sum(c for c, v, p in other)
        slack = 12*u - 1098 - 26 - sum(p for c, v, p in other)
        if colors < 0 or slack < 0:
            continue
        loss = min(singles*(singles-1), 2*(3*colors//4), slack//4)
        yield sum(v for c, v, p in other) - loss


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    price_minima()
    surplus()
    for m in range(6, 10):
        lower = (1098 + 26*m + 11)//12
        results = []
        for u in range(lower, 113):
            v = min(costs(m, u))
            assert 12*v >= 1124 - 6*(m-1) - 12*u
            results.append(59+v)
        print("m", m, "starting U", lower, "outside both", results)
