"""Verify actual summands independently in the original coordinates."""
from itertools import combinations_with_replacement, product
from random import Random

from check_affine import templates
from check_templates import AXES, CORNERS, heights
from cube_cover import witness


def allowed(colors):
    return set(CORNERS) | {(*v, *axis) for axis, c in zip(AXES, colors, strict=True)
                           for v in heights(c)}


def check(p, colors, pts, q):
    rows = witness(p, colors, q)
    assert all(pt in pts and n > 0 for pt, n in rows)
    assert sum(n for pt, n in rows) == p-1
    assert all((sum(n*pt[i] for pt, n in rows)-x) % p == 0 for i, x in enumerate(q))
    assert len({pt[2:] for pt, _ in rows if 0 in pt[2:]}) <= 3
    assert len({i for pt, _ in rows if 0 in pt[2:] for i in range(2, 5) if pt[i]}) <= 2
    assert len(rows) <= 7
    return len(rows)


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for args in [(3.5, (0,)*6, (0,)*5), (3, (1.5,)*6, (0,)*5), (5, (0,)*6, (0,0,0.5,0,0))]:
        try:
            witness(*args)
        except TypeError:
            continue
        raise AssertionError("Nonintegral input accepted")
    for p in (3, 5):
        n = 0
        for pairs in templates():
            colors = sum(pairs, ())
            pts = allowed(colors)
            assert len(pts) == 42
            for target in product(range(p), repeat=5):
                check(p, colors, pts, target)
                n += 1
        assert n == 54*p**5
        print(f"Modulus {p}: all {n} targets across the 54 representatives")
    rng = Random(20261216)
    n, peak = 0, 0
    for colors in product(range(4), repeat=6):
        pts = allowed(colors)
        for p in (7, 9, 11, 13, 15, 27, 97, 2**127-1, 10**100+1):
            P = (p-1)//2
            a = 2*rng.randint(1, (p+1)//6)
            B = (p-1+a)//2
            for target in (tuple(rng.randrange(-p, p) for _ in range(5)),
                           (-2, 2, 0, 2*rng.randint(1, P-1), p-1),
                           (2*B, 2*B, 2*rng.randint(0, a//2), a, p+1-a),
                           (p+1, p-1, 0, p-3, p-1)):
                peak = max(peak, check(p, colors, pts, target))
                n += 1
    print(f"All 4096 colorings: {n} direct tests including both exceptions and 10^100+1")
    print(f"Largest number of summand groups in that sweep: {peak}")
    n = 0
    for p in range(7, 40, 2):
        for C, B, A in combinations_with_replacement(range(1, p), 3):
            if A+B+C != 2*p-1:
                continue
            for x, y in product(range(4), repeat=2):
                colors = (x, y)*3
                pts = allowed(colors)
                for r in range(0, p, 2):
                    check(p, colors, pts, (2*B, 2*C, r, r, r))
                    n += 1
    print(f"Additional transverse and single-axis checks: {n}")


if __name__ == "__main__":
    main()

