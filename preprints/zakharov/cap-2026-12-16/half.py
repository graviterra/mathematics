"""Exact halfspace certificates, with a single exceptional normal handled separately."""

from itertools import combinations, permutations, product
from math import gcd


def det(a):
    if not a:
        return 1
    return sum(
        (-1)**i*x*det([b[:i]+b[i+1:] for b in a[1:]])
        for i, x in enumerate(a[0])
    )


def normals(cube):
    directions = [v for v in cube if v < tuple(-x for x in v)]
    result = set()
    for rows in combinations(directions, 3):
        n = sorted(abs(det([a[:i]+a[i+1:] for a in rows])) for i in range(4))
        g = gcd(*n)
        if g:
            result.add(tuple(x//g for x in n))
    return result


def doubled(a, b, c, d):
    """Twofold cover for (1,1,2,2)."""
    return (
        int(d == 0) + int(d == 1) + int(c == 1) + int(c+d == 0)
        + int(d == 1 and c == 0)
        + int((a, b, c, d) == (1, 1, -1, 0))
        + 2*int((a, b, c, d) == (1, 1, 0, -1))
    )


def mixed(a, b, c, d):
    """Twofold cover for (1,2,2,3)."""
    return (
        int(d == 1) + int(b == 1) + int(b+d == 0)
        + int(d == 0 and c == 1) + int(d == 1 and b == 0)
        + int((b, c, d) == (1, 0, 0))
        + int(a in (0, 1) and b+c == 0 and d == 0)
        + 2*int((a, b, c, d) == (1, 0, 1, -1))
    )


def ninefold(a, b, c, d):
    """Ninefold cover for (1,1,1,2)."""
    t = (a, b, c)
    s = sum(t)
    return (
        6*int(d == 1) + 5*int(d == 0)
        + sum(x == 1 for x in t)
        + int(d == 0 and s == 0)
        + sum(x == 0 and d == 1 for x in t)
        + sum(x+d == 0 and s-x+d == 0 for x in t)
        + sum(x == 1 and s-x+d == 0 for x in t)
        + sum(x == 1 and y+d == 0 for x, y, _ in permutations(t))
        + int(sorted(t) == [-1, 0, 0] and d == 1)
        + int(sorted(t) == [0, 1, 1] and d == -1)
        + int(t == (1, 1, 1) and d == 0)
    )


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    cube = list(product((-1, 0, 1), repeat=4))
    forms = sorted(normals(cube))
    assert len(forms) == 12
    for n in forms:
        sites = [v for v in cube if sum(x*y for x, y in zip(n, v)) >= 0]
        if n == (1, 1, 1, 1):
            print(n, "separate symmetric case")
            continue
        if n in [(0, 0, 1, 1), (0, 1, 1, 1)]:
            k = sum(n)
            copies = k + 2
            cost = 9 * (3*k + 3)
            for v in sites:
                s = sum(v[-k:])
                assert k + s + 2*(s == 0) + (s == 1) >= copies
        elif n == (1, 1, 2, 2):
            copies, cost = 2, 4*9 + 4 + 3
            assert min(doubled(*v) for v in sites) >= copies
        elif n == (1, 2, 2, 3):
            copies, cost = 2, 3*9 + 2*4 + 3*2 + 2
            assert min(mixed(*v) for v in sites) >= copies
        elif n == (1, 1, 1, 2):
            copies, cost = 9, 14*9 + 16*4 + 7
            assert min(ninefold(*v) for v in sites) >= copies
        else:
            bottom = [v for v in sites if v[-1] == -1]
            lower_cap = len(bottom)
            if lower_cap == 4:
                assert n == (1, 2, 3, 4)
                assert all((a, 1, 1, -1) in bottom for a in (-1, 0, 1))
                lower_cap -= 1
            copies, cost = 1, 2*9 + lower_cap
        assert cost < 22*copies
        print(n, "sites", len(sites), "copies", copies, "capacity", cost)


if __name__ == "__main__":
    main()
